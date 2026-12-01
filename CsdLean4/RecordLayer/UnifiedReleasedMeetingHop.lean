/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedMeetingGate

/-!
# The released return: the gate at the place of a clock that hops

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22 (d); link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4,
condition R7; route (γ8j′) of the task plans; contract UD-297; on UA-18 (c′)).

In UD-296 the detector reads the coincidence of the clock's site and the return carrier's
site, and the clock sits on one site. Here the clock hops: its Hamiltonian is
`T ⊗ 1 + 1 ⊗ diag(0, R)` for any Hermitian `T`, and it starts in any site ray. The
coincidence projector then reads the sum, over the clock's sites, of the clock's weight
there times the return carrier's weight just past that site. If the clock stays within the
angle `1/(2k)` of `π/2` with weight at least `1 − 1/(200k)` up to the second reading time,
that sum lies between the readings of two fixed arcs, and the statements of UD-296 follow.

* ★★ `regionWeight_fine_before_arc`, ★★ `arenaObs_outerArc_finePacket_le`,
  ★★ `le_arenaObs_innerArc_finePacket` — the fine packet against the outer arc (from
  `π/2 − 1/(2k)`, width `15/k`) and the inner arc (from `π/2 + 1/(2k)`, width `13/k`), with
  the margin `1/(2k)` and `n ≥ 800 k³`: at most `1/(200k)` before, at least `1 − 1/(200k)`
  inside;
* ★★ `stepShift_released_between` — a pointer whose observable is between two observables
  of the return carrier along the run is displaced between their detectors;
* `arenaObs_siteSel_hop`, ★★ `arenaObs_coincProj_hop`, `sum_mul_between`,
  `sum_ite_siteSel_eq`, ★★ `arenaObs_meetProj_between` — the meeting projector with a clock
  spread over its sites, between the two arcs;
* ★ `sum_siteSel_weakHop`, ★★ `clockLocalised_weakHop` — **a clock that does stay**: from one
  site, under a hop with `‖T‖ τ ≤ 1/(400k)`, the clock keeps weight `1 − 1/(200k)` near its
  site up to the flow time `τ`;
* ★★ `released_region_shift_bounds`, `released_region_idle_shift_le` — the displacement of
  a detector on any observable of the return carrier at the prepared start of UD-285;
* `releasedMeetingHop_numbers`, ★★ `released_meetingHop_shift_bounds`,
  `released_meetingHop_idle_shift_le`, `meetingHopReadout`;
* ★★★ `released_meetingHop_open_starts`, ★★★ `released_meetingHop_measure_pos` — **the
  arrival at a clock that hops stops that clock's count**;
* ★★★ `released_meetingHop_idle_open_starts`, ★★★ `released_meetingHop_idle_measure_pos` —
  the control.

## Honest scope

⚠️ **That the clock stays is a hypothesis of the four instance theorems.** It is stated on
the clock's own free run: its weight within the angle `1/(2k)` of `π/2`, at every flow time
up to `1250 (m² + n²)(π/2 + 6/k) − θ`. It is proved here for one family only, a clock
started on one site with a weak hop (`clockLocalised_weakHop`): `‖T‖` times the run's
length at most `1/(400k)`. That clock moves by perturbation theory and no further. A
clock packet that drifts or spreads by more than the gate's margin is outside the
statement, and so is a moving clock.

⚠️ **The clock's levels do not feel its motion**, as in UD-295: the rate `R` is the same for
every hop. Nothing about dilation follows.

⚠️ **Tighter numbers than UD-296**: `n ≥ 800 k³` in place of `100 k³`, because the margin
between the clock's half-width and the return carrier's packet is `1/(2k)`.

⚠️ **On UA-18 (c′)**, which the author has not confirmed, as UD-296.

⚠️ **Everything else as UD-292 to UD-296**: `m ≤ n`; a one-sided gate narrow in angle and
not in sites; a stopped count and not a copy, fixed late (thirty-one ticks), held on a
short window; the measure the symplectic volume times Haar; the open set without a size;
flow times, the speeds and `c = 1` supplied.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-5, UA-12,
UA-15, UA-17, UA-18 (c) (c′) (e), UA-20, UA-22, UO-26, UD-285, UD-292, UD-293, UD-294,
UD-295, UD-296, UD-297; §9.4, R7); `specs/unified-records-spacetime-task-plans.md` (§9,
route (γ8j′)); `RecordLayer/UnifiedReleasedMeetingGate.lean` (`meetProj`, `aheadRel`,
`released_meeting_open_starts`); `RecordLayer/UnifiedReleasedNarrowGate.lean` (`aheadArc`,
`regionWeight_fine_arc`, `hopClockH`, `arenaKick_hopClockRay`, `arenaObs_hopClockY_run`);
`RecordLayer/UnifiedReleasedOpen.lean` (`released_detector_late_shift_bounds`,
`released_detector_idle_shift_le`, `released_shifted_shift_bounds`);
`RecordLayer/UnifiedReleasedReading.lean` (`stepShift_released_obs`);
`RecordLayer/DiracPointerWrite.lean` (`abs_arenaObs_arenaKick_sub_le`);
`Mathlib/Analysis/Matrix/DuhamelBound.lean` (`Matrix.norm_exp_smul_neg_I_sub_le`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The fine packet before an arc -/

section Before

variable {L : ℕ} [NeZero L] {n : ℕ} (hn : 0 < n) (hL : 640000 * n ^ 3 ≤ L)
include hn hL

/-- ★★ **While the predicted position is at least the angle `δ` short of an arc, the arc's
weight times `1 − cos δ` is at most `1/(6n)`**: for `0 ≤ t ≤ 1250 n² (a − δ)`, the arc
starting no later than `3π/2` and ending at least `δ` before a full turn. -/
theorem regionWeight_fine_before_arc {a w δ t : ℝ} (ha : a ≤ 3 * Real.pi / 2)
    (haw : a + w ≤ 2 * Real.pi - δ) (hδ0 : 0 ≤ δ) (ht0 : 0 ≤ t)
    (ht : t ≤ 1250 * (n : ℝ) ^ 2 * (a - δ)) :
    regionWeight (finePacket (L := L) n t) (aheadArc L a w) * (1 - Real.cos δ)
      ≤ 1 / (6 * (n : ℝ)) := by
  have hπ := Real.pi_pos
  have hr : (0 : ℝ) < n := by exact_mod_cast hn
  have hr2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hr 2
  have hθ0 : 0 ≤ 1 / (1250 * (n : ℝ) ^ 2) * t := by positivity
  have hθ : 1 / (1250 * (n : ℝ) ^ 2) * t ≤ a - δ := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact ht
  have h := regionWeight_ringPacket_le (L := L) (c := 1) (μ := 3)
    (ℓ := 2000 * Real.pi * (n : ℝ) ^ 2) (P := 4) (D := 1 / (125 * (n : ℝ))) (p₀ := 4)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (by positivity)
    (fine_win hn hL) (fine_spread hn) _ (fine_norm hn hL) (B := aheadArc L a w)
    (γ := Real.cos δ) t
    (fun k hk => by
      rw [omega_fine hn]
      obtain ⟨h1, h2⟩ := mem_aheadArc.1 hk
      apply cos_le_cos_of_abs hδ0 <;> rw [abs_of_nonneg (by linarith)] <;> linarith)
  have hδr := mul_nonneg hr2.le hδ0
  have hπr := mul_pos hπ hr2
  have hb := fine_budget hn hL ht0 (by nlinarith)
  unfold finePacket at hb h ⊢
  linarith

end Before

/-! ### The two arcs around the clock's half-width -/

section Arcs

variable {K n k : ℕ}

/-- ★★ **Before the fine packet is within the angle `1/(2k)` of the outer arc, its free
occupancy of that arc is at most `1/(200k)`**: the arc from `π/2 − 1/(2k)` of width `15/k`,
for `n ≥ 800 k³` and `k ≥ 5`, at the packet's own times in `[0, 1250 n² (π/2 − 1/k)]`. -/
theorem arenaObs_outerArc_finePacket_le (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (hk : 5 ≤ k) (hnk : 800 * k ^ 3 ≤ n) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))) :
    arenaObs (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ))))
        (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) τ)
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)))
      ≤ 1 / (200 * (k : ℝ)) := by
  have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hnr : (100 : ℝ) * (2 * (k : ℝ)) ^ 3 ≤ n := by
    have : (800 : ℝ) * (k : ℝ) ^ 3 ≤ n := by exact_mod_cast hnk
    nlinarith
  have hπ0 := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hx0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
  have hx1 : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have e1 : (1 : ℝ) / (k : ℝ) = 2 * (1 / (2 * (k : ℝ))) := by
    field_simp
  have e15 : (15 : ℝ) / (k : ℝ) = 30 * (1 / (2 * (k : ℝ))) := by
    field_simp
    norm_num
  have hx5 : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 / 10 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hw0 := arenaObs_regionProj_nonneg
    (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ)))
    (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) τ)
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)))
  rw [arenaObs_regionProj_free_finePacket hn hK _ τ] at hw0 ⊢
  have key := fineTail_le (κ := 2 * (k : ℝ)) (by linarith) hnr hw0
    (two_fifths_sq_le_one_sub_cos hx0 hx1)
    (regionWeight_fine_before_arc (L := K + 1) hn hK (by linarith) (by linarith) hx0 h0
      (by
        have e : Real.pi / 2 - 1 / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ))
            = Real.pi / 2 - 1 / (k : ℝ) := by linarith
        rw [e]
        exact h1))
  have e200 : (1 : ℝ) / (100 * (2 * (k : ℝ))) = 1 / (200 * (k : ℝ)) := by ring
  rw [e200] at key
  exact key

/-- ★★ **Once the fine packet is the angle `1/(2k)` inside the inner arc, its free occupancy
of that arc is at least `1 − 1/(200k)`**: the arc from `π/2 + 1/(2k)` of width `13/k`, for
`n ≥ 800 k³` and `k ≥ 5`, at the packet's own times in
`[1250 n² (π/2 + 1/k), 1250 n² (π/2 + 13/k)]`. -/
theorem le_arenaObs_innerArc_finePacket (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (hk : 5 ≤ k) (hnk : 800 * k ^ 3 ≤ n) {τ : ℝ}
    (h0 : 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) ≤ τ)
    (h1 : τ ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 13 / (k : ℝ))) :
    1 - 1 / (200 * (k : ℝ))
      ≤ arenaObs
        (regionProj (aheadArc (K + 1) (Real.pi / 2 + 1 / (2 * (k : ℝ))) (13 / (k : ℝ))))
        (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) τ)
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))) := by
  have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hnr : (100 : ℝ) * (2 * (k : ℝ)) ^ 3 ≤ n := by
    have : (800 : ℝ) * (k : ℝ) ^ 3 ≤ n := by exact_mod_cast hnk
    nlinarith
  have hπ0 := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hx0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
  have hx1 : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have e1 : (1 : ℝ) / (k : ℝ) = 2 * (1 / (2 * (k : ℝ))) := by
    field_simp
  have e13 : (13 : ℝ) / (k : ℝ) = 26 * (1 / (2 * (k : ℝ))) := by
    field_simp
    norm_num
  have hx5 : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 / 10 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hw1 := arenaObs_regionProj_le_one
    (aheadArc (K + 1) (Real.pi / 2 + 1 / (2 * (k : ℝ))) (13 / (k : ℝ)))
    (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) τ)
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)))
  rw [arenaObs_regionProj_free_finePacket hn hK _ τ] at hw1 ⊢
  have key := fineTail_le (κ := 2 * (k : ℝ)) (by linarith) hnr (sub_nonneg.2 hw1)
    (two_fifths_sq_le_one_sub_cos hx0 hx1)
    (regionWeight_fine_arc (L := K + 1) hn hK (by positivity) (by linarith) hx0
      (by
        have e : Real.pi / 2 + 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ))
            = Real.pi / 2 + 1 / (k : ℝ) := by linarith
        rw [e]
        exact h0)
      (by
        have e : Real.pi / 2 + 1 / (2 * (k : ℝ)) + 13 / (k : ℝ) - 1 / (2 * (k : ℝ))
            = Real.pi / 2 + 13 / (k : ℝ) := by ring
        rw [e]
        exact h1))
  have e200 : (1 : ℝ) / (100 * (2 * (k : ℝ))) = 1 / (200 * (k : ℝ)) := by ring
  rw [e200] at key
  linarith

end Arcs

/-! ### A displacement between two detectors on the return carrier -/

section Between

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {HR : Matrix κ κ ℂ} {f b h : ℝ → ℝ} {N : ℕ}
  (e : ι × κ ≃ Fin (N + 1))

/-- ★★ **A pointer whose observable is between two observables of the return carrier along
the run is displaced between their detectors.** On a fibre where the pointer's profile
vanishes, from a product ray, with a rate `ρ = −2 h'(χ₂) ≥ 0`: if along the released run up
to `T` the observable `M_d` reads at least `(1 − ε) ⟨Q_I⟩` and at most `⟨Q_U⟩ + ε`, then at
every flow time `t` of `[0, T]` the pointer's displacement is at least `(1 − ε)` times the
displacement of a detector on `Q_I` and at most that of a detector on `Q_U` plus `ρ ε t`. -/
theorem stepShift_released_between (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)
    (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b)
    (hch : ContDiff ℝ ∞ h) (c : ℝ) (Md : Matrix (ι × κ) (ι × κ) ℂ) (QI QU : Matrix κ κ ℂ)
    (pa : GenArena ι) (r : GenArena κ) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (χ : KTorus)
    (h0 : hh.lift χ.2 = 0) (hρ : 0 ≤ -2 * hh.deriv_periodic.lift χ.2) {ε T : ℝ}
    (hM : ∀ u, 0 ≤ u → u ≤ T →
      (1 - ε) * arenaObs QI (arenaKick (idxFreeU hHR
          (returnClock hHa hP hf b c pa a₀ φ u)) r)
        ≤ arenaObs Md (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
          (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r))
      ∧ arenaObs Md (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
          (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r))
        ≤ arenaObs QU (arenaKick (idxFreeU hHR
          (returnClock hHa hP hf b c pa a₀ φ u)) r) + ε)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (1 - ε) * returnDetectorShift hHa hP hHR hf hh b c QI pa r a₀ φ χ.2 t
        ≤ stepShift
          (contMDiff_add_const_smul
            (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
              (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
            (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
              ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
          (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
            (Matrix.reindex e e Md))) hh hch
          ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) t
      ∧ stepShift
          (contMDiff_add_const_smul
            (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
              (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
            (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
              ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
          (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
            (Matrix.reindex e e Md))) hh hch
          ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) t
        ≤ returnDetectorShift hHa hP hHR hf hh b c QU pa r a₀ φ χ.2 t
          + -2 * hh.deriv_periodic.lift χ.2 * (ε * t) := by
  have hcI := continuous_arenaObs_returnClock hHa hP hHR hf hcb.continuous c QI pa r a₀ φ
  have hcU := continuous_arenaObs_returnClock hHa hP hHR hf hcb.continuous c QU pa r a₀ φ
  -- the integrand of the displacement, as a continuous function of the flow time
  have hFc : Continuous fun u : ℝ =>
      -2 * arenaObs Md (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
        (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r)) := by
    have hG := (continuous_stepIntegrand
      (contMDiff_add_const_smul
        (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
          (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
        (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
          ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
      (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
        (Matrix.reindex e e Md))) hh hch).comp
      ((continuous_const
        (y := ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ))).prodMk
        continuous_id)
    refine hG.congr fun u => ?_
    show sectorEnergy (schrodingerHamiltonian (Matrix.reindex e e Md))
      ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow _ u
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ)).1 = _
    rw [stepFlow_fst_of_lift_eq_zero
      (contMDiff_add_const_smul
        (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
          (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
        (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
          ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
      (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
        (Matrix.reindex e e Md))) hh hch _ h0 u,
      sectorEnergy_released_run e hHa hP hHR hf hb hc hcb c Md pa r a₀ φ u]
  have hL : hh.deriv_periodic.lift χ.2 ≤ 0 := by linarith
  have i1 := intervalIntegral.integral_mono_on ht0 (hFc.intervalIntegrable 0 t)
    ((continuous_const.mul (continuous_const.mul hcI)).intervalIntegrable 0 t
      (μ := volume))
    (g := fun u => -2 * ((1 - ε) * arenaObs QI (arenaKick (idxFreeU hHR
      (returnClock hHa hP hf b c pa a₀ φ u)) r)))
    fun u hu => by
      have := (hM u hu.1 (hu.2.trans htT)).1
      show -2 * _ ≤ -2 * _
      linarith
  have i2 := intervalIntegral.integral_mono_on ht0
    ((continuous_const.mul (hcU.add continuous_const)).intervalIntegrable 0 t (μ := volume))
    (hFc.intervalIntegrable 0 t)
    (f := fun u => -2 * (arenaObs QU (arenaKick (idxFreeU hHR
      (returnClock hHa hP hf b c pa a₀ φ u)) r) + ε))
    fun u hu => by
      have := (hM u hu.1 (hu.2.trans htT)).2
      show -2 * _ ≤ -2 * _
      linarith
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcU.intervalIntegrable 0 t) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at i2
  rw [stepShift_released_obs e hHa hP hHR hf hb hh hc hcb hch c Md pa r a₀ φ χ h0 t,
    returnDetectorShift_eq, returnDetectorShift_eq]
  simp only [intervalIntegral.integral_const_mul] at i1 i2 ⊢
  constructor
  · have := mul_le_mul_of_nonpos_left i1 hL
    linarith
  · have := mul_le_mul_of_nonpos_left i2 hL
    linarith

end Between

/-! ### The coincidence with a clock spread over its sites -/

section HopCoinc

variable {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Fintype κ] [DecidableEq κ]

/-- The projector "the clock is on the site `s'`", read with the clock in the site ray
`qs`: the clock's weight on `s'`. -/
theorem arenaObs_siteSel_hop (pa : GenArena ι) (qs : GenArena S) (s' : S)
    (q₂ : GenArena (Fin 2)) :
    arenaObs (siteSel (fun x : ι × (S × Fin 2) => x.2.1) s')
        (prodRay pa (prodRay qs q₂))
      = arenaObs (siteSel (id : S → S) s') qs := by
  have e : siteSel (fun x : ι × (S × Fin 2) => x.2.1) s'
      = (1 : Matrix ι ι ℂ) ⊗ₖ
        ((Matrix.diagonal fun c : S => (((if c = s' then 1 else 0 : ℝ)) : ℂ))
          ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [siteSel, ← Matrix.diagonal_one (n := Fin 2), Matrix.diagonal_kronecker_diagonal,
      ← Matrix.diagonal_one (n := ι), Matrix.diagonal_kronecker_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  have e2 : siteSel (id : S → S) s'
      = Matrix.diagonal fun c : S => (((if c = s' then 1 else 0 : ℝ)) : ℂ) := by
    rw [siteSel]
    congr 1
    funext c
    simp only [id]
    split_ifs <;> simp
  rw [e, arenaObs_one_kronecker, arenaObs_kronecker_one, e2]

/-- ★★ **The coincidence projector with a clock spread over its sites**, on a product ray:
the sum over the clock's sites of its weight there times the return carrier's weight on the
sites related to it. -/
theorem arenaObs_coincProj_hop (β : κ → S) (rel : S → S → Prop) [DecidableRel rel]
    (pa : GenArena ι) (qs : GenArena S) (q₂ : GenArena (Fin 2)) (r : GenArena κ) :
    arenaObs (coincProj (fun x : ι × (S × Fin 2) => x.2.1) β rel)
        (prodRay (prodRay pa (prodRay qs q₂)) r)
      = ∑ s, arenaObs (siteSel (id : S → S) s) qs
          * ∑ s', if rel s s' then arenaObs (siteSel β s') r else 0 := by
  rw [arenaObs_coincProj_prodRay]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [arenaObs_siteSel_hop]
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- **A weighted sum between two bounds.** Weights `c ≥ 0` adding up to `1`, at least `1 − ε`
of them on a set `C`; values `W` in `[0, 1]`, between `lo` and `hi` on `C`. Then
`(1 − ε) lo ≤ Σ c W ≤ hi + ε`. -/
theorem sum_mul_between {c W : S → ℝ} {C : Finset S} {ε lo hi : ℝ}
    (hc0 : ∀ s, 0 ≤ c s) (hc1 : ∑ s, c s = 1) (hC : 1 - ε ≤ ∑ s ∈ C, c s)
    (hW0 : ∀ s, 0 ≤ W s) (hW1 : ∀ s, W s ≤ 1) (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : ∀ s ∈ C, lo ≤ W s) (hhi : ∀ s ∈ C, W s ≤ hi) :
    (1 - ε) * lo ≤ ∑ s, c s * W s ∧ ∑ s, c s * W s ≤ hi + ε := by
  have hsplit : ∑ s, c s * W s = ∑ s ∈ C, c s * W s + ∑ s ∈ Cᶜ, c s * W s :=
    (Finset.sum_add_sum_compl C _).symm
  have hsplit1 : ∑ s ∈ C, c s + ∑ s ∈ Cᶜ, c s = 1 := by
    rw [Finset.sum_add_sum_compl, hc1]
  have hcompl0 : 0 ≤ ∑ s ∈ Cᶜ, c s := Finset.sum_nonneg fun s _ => hc0 s
  have a1 : lo * ∑ s ∈ C, c s ≤ ∑ s ∈ C, c s * W s := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s hs => by
      have := mul_le_mul_of_nonneg_left (hlo s hs) (hc0 s)
      linarith
  have a2 : ∑ s ∈ C, c s * W s ≤ hi * ∑ s ∈ C, c s := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s hs => by
      have := mul_le_mul_of_nonneg_left (hhi s hs) (hc0 s)
      linarith
  have a3 : 0 ≤ ∑ s ∈ Cᶜ, c s * W s :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hc0 s) (hW0 s)
  have a4 : ∑ s ∈ Cᶜ, c s * W s ≤ ∑ s ∈ Cᶜ, c s :=
    Finset.sum_le_sum fun s _ => by
      have := mul_le_mul_of_nonneg_left (hW1 s) (hc0 s)
      linarith
  have b1 := mul_le_mul_of_nonneg_left hC hlo0
  have b2 := mul_le_mul_of_nonneg_left (by linarith : ∑ s ∈ C, c s ≤ 1) hhi0
  constructor <;> linarith

/-- ★ **A clock with a weak hop stays on its site.** From the site `s₀`, under any Hermitian
hop `T`, the clock's weight on a set of sites holding `s₀` is at least `1 − 2 |u| ‖T‖` at the
flow time `u`. -/
theorem sum_siteSel_weakHop [Nonempty S] {T : Matrix S S ℂ} (hT : T.IsHermitian) (s₀ : S)
    {C : Finset S} (hs₀ : s₀ ∈ C) (u : ℝ) :
    1 - 2 * (|u| * ‖T‖)
      ≤ ∑ s ∈ C, arenaObs (siteSel (id : S → S) s)
        (arenaKick (idxFreeU hT u) (oneSiteRay s₀)) := by
  have e2 : siteSel (id : S → S) s₀
      = Matrix.diagonal fun c : S => (((if c = s₀ then 1 else 0 : ℝ)) : ℂ) := by
    rw [siteSel]
    congr 1
    funext c
    simp only [id]
    split_ifs <;> simp
  have hn1 : ‖siteSel (id : S → S) s₀‖ ≤ 1 := by
    rw [e2]
    exact Matrix.l2_opNorm_diagonal_le _ zero_le_one fun i => by split_ifs <;> simp
  have hone : arenaObs (siteSel (id : S → S) s₀) (oneSiteRay s₀) = 1 := by
    rw [e2, arenaObs_diagonal_oneSiteRay]
    simp
  have hU : ‖(idxFreeU hT u).val - (1 : Matrix.unitaryGroup S ℂ).val‖ ≤ |u| * ‖T‖ := by
    have h := Matrix.norm_exp_smul_neg_I_sub_le T 0 hT Matrix.isHermitian_zero u
    rw [smul_zero, smul_zero, NormedSpace.exp_zero, sub_zero] at h
    rw [idxFreeU_val]
    exact h
  have hd := abs_arenaObs_arenaKick_sub_le (idxFreeU hT u) 1 (siteSel (id : S → S) s₀)
    (oneSiteRay s₀)
  rw [arenaKick_one, hone] at hd
  have hd2 := (abs_le.1 hd).1
  have hb : 2 * ‖siteSel (id : S → S) s₀‖
      * ‖(idxFreeU hT u).val - (1 : Matrix.unitaryGroup S ℂ).val‖ ≤ 2 * (|u| * ‖T‖) := by
    have h1 := mul_le_mul hn1 hU (norm_nonneg _) zero_le_one
    linarith
  have hsingle : arenaObs (siteSel (id : S → S) s₀)
      (arenaKick (idxFreeU hT u) (oneSiteRay s₀))
      ≤ ∑ s ∈ C, arenaObs (siteSel (id : S → S) s)
        (arenaKick (idxFreeU hT u) (oneSiteRay s₀)) :=
    Finset.single_le_sum (f := fun s => arenaObs (siteSel (id : S → S) s)
      (arenaKick (idxFreeU hT u) (oneSiteRay s₀)))
      (fun s _ => arenaObs_siteSel_nonneg _ s _) hs₀
  linarith

end HopCoinc

/-! ### The meeting projector between the two arcs -/

section MeetBetween

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K k : ℕ}

/-- The return carrier's weight on the sites satisfying `p` is the occupancy of that set. -/
theorem sum_ite_siteSel_eq (p : ZMod (K + 1) → Prop) [DecidablePred p]
    (r : GenArena (ZMod (K + 1) × Fin 2)) :
    (∑ s' : ZMod (K + 1), if p s'
        then arenaObs (siteSel (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) s') r else 0)
      = arenaObs (regionProj (Finset.univ.filter p)) r := by
  rw [arenaObs_regionProj, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ => rfl

/-- ★★ **The meeting projector with a clock that is mostly within the angle `1/(2k)` of
`π/2`.** If the clock's weight on the arc from `π/2 − 1/(2k)` of width `1/k` is at least
`1 − ε`, then on a product ray the meeting projector of width `14/k` reads at least
`(1 − ε)` times the return carrier's occupancy of the inner arc (from `π/2 + 1/(2k)`, width
`13/k`) and at most its occupancy of the outer arc (from `π/2 − 1/(2k)`, width `15/k`) plus
`ε`. -/
theorem arenaObs_meetProj_between (hk : 0 < k) (pa : GenArena ι)
    (qs : GenArena (ZMod (K + 1))) (q₂ : GenArena (Fin 2))
    (r : GenArena (ZMod (K + 1) × Fin 2)) {ε : ℝ}
    (hloc : 1 - ε ≤ ∑ s ∈ aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 / (k : ℝ)),
      arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s) qs) :
    (1 - ε) * arenaObs
        (regionProj (aheadArc (K + 1) (Real.pi / 2 + 1 / (2 * (k : ℝ))) (13 / (k : ℝ)))) r
      ≤ arenaObs (meetProj ι K (14 / (k : ℝ))) (prodRay (prodRay pa (prodRay qs q₂)) r)
    ∧ arenaObs (meetProj ι K (14 / (k : ℝ))) (prodRay (prodRay pa (prodRay qs q₂)) r)
      ≤ arenaObs
        (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ)))) r
        + ε := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : (1 : ℝ) / (k : ℝ) = 2 * (1 / (2 * (k : ℝ))) := by
    field_simp
  have e13 : (13 : ℝ) / (k : ℝ) = 26 * (1 / (2 * (k : ℝ))) := by
    field_simp
    norm_num
  have e14 : (14 : ℝ) / (k : ℝ) = 28 * (1 / (2 * (k : ℝ))) := by
    field_simp
    norm_num
  have e15 : (15 : ℝ) / (k : ℝ) = 30 * (1 / (2 * (k : ℝ))) := by
    field_simp
    norm_num
  rw [meetProj, arenaObs_coincProj_hop]
  have hW : ∀ s : ZMod (K + 1),
      (∑ s' : ZMod (K + 1), if aheadRel (K + 1) (14 / (k : ℝ)) s s'
        then arenaObs (siteSel (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) s') r else 0)
      = arenaObs (regionProj (Finset.univ.filter (aheadRel (K + 1) (14 / (k : ℝ)) s))) r :=
    fun s => sum_ite_siteSel_eq _ r
  simp only [hW]
  refine sum_mul_between (fun s => arenaObs_siteSel_nonneg _ s qs)
    (sum_arenaObs_siteSel _ qs) hloc (fun s => arenaObs_regionProj_nonneg _ r)
    (fun s => arenaObs_regionProj_le_one _ r) (arenaObs_regionProj_nonneg _ r)
    (arenaObs_regionProj_nonneg _ r) (fun s hs => ?_) (fun s hs => ?_)
  · refine arenaObs_regionProj_mono (fun s' hs' => ?_) r
    obtain ⟨g1, g2⟩ := mem_aheadArc.1 hs
    obtain ⟨g3, g4⟩ := mem_aheadArc.1 hs'
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, mem_aheadArc.2 ⟨by linarith, by linarith⟩⟩
  · refine arenaObs_regionProj_mono (fun s' hs' => ?_) r
    obtain ⟨g1, g2⟩ := mem_aheadArc.1 hs
    obtain ⟨g3, g4⟩ := mem_aheadArc.1 (Finset.mem_filter.1 hs').2
    exact mem_aheadArc.2 ⟨by linarith, by linarith⟩

end MeetBetween

/-! ### Detectors on the return carrier, at the prepared start -/

/-- ★★ **The displacement of a detector on any observable of the return carrier, at the
prepared start of UD-285**, on the fibres `0`, for `m ≤ n`. If the observable reads between
`0` and `1` at every ray, at most `ε'` along the free packet up to `1250 n² (π/2 − 1/k)` and
at least `q'` on `[1250 n² (π/2 + 1/k), 1250 n² (π/2 + 13/k)]`, the displacement is at most
`ρ ε' t₁` at the first reading time and at least `ρ q' (t₂ − u₂)` at the second,
`ρ = k/(13750 (m² + n²))`. -/
theorem released_region_shift_bounds {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 100 * k ^ 3 ≤ m)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    {Q : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ}
    (hQ0 : ∀ p : GenArena (ZMod (K + 1) × Fin 2), 0 ≤ arenaObs Q p)
    (hQ1 : ∀ p : GenArena (ZMod (K + 1) × Fin 2), arenaObs Q p ≤ 1) {ε' q' : ℝ}
    (hQε : ∀ τ, 0 ≤ τ → τ ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) →
      arenaObs Q (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) τ)
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))) ≤ ε')
    (hQq : ∀ τ, 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) ≤ τ →
      τ ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 13 / (k : ℝ)) →
      q' ≤ arenaObs Q (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K
          + 1)) 3) τ)
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)))) :
    returnDetectorShift (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
        (regionProj_isHermitian (farHalf (J + 1)))
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
        Q
        (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
        ≤ ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (ε' * (1250 * ((m : ℝ) ^ 2 +
            (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
      ∧ ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (q' * (1250 * ((m : ℝ) ^ 2 +
          (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
          - 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ))))
        ≤ returnDetectorShift (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
        (regionProj_isHermitian (farHalf (J + 1)))
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
        Q
        (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hab' : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn'
    exact pow_le_pow_left₀ (by positivity) this 2
  have c3' : 1 * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        - 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
      ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 13 / (k : ℝ)) := by
    have hx0 : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    have e6 : (6 : ℝ) / (k : ℝ) = 6 * (1 / (k : ℝ)) := by ring
    have e13 : (13 : ℝ) / (k : ℝ) = 13 * (1 / (k : ℝ)) := by ring
    rw [e6, e13]
    have hmul := mul_le_mul_of_nonneg_right hab' hx0.le
    nlinarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hκ0 : (0 : ℝ) ≤ 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρ0 : (0 : ℝ) ≤ (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hH := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hκe : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  obtain ⟨w0, w1, w2, w3, g1, g2, g3⟩ := releasedLate_gate ha hb hkr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, c1, c2, c3, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have h12 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith [one_div_pos.2 hk0]) (by positivity)
  have hPh : (regionProj (farHalf (J + 1))).IsHermitian := regionProj_isHermitian _
  have hfree : ∀ s : ℝ, idxCarrierU hH hPh
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (0 : AddCircle (1 : ℝ)) s = idxFreeU hH s :=
    idxCarrierU_of_lift_eq_zero hH hPh _ (scaledTrainF_lift_zero _)
  obtain ⟨b1, b2, -⟩ := released_detector_late_shift_bounds hH hPh hHR
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)).continuous
    (c := 1) (by norm_num) (Q := Q)
    hQ0 hQ1
    (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))
    (a₀ := 1 / 6) (δ := ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (lo := ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (hi := 4 / 5)
    (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _)
    (fun x h1 h2 => gateWindow_eq_zero w0 w1 w2 w3 h1 h2)
    (fun x h1 h2 => gateWindow_eq_one w0 w1 w2 w3 h1 h2)
    (φ := 0) (by rw [hκe]; exact hκ0) (χ₂ := 0) (by rw [hρe]; exact hρ0)
    (s₁ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
    (s₂ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) - θ)
    (s₃ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 2 / (k : ℝ)) - θ)
    (t₁ := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
    (u₂ := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ)
    (t := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
    (τ₁ := 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (τ₂ := 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)))
    (τ₃ := 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 13 / (k : ℝ)))
    (ε := 1 / (100 * (k : ℝ))) (q := 1 - 1 / (100 * (k : ℝ)))
    (ε' := ε') (q' := q')
    (sub_nonneg.2 hθ1) (sub_nonneg.2 (hθ1.trans h12)) (sub_le_sub_right o3 θ)
    (sub_le_sub_right o4 θ) (sub_le_sub_right o5 θ) (sub_le_sub_right o6 θ)
    (sub_le_sub_right o7 θ) (sub_le_sub_right o8 θ)
    (fun s _ _ => arenaObs_regionProj_nonneg _ _)
    (fun s _ _ => arenaObs_regionProj_le_one _ _)
    (fun s hs hs1 => by
      rw [hfree]
      exact arenaObs_farHalf_finePacket_at_le hm hJ (by omega) hmk hθ0 hs (by linarith))
    (fun s hs hs1 => by
      rw [hfree]
      exact le_arenaObs_farHalf_finePacket_at hm hJ (by omega) hmk (by linarith)
        (by linarith))
    (by
      rw [hκe]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hκ0).trans g1)
    (by rw [hκe, sub_sub_sub_cancel_right]; exact g2)
    (by rw [hκe]; exact (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hκ0).trans g3)
    hQε hQq
    (by rw [sub_sub_sub_cancel_right]; exact c1)
    (by rw [sub_sub_sub_cancel_right]; exact c2)
    (by rw [sub_sub_sub_cancel_right]; exact c3')
  rw [hρe] at b1 b2
  rw [sub_sub_sub_cancel_right] at b2
  exact ⟨b1, b2⟩

/-- **The displacement of a detector on any observable in the control**, on the fibres `0`:
if the observable reads at most `1` at every ray and at most `ε'` on the return carrier's
prepared ray, the displacement at the second reading time is at most `ρ ε' t₂`. -/
theorem released_region_idle_shift_le {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ}
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    {Q : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ}
    (hQ1 : ∀ p : GenArena (ZMod (K + 1) × Fin 2), arenaObs Q p ≤ 1) {ε' : ℝ}
    (hQε : arenaObs Q (arenaKick (idxFreeU
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) 0)
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))) ≤ ε') :
    returnDetectorShift (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
        (Matrix.isHermitian_zero :
          (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian)
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
        Q
        (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (ε' * (1250 * ((m : ℝ) ^ 2 +
          (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hκ0 : (0 : ℝ) ≤ 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρ0 : (0 : ℝ) ≤ (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hH := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hκe : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hπ1 := Real.pi_gt_d2
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have hτ0 : 0 ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) :=
    mul_nonneg (by positivity) (by linarith)
  have hst : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) :=
    mul_le_mul (by linarith)
      (by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hk0, one_div_pos.2 hk0])
      (by linarith) (by positivity)
  obtain ⟨w0, w1, w2, w3, -, -, -⟩ := releasedLate_gate ha hb hkr
  have b1 := released_detector_idle_shift_le hH
    (Matrix.isHermitian_zero :
      (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian) hHR
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)).continuous
    (c := 1) (by norm_num) (Q := Q)
    hQ1
    (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))
    (a₀ := 1 / 6) (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _)
    (gateWindow_eq_zero w0 w1 w2 w3 le_rfl (by linarith))
    (φ := 0) (by rw [hκe]; exact hκ0) (χ₂ := 0) (by rw [hρe]; exact hρ0)
    (t := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
    (ε' := ε') (sub_nonneg.2 (hθ1.trans hst))
    (fun s _ _ => arenaObs_zero' _)
    hQε
  rw [hρe] at b1
  exact b1

/-! ### A clock with a weak hop -/

/-- ★★ **A clock with a weak hop stays where it is.** On a ring of `4H` sites, from the site
`H`, under a Hermitian hop `T` with `‖T‖ τ ≤ 1/(400k)`: up to the flow time `τ` the clock's
weight on the sites within the angle `1/(2k)` of `π/2` is at least `1 − 1/(200k)`. -/
theorem clockLocalised_weakHop {K H k : ℕ} (hL : K + 1 = 4 * H) (hk : 0 < k)
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian) {τ : ℝ}
    (hTn : ‖T‖ * τ ≤ 1 / (400 * (k : ℝ))) (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ τ) :
    1 - 1 / (200 * (k : ℝ)) ≤ ∑ s ∈ (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 /
        (k : ℝ))),
      arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s)
        (arenaKick (idxFreeU hT u) (oneSiteRay ((H : ℕ) : ZMod (K + 1)))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : (1 : ℝ) / (k : ℝ) = 2 * (1 / (2 * (k : ℝ))) := by
    field_simp
  have hx0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
  have hmem : ((H : ℕ) : ZMod (K + 1)) ∈ (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 /
      (k : ℝ))) := by
    rw [mem_aheadArc, clockSite_angle hL]
    exact ⟨by linarith, by linarith⟩
  have h := sum_siteSel_weakHop hT ((H : ℕ) : ZMod (K + 1)) hmem u
  have hb : |u| * ‖T‖ ≤ 1 / (400 * (k : ℝ)) := by
    rw [abs_of_nonneg hu0, mul_comm]
    exact (mul_le_mul_of_nonneg_left hu (norm_nonneg T)).trans hTn
  have e200 : (1 : ℝ) / (200 * (k : ℝ)) = 2 * (1 / (400 * (k : ℝ))) := by
    field_simp
    ring
  linarith

/-! ### The instance: the arrival at a clock that hops -/

section Instance

variable {N : ℕ}

/-- The numbers of the meeting gate with a clock that hops: the detector's displacement at
the second reading is at least `9/25` with both factors `1 − 1/(200κ)`, and its travel
between the two reading times is `7/11`. -/
theorem releasedMeetingHop_numbers {S κ : ℝ} (θ : ℝ) (hS : 0 < S) (hκ : 5 ≤ κ) :
    9 / 25 ≤ (1 - 1 / (200 * κ)) * (κ / (13750 * S) * ((1 - 1 / (200 * κ))
        * (1250 * S * (Real.pi / 2 + 6 / κ) - 1250 * S * (Real.pi / 2 + 2 / κ))))
      ∧ κ / (27500 * S) * (2 * (1250 * S * (Real.pi / 2 + 6 / κ) - θ
        - (1250 * S * (Real.pi / 2 - 1 / κ) - θ))) = 7 / 11 := by
  have hk0 : 0 < κ := by linarith
  have hy0 : (0 : ℝ) ≤ 1 / (200 * κ) := by positivity
  have hy1 : (1 : ℝ) / (200 * κ) ≤ 1 / 1000 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e : ∀ q : ℝ, κ / (13750 * S) * (q
      * (1250 * S * (Real.pi / 2 + 6 / κ) - 1250 * S * (Real.pi / 2 + 2 / κ)))
      = 4 / 11 * q := fun q => by
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [e]
    nlinarith [mul_nonneg hy0 hy0]
  · field_simp
    ring

/-- ★★ **The displacement of the detector on the meeting projector, with a clock that hops
and stays where it is**, at the prepared start: at most `1/100` at the first reading time,
between `9/25` and `2/3` at the second. -/
theorem released_meetingHop_shift_bounds {J K m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (hloc : ∀ u, 0 ≤ u → u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        - θ) →
      1 - 1 / (200 * (k : ℝ)) ≤ ∑ s ∈ (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 /
          (k : ℝ))),
        arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s)
          (arenaKick (idxFreeU hT u) qs)) :
    stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((regionProj (farHalf (J + 1)))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (hopClockStart qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) ≤ 1 / 100
      ∧ 9 / 25 ≤ stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((regionProj (farHalf (J + 1)))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (hopClockStart qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ∧ stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((regionProj (farHalf (J + 1)))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (hopClockStart qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ 2 / 3 := by
  have hk : 2 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk5r : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by positivity
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hρ0 : (0 : ℝ) ≤ ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hHc := hopClockH_isHermitian hT
    ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hρe : -2 * (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 +
      (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hε1 : (0 : ℝ) ≤ 1 - 1 / (200 * (k : ℝ)) := by
    have : (1 : ℝ) / (200 * (k : ℝ)) ≤ 1 / 1000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have e100 : (1 : ℝ) / (100 * (k : ℝ)) = 1 / (200 * (k : ℝ)) + 1 / (200 * (k : ℝ)) := by
    field_simp
    ring
  have hGdb := abs_releasedObs_le_two e (M := (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))
    (fun p => abs_arenaObs_coincProj_le_one _ _ _ p)
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  obtain ⟨-, -, -, -, -, o6, o7, -, -, -, -, -, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have hPh : (regionProj (farHalf (J + 1))).IsHermitian :=
    regionProj_isHermitian (farHalf (J + 1))
  have hta : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
    sub_nonneg.2 (hθ1.trans o6)
  have ht2 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_nonneg.2 ((hθ1.trans o6).trans o7)
  have hab : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_le_sub_right o7 θ
  have habs : |(scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 +
      (n : ℝ) ^ 2)))).deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
      = (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos (by positivity)]
  obtain ⟨d1, -, -, -⟩ := releasedLate_detector_margin hS hkr
  obtain ⟨n1, n2⟩ := releasedMeetingHop_numbers θ hS hk5r
  have hsand : ∀ t, 0 ≤ t → t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 /
      (k : ℝ)) - θ) →
      (1 - 1 / (200 * (k : ℝ))) * returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
              (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2 + 1 / (2 * (k : ℝ))) (13 / (k : ℝ))))
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t
        ≤ stepShift
          (contMDiff_add_const_smul
        (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
            + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
              ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
          (Matrix.reindex e e (((regionProj (farHalf (J + 1)))
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
        (contMDiff_controlObs (Matrix.reindex e e
          ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
            ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
          ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
            - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
              (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
              • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
          (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
          (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
        (Matrix.reindex e e (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (hopClockStart qs hm hJ θ hn hK e)
          t
      ∧ stepShift
          (contMDiff_add_const_smul
        (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
            + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
              ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
          (Matrix.reindex e e (((regionProj (farHalf (J + 1)))
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
        (contMDiff_controlObs (Matrix.reindex e e
          ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
            ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
          ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
            - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
              (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
              • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
          (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
          (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
        (Matrix.reindex e e (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (hopClockStart qs hm hJ θ hn hK e)
          t
        ≤ returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
              (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ))))
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t
          + ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (200 * (k : ℝ))
              * t) := fun t h0 h1 => by
    have h := stepShift_released_between e (kronecker_add_isHermitian hH' hHc)
      (kronecker_isHermitian hPh (Matrix.isHermitian_one :
        (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian)) hHR
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF _)
      (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
      (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ)))
      (regionProj (aheadArc (K + 1) (Real.pi / 2 + 1 / (2 * (k : ℝ))) (13 / (k : ℝ))))
      (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ))))
      (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (hopClockRay qs))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
      (0 : AddCircle (1 : ℝ))
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
      (scaledTrainF_lift_zero _) (by rw [hρe]; exact hρ0)
      (ε := 1 / (200 * (k : ℝ)))
      (T := (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))
      (fun u hu0 huT => by
        rw [arenaKick_idxCarrierU_kronecker_add_prodRay hH' hPh hHc, arenaKick_hopClockRay hT]
        exact arenaObs_meetProj_between (by omega) _ _ _ _ (hloc u hu0 huT)) h0 h1
    rw [returnDetectorShift_kronecker_add hH' hPh hHc hHR,
      returnDetectorShift_kronecker_add hH' hPh hHc hHR] at h
    rw [← hρe]
    exact h
  obtain ⟨u1, -⟩ := released_region_shift_bounds hk hm hn hmk hmn hmn' hJ hK hθ0 hθ1
    (Q := (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ)))))
    (arenaObs_regionProj_nonneg _) (arenaObs_regionProj_le_one _)
    (ε' := 1 / (200 * (k : ℝ))) (q' := 0)
    (fun τ h0 h1 => arenaObs_outerArc_finePacket_le hn hK hk5 hnk h0 h1)
    (fun τ _ _ => arenaObs_regionProj_nonneg _ _)
  obtain ⟨-, i2⟩ := released_region_shift_bounds hk hm hn hmk hmn hmn' hJ hK hθ0 hθ1
    (Q := (regionProj (aheadArc (K + 1) (Real.pi / 2 + 1 / (2 * (k : ℝ))) (13 / (k : ℝ)))))
    (arenaObs_regionProj_nonneg _) (arenaObs_regionProj_le_one _)
    (ε' := 1) (q' := 1 - 1 / (200 * (k : ℝ)))
    (fun τ _ _ => arenaObs_regionProj_le_one _ _)
    (fun τ h0 h1 => le_arenaObs_innerArc_finePacket hn hK hk5 hnk h0 h1)
  have s1 := (hsand _ hta hab).2
  have s2 := (hsand _ ht2 le_rfl).1
  have a1 : stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((regionProj (farHalf (J + 1)))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (hopClockStart qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (100 * (k : ℝ)) * (1250 *
          ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)) := by
    have h := s1.trans (add_le_add u1 le_rfl)
    have e : ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (100 * (k : ℝ)) * (1250 *
        ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
        = ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (200 * (k : ℝ)) * (1250 *
            ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
          + ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (200 * (k : ℝ)) * (1250 *
              ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)) := by
      rw [e100]
      ring
    rw [e]
    exact h
  have b1 := a1.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0).trans d1)
  have a2 := mul_le_mul_of_nonneg_left i2 hε1
  have e1 : |stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((regionProj (farHalf (J + 1)))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (hopClockStart qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      - stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((regionProj (farHalf (J + 1)))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (hopClockStart qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)|
      ≤ |(scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 +
          (n : ℝ) ^ 2)))).deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
        * (2 * ((1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
          - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))) :=
    abs_stepShift_sub_le _ _ _ _ hGdb (hopClockStart qs hm hJ θ hn hK e) hab
  rw [habs, n2] at e1
  have e3 := (abs_le.1 e1).2
  exact ⟨b1, n1.trans (a2.trans s2), by linarith⟩

/-- **The displacement of the detector on the meeting projector in the control**, with a
clock that hops and stays where it is: at most `1/100` at the second reading time. -/
theorem released_meetingHop_idle_shift_le {J K m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n)
    (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (hloc : ∀ u, 0 ≤ u → u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        - θ) →
      1 - 1 / (200 * (k : ℝ)) ≤ ∑ s ∈ (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 /
          (k : ℝ))),
        arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s)
          (arenaKick (idxFreeU hT u) qs)) :
    stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (hopClockStart qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ 1 / 100 := by
  have hk : 2 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk5r : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by positivity
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hρ0 : (0 : ℝ) ≤ ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hHc := hopClockH_isHermitian hT
    ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hρe : -2 * (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 +
      (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hε1 : (0 : ℝ) ≤ 1 - 1 / (200 * (k : ℝ)) := by
    have : (1 : ℝ) / (200 * (k : ℝ)) ≤ 1 / 1000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have e100 : (1 : ℝ) / (100 * (k : ℝ)) = 1 / (200 * (k : ℝ)) + 1 / (200 * (k : ℝ)) := by
    field_simp
    ring
  have hGdb := abs_releasedObs_le_two e (M := (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))
    (fun p => abs_arenaObs_coincProj_le_one _ _ _ p)
  have hPh : (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian :=
    Matrix.isHermitian_zero
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have ht2 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) := by
    have h1 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) :=
      mul_le_mul (by linarith)
        (by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hk0, one_div_pos.2 hk0])
        (by linarith) (by positivity)
    linarith
  obtain ⟨-, -, -, d4⟩ := releasedLate_detector_margin hS hkr
  have hsand : ∀ t, 0 ≤ t → t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 /
      (k : ℝ)) - θ) →
      (1 - 1 / (200 * (k : ℝ))) * returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
              (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2 + 1 / (2 * (k : ℝ))) (13 / (k : ℝ))))
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t
        ≤ stepShift
          (contMDiff_add_const_smul
        (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
            + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
              ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
          (Matrix.reindex e e (((0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
        (contMDiff_controlObs (Matrix.reindex e e
          ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
            ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
          ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
            - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
              (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
              • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
          (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
          (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
        (Matrix.reindex e e (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (hopClockStart qs hm hJ θ hn hK e)
          t
      ∧ stepShift
          (contMDiff_add_const_smul
        (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
            + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
              ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
          (Matrix.reindex e e (((0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
        (contMDiff_controlObs (Matrix.reindex e e
          ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
            ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
          ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
            - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
              (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
              • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
          (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
          (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
        (Matrix.reindex e e (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (hopClockStart qs hm hJ θ hn hK e)
          t
        ≤ returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
              (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ))))
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t
          + ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (200 * (k : ℝ))
              * t) := fun t h0 h1 => by
    have h := stepShift_released_between e (kronecker_add_isHermitian hH' hHc)
      (kronecker_isHermitian hPh (Matrix.isHermitian_one :
        (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian)) hHR
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF _)
      (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
      (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ)))
      (regionProj (aheadArc (K + 1) (Real.pi / 2 + 1 / (2 * (k : ℝ))) (13 / (k : ℝ))))
      (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ))))
      (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (hopClockRay qs))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
      (0 : AddCircle (1 : ℝ))
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
      (scaledTrainF_lift_zero _) (by rw [hρe]; exact hρ0)
      (ε := 1 / (200 * (k : ℝ)))
      (T := (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))
      (fun u hu0 huT => by
        rw [arenaKick_idxCarrierU_kronecker_add_prodRay hH' hPh hHc, arenaKick_hopClockRay hT]
        exact arenaObs_meetProj_between (by omega) _ _ _ _ (hloc u hu0 huT)) h0 h1
    rw [returnDetectorShift_kronecker_add hH' hPh hHc hHR,
      returnDetectorShift_kronecker_add hH' hPh hHc hHR] at h
    rw [← hρe]
    exact h
  have u1 := released_region_idle_shift_le hk hm hn hJ hK hθ1
    (Q := (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ)))))
    (arenaObs_regionProj_le_one _) (ε' := 1 / (200 * (k : ℝ)))
    (arenaObs_outerArc_finePacket_le hn hK hk5 hnk le_rfl
      (mul_nonneg (by positivity) (by linarith)))
  have s1 := (hsand _ ht2 le_rfl).2
  have a1 : stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (hopClockStart qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (100 * (k : ℝ)) * (1250 *
          ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)) := by
    have h := s1.trans (add_le_add u1 le_rfl)
    have e : ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (100 * (k : ℝ)) * (1250 *
        ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))
        = ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (200 * (k : ℝ)) * (1250 *
            ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))
          + ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (200 * (k : ℝ)) * (1250 *
              ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)) := by
      rw [e100]
      ring
    rw [e]
    exact h
  exact a1.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0).trans d4)

set_option synthInstance.maxSize 1024 in
/-- **The tick readout of the arena of UD-296 with a clock that hops**: pointer `0` is the
event's, pointer `1` the detector's, coupled to the coincidence projector "the return
carrier is at the clock's site or up to the angle `14/k` past it" with the rate
`k/(13750 (m² + n²))`, pointer `2` the stamp's, coupled to the clock's quadrature through
the window `arcWindow (1/6) (7/30) (1/6)` of the detector's angle. The clock has the hop
`T`. -/
def meetingHopReadout {J K : ℕ} (T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ)
    (m k : ℕ) {n : ℕ} (hn : 0 < n)
    (hK : 640000 * n ^ 3 ≤ K + 1) (P : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :=
  stampReadout
    (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e ((P
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (placedClockY (ZMod (J + 1) × Fin 2) (ZMod (K + 1))
        (ZMod (K + 1) × Fin 2)))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)) (contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6))

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The arrival at a clock that hops stops that clock's count.** The arena of UD-296
with a clock of any Hermitian hop `T` from any site ray `qs`, provided the clock stays
where it is: up to the second reading time its weight on the sites within the angle
`1/(2k)` of `π/2` is at least `1 − 1/(200k)`. For `k ≥ 5`, `n ≥ 800 k³`, `m ≤ n` and every
start `θ` of UD-289: there is an open set of starts of the whole arena, containing the
prepared start, such that from each of its starts, on whatever fibre, at every flow time
`t` of `[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, there is a number
`c` for which the three facts "the detector has counted `0` at
`1250 (m² + n²)(π/2 − 1/k) − θ`", "the detector has counted `1` at
`1250 (m² + n²)(π/2 + 6/k) − θ`" and "the stamp has counted `c` at `t`" are recorded facts
of the one run, and `|2π c − R (625π (m² + n²) − θ)| ≤ 62π`, `R = k/(250 (m² + n²))`. -/
theorem released_meetingHop_open_starts {J K m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (hloc : ∀ u, 0 ≤ u → u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        - θ) →
      1 - 1 / (200 * (k : ℝ)) ≤ ∑ s ∈ (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 /
          (k : ℝ))),
        arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s)
          (arenaKick (idxFreeU hT u) qs)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (hopOneRunStart qs hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingHopReadout T m k hn hK
            (regionProj (farHalf (J + 1))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
                * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
            ≤ 62 * Real.pi := by
  have hk : 2 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hR : (0 : ℝ) < ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρ0 : (0 : ℝ) < ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  obtain ⟨-, n2, -, -, -, n8⟩ := releasedReading_numbers ha hb hkr hmnr
  obtain ⟨-, -, -, -, -, o6, o7, -, -, -, -, -, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  obtain ⟨m1, m2, m3⟩ := releasedStamp_numbers θ ha hb hkr
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hPh : (regionProj (farHalf (J + 1))).IsHermitian :=
    regionProj_isHermitian (farHalf (J + 1))
  have hHc := hopClockH_isHermitian hT
    ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hta : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
    sub_nonneg.2 (hθ1.trans o6)
  have ht2 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_nonneg.2 ((hθ1.trans o6).trans o7)
  have hab : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_le_sub_right o7 θ
  have hHs := contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((regionProj (farHalf (J + 1)))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ)
  have hGd :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))))
  have hGd0 := releasedObs_nonpos e (M := (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))
    fun p => arenaObs_coincProj_nonneg _ _ _ p
  have hGdb := abs_releasedObs_le_two e
    (M := (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))
    (fun p => abs_arenaObs_coincProj_le_one _ _ _ p)
  have hKc :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (placedClockY (ZMod (J + 1) × Fin 2) (ZMod (K + 1))
        (ZMod (K + 1) × Fin 2)))))
  have hKb := abs_releasedObs_le_two e
    (M := placedClockY (ZMod (J + 1) × Fin 2) (ZMod (K + 1)) (ZMod (K + 1) × Fin 2))
    (fun p => abs_arenaObs_placedClockY_le_one p)
  have hhd := scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcd := contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hhc := scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcc := contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hw := arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)
  have hcw := contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6)
  have hWb := abs_windowObs_le_two hw
    (fun x => by
      rw [abs_of_nonneg (arcWindow_nonneg _ _ _ _)]
      exact arcWindow_le_one _ _ _ _) hKb
  have hσe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hneg : hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ)) < 0 := by
    have h := hσe
    have hσ0 : (0 : ℝ) < (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
    linarith
  have habs : |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
      = (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos (by positivity)]
  have hl' : hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
      = -(((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) / 2) := by
    have h := hρe
    linarith
  have d0 := stepShift_zero hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e)
  have E3 : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (hopOneRunStart qs hm hJ θ hn hK e) t
      = gatedSineShift ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        (fun u => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
          (1 / 12 + stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) u)) t :=
    fun t => by
      have h := stampShift_released_sine e (kronecker_add_isHermitian hH' hHc)
        (kronecker_isHermitian hPh (Matrix.isHermitian_one :
          (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
        hHR
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        hhd hhc hw (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd hcc hcw 1
        (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ)))
        (placedClockY (ZMod (J + 1) × Fin 2) (ZMod (K + 1)) (ZMod (K + 1) × Fin 2))
        (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (hopClockRay qs))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ))
        (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _)
        (R := ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (fun u => arenaObs_hopClockY_run hH' hPh _ hT _ _ u _ _ _) (1 / 12) rfl t
      dsimp only at h
      rw [hρe] at h
      exact h
  have hWc : Continuous fun u : ℝ => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
      (1 / 12 + stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) u) :=
    continuous_const.sub (hcw.continuous.comp
      (continuous_const.add
        (continuous_stepShift_time hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e))))
  obtain ⟨b1, b2, b3⟩ := released_meetingHop_shift_bounds hT qs hk5 hm hn hmk hnk hmn hmn' hJ hK
      hθ0 hθ1 e hloc
  have hbc : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) :=
    sub_le_sub_right m3 θ
  have hTAC : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) := hab.trans hbc
  have hmono := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (hopClockStart qs hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ)
  have dm : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) a
        ≤ stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) b := fun a b h1 h2 h3 =>
    hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have dA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      0 ≤ stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) u ≤ 1 / 100 := by
    intro u h1 h2
    have e1 := dm 0 u le_rfl h1 (h2.trans hTAC)
    rw [d0] at e1
    exact ⟨e1, (dm u _ h1 h2 hTAC).trans b1⟩
  have dB : ∀ u, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      9 / 25 ≤ stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) u ≤ 17 / 20 := by
    intro u h1 h2
    have e1 : |stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) u
        - stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e)
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)|
        ≤ |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
          * (2 * (u - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))) :=
      abs_stepShift_sub_le hHs hGd hhd hcd hGdb (hopClockStart qs hm hJ θ hn hK e) h1
    rw [habs] at e1
    have e2 : (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
        * (2 * (u - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)))
        ≤ 2 / 11 := by
      rw [← m1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3 := abs_le.1 e1
    have e4 := b3
    exact ⟨b2.trans (dm _ u ht2 h1 h2), by linarith [e3.2]⟩
  have gA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) u) = 1 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dA u h1 h2
      exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_le]; constructor <;> linarith)
  have gB : ∀ u, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) u) = 0 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dB u h1 h2
      have hnn : 0 ≤ 1 / 12
          + stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) u - 1 / 6 := by
        linarith
      exact arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_of_nonneg hnn]; linarith) (by rw [abs_of_nonneg hnn]; linarith)
  have hopen2 : ∀ t, 0 ≤ t →
      t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (hopOneRunStart qs hm hJ θ hn hK e) t
        - ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          / ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          * (1 - Real.cos (((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t))|
        ≤ 0 := fun t h1 h2 => by
    rw [E3 t]
    refine (abs_gatedSineShift_sub_swing_le hWc hR.ne' hρ0.le h1 (ε := 0)
      fun u hu0 hu1 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gA u hu0 (hu1.trans h2), sub_self]
    exact ⟨le_rfl, le_rfl⟩
  have hclosed2 : ∀ s t,
      (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ s →
      s ≤ t → t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (hopOneRunStart qs hm hJ θ hn hK e) t
        - stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (hopOneRunStart qs hm hJ θ hn hK e) s|
        ≤ 0 := fun s t h1 h2 h3 => by
    rw [E3 t, E3 s]
    refine (abs_gatedSineShift_sub_le hWc hρ0.le h2 (C := 0)
      fun u hu1 hu2 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gB u (h1.trans hu1) (hu2.trans h3)]
    norm_num
  obtain ⟨τ, bd, hτ1, hbd0, hbd2, hz1⟩ := exists_mem_stampArrivalStarts hHs hGd hKc hhd hcd
    hhc hcc hw hcw (hopClockStart qs hm hJ θ hn hK e)
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hta hab
    (hmono.mono (Icc_subset_Icc_right hbc))
    (lt_of_le_of_lt b1 (by norm_num))
    (lt_of_lt_of_le (by norm_num) b2)
    (by linarith [(dB _ le_rfl hbc).2])
  have hz2 : (hopOneRunStart qs hm hJ θ hn hK e)
      ∈ stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (hopOneRunStart qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) (1 / 200)
        (101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (1 / 12) (1 / 200) :=
    mem_stampReadingStarts_self hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ (by norm_num)
      (by
        show 2 * |hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))| < _
        rw [hl', abs_neg, abs_of_pos (by positivity)]
        linarith)
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨_, (isOpen_stampArrivalStarts hHs hGd hKc hhd hcd hhc hcc hw hcw τ bd _).inter
    (isOpen_stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ _ _ _ _), ⟨hz1, hz2⟩,
    fun z hz => ?_⟩
  have hcount := stamp_arrival_reading hHs hGd hKc hhd hcd hhc hcc hw hcw hWb hR
    (div_pos hρ0 hR) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 200)
    hτ1 hbd0 hbd2 hta hab hbc hopen2 hclosed2 hz.1 hz.2 (by norm_num) (by norm_num)
    (by rw [n2]; norm_num) (by rw [n2]; norm_num) (by norm_num)
  intro t h1 h2
  obtain ⟨c, hc, hbd⟩ := hcount t h1 h2
  refine ⟨c, hc, ?_⟩
  have eR : ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      = ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ) - 5 := by
    rw [mul_sub, n8]
    ring
  rw [m2, eR] at hbd
  have hA := abs_le.1 hbd
  rw [abs_le]
  constructor <;> linarith [hA.1, hA.2]

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control, on an open set of starts.** With a clock that hops and stays where it
is, and the event pointer coupled to nothing (`P = 0`): there is an open set of starts of
the whole arena, containing the prepared start, such that from each of its starts, on
whatever fibre, at every flow time `t` of `[0, 1250 (m² + n²)(π/2 + 6/k) − θ]`, there is a
number `c` for which "the detector has counted `0` at `1250 (m² + n²)(π/2 + 6/k) − θ`" and
"the stamp has counted `c` at `t`" are recorded facts of the one run, and
`|2π c − R t| ≤ 2π`. -/
theorem released_meetingHop_idle_open_starts {J K m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (hloc : ∀ u, 0 ≤ u → u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        - θ) →
      1 - 1 / (200 * (k : ℝ)) ≤ ∑ s ∈ (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 /
          (k : ℝ))),
        arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s)
          (arenaKick (idxFreeU hT u) qs)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (hopOneRunStart qs hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingHopReadout T m k hn hK
            (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi := by
  have hk : 2 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hR : (0 : ℝ) < ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρ0 : (0 : ℝ) < ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  obtain ⟨-, n2, -, -, -, n8⟩ := releasedReading_numbers ha hb hkr hmnr
  obtain ⟨-, -, -, -, -, o6, o7, -, -, -, -, -, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  obtain ⟨m1, m2, m3⟩ := releasedStamp_numbers θ ha hb hkr
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hPh : (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian :=
    Matrix.isHermitian_zero
  have hHc := hopClockH_isHermitian hT
    ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hta : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
    sub_nonneg.2 (hθ1.trans o6)
  have ht2 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_nonneg.2 ((hθ1.trans o6).trans o7)
  have hab : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_le_sub_right o7 θ
  have hHs := contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ)
  have hGd :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))))
  have hGd0 := releasedObs_nonpos e (M := (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))
    fun p => arenaObs_coincProj_nonneg _ _ _ p
  have hGdb := abs_releasedObs_le_two e
    (M := (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ))))
    (fun p => abs_arenaObs_coincProj_le_one _ _ _ p)
  have hKc :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (placedClockY (ZMod (J + 1) × Fin 2) (ZMod (K + 1))
        (ZMod (K + 1) × Fin 2)))))
  have hKb := abs_releasedObs_le_two e
    (M := placedClockY (ZMod (J + 1) × Fin 2) (ZMod (K + 1)) (ZMod (K + 1) × Fin 2))
    (fun p => abs_arenaObs_placedClockY_le_one p)
  have hhd := scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcd := contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hhc := scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcc := contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hw := arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)
  have hcw := contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6)
  have hWb := abs_windowObs_le_two hw
    (fun x => by
      rw [abs_of_nonneg (arcWindow_nonneg _ _ _ _)]
      exact arcWindow_le_one _ _ _ _) hKb
  have hσe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hneg : hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ)) < 0 := by
    have h := hσe
    have hσ0 : (0 : ℝ) < (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
    linarith
  have habs : |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
      = (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos (by positivity)]
  have hl' : hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
      = -(((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) / 2) := by
    have h := hρe
    linarith
  have d0 := stepShift_zero hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e)
  have E3 : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (hopOneRunStart qs hm hJ θ hn hK e) t
      = gatedSineShift ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        (fun u => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
          (1 / 12 + stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) u)) t :=
    fun t => by
      have h := stampShift_released_sine e (kronecker_add_isHermitian hH' hHc)
        (kronecker_isHermitian hPh (Matrix.isHermitian_one :
          (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
        hHR
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        hhd hhc hw (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd hcc hcw 1
        (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ)))
        (placedClockY (ZMod (J + 1) × Fin 2) (ZMod (K + 1)) (ZMod (K + 1) × Fin 2))
        (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (hopClockRay qs))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ))
        (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _)
        (R := ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (fun u => arenaObs_hopClockY_run hH' hPh _ hT _ _ u _ _ _) (1 / 12) rfl t
      dsimp only at h
      rw [hρe] at h
      exact h
  have hWc : Continuous fun u : ℝ => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
      (1 / 12 + stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) u) :=
    continuous_const.sub (hcw.continuous.comp
      (continuous_const.add
        (continuous_stepShift_time hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e))))
  have d1 := released_meetingHop_idle_shift_le hT qs hk5 hm hn hnk hJ hK hθ0 hθ1 e hloc
  have hmono := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (hopClockStart qs hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
  have dm : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) a
        ≤ stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) b := fun a b h1 h2 h3 =>
    hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have dA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      0 ≤ stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) u ≤ 1 / 100 := by
    intro u h1 h2
    have e1 := dm 0 u le_rfl h1 h2
    rw [d0] at e1
    exact ⟨e1, (dm u _ h1 h2 le_rfl).trans d1⟩
  have gA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) u) = 1 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dA u h1 h2
      exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_le]; constructor <;> linarith)
  have hopen2 : ∀ t, 0 ≤ t →
      t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (hopOneRunStart qs hm hJ θ hn hK e) t
        - ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          / ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          * (1 - Real.cos (((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t))|
        ≤ 0 := fun t h1 h2 => by
    rw [E3 t]
    refine (abs_gatedSineShift_sub_swing_le hWc hR.ne' hρ0.le h1 (ε := 0)
      fun u hu0 hu1 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gA u hu0 (hu1.trans h2), sub_self]
    exact ⟨le_rfl, le_rfl⟩
  have hz1 : (hopOneRunStart qs hm hJ θ hn hK e)
      ∈ stampZeroStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    mem_stampZeroStarts_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw
      (hopClockStart qs hm hJ θ hn hK e)
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hmono
      (lt_of_le_of_lt d1 (by norm_num))
  have hz2 : (hopOneRunStart qs hm hJ θ hn hK e)
      ∈ stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (hopOneRunStart qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) (1 / 200)
        (101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (1 / 12) (1 / 200) :=
    mem_stampReadingStarts_self hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ (by norm_num)
      (by
        show 2 * |hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))| < _
        rw [hl', abs_neg, abs_of_pos (by positivity)]
        linarith)
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨_, (isOpen_stampZeroStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _).inter
    (isOpen_stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ _ _ _ _), ⟨hz1, hz2⟩,
    fun z hz => ?_⟩
  exact stamp_idle_reading hHs hGd hKc hhd hcd hhc hcc hw hcw hR
    (div_pos hρ0 hR) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 200)
    hopen2 hz.1 hz.2 (by norm_num) (by norm_num)
    (by rw [n2]; norm_num) (by rw [n2]; norm_num)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The arrival at a clock that hops stops that clock's count, from a set of starts of
positive measure.** With a clock that hops and stays where it is: the set of starts of the
whole arena from which the detector on the meeting projector has counted `0` and then `1`
at the two flow times of UD-285 and, at every flow time of
`[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, the stamp has counted a `c`
with `|2π c − R (625π (m² + n²) − θ)| ≤ 62π`, all as facts of the one run, has positive
measure for the measure of the dynamics. -/
theorem released_meetingHop_measure_pos {J K m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (hloc : ∀ u, 0 ≤ u → u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        - θ) →
      1 - 1 / (200 * (k : ℝ)) ≤ ∑ s ∈ (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 /
          (k : ℝ))),
        arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s)
          (arenaKick (idxFreeU hT u) qs)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingHopReadout T m k hn hK
            (regionProj (farHalf (J + 1))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
                * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
            ≤ 62 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_meetingHop_open_starts hT qs hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 e hloc
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control, from a set of starts of positive measure.** With a clock that hops and
stays where it is, and the event pointer coupled to nothing: the set of starts from which
the detector has counted `0` at `1250 (m² + n²)(π/2 + 6/k) − θ` and, at every flow time `t`
up to it, the stamp has counted a `c` with `|2π c − R t| ≤ 2π`, as facts of the one run,
has positive measure for the measure of the dynamics. -/
theorem released_meetingHop_idle_measure_pos {J K m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (hloc : ∀ u, 0 ≤ u → u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        - θ) →
      1 - 1 / (200 * (k : ℝ)) ≤ ∑ s ∈ (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 /
          (k : ℝ))),
        arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s)
          (arenaKick (idxFreeU hT u) qs)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingHopReadout T m k hn hK
            (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_meetingHop_idle_open_starts hT qs hk5 hm hn hnk hmn hJ hK hθ0 hθ1 e hloc
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

end Instance

end CSD.RecordLayer

end
