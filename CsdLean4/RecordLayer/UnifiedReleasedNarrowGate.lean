/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedStamp

/-!
# The released return: a narrow gate, and a clock that hops

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22 (d); link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4,
condition R7; route (γ8i) of the task plans; contract UD-295).

In UD-285 to UD-294 the detector on the return carrier reads the far half of the ring, a
quarter turn either side of its middle. Here it reads a narrow arc: the sites from the angle
`π/2` to the angle `π/2 + 14/k`. The arc begins where the far half begins, so the times of
UD-285 stand, and its width tends to `0` as the margin index `k` grows. The stamp of UD-292
is stopped by this detector's record. The clock whose ticks the stamp counts may hop: its
Hamiltonian is any Hermitian `T` on its sites plus the two levels, and it starts in any
site ray.

* `aheadArc`, `mem_aheadArc`, `aheadArc_subset_farHalf`, `clockSite_angle`,
  ★ `clockSite_mem_aheadArc` — the sites at angles in `[a, a + w]`; on a ring of `4H` sites
  the site `H` is the first site of the arc from `π/2`;
* ★★ `regionWeight_fine_arc` — **while the fine packet's predicted position is at least `δ`
  inside the arc, its weight outside the arc times `1 − cos δ` is at most `1/(6n)`**;
* `arenaObs_regionProj_free_finePacket`, `arenaObs_regionProj_mono`,
  ★★ `le_arenaObs_arc_finePacket` — for `n ≥ 100 k³` and `k ≥ 5` the free packet's occupancy
  of the arc from `π/2` of width `14/k` is at least `1 − 1/(100k)` at its own times in
  `[1250 n² (π/2 + 1/k), 1250 n² (π/2 + 13/k)]`;
* `returnDetectorShift_mono_obs` — a detector reading less is displaced less;
* ★★ `released_arc_shift_bounds`, `released_arc_idle_shift_le` — the displacement of the
  detector on the arc at the prepared start of UD-285: at most `1/100` at the first reading
  time, between `9/25` and `2/3` at the second; at most `1/100` in the control;
* `hopClockH`, `hopClockH_isHermitian`, `hopClockH_zero`, `hopClockRay`,
  ★ `arenaKick_hopClockRay`, ★★ `arenaObs_hopClockY_run` — a clock with a hop `T`: it moves
  on its sites and its levels run, each on its own, so its quadrature reads `sin(R u)`
  along the released run from any site ray;
* `hopClockStart`, `hopOneRunStart`, `narrowStampReadout` — the arena of UD-292 with the
  detector on the arc and the clock with the hop `T`;
* ★★★ `released_narrow_open_starts`, ★★★ `released_narrow_measure_pos` — **the arrival at a
  narrow gate stops the count of a clock that hops**: the statements of UD-293 and UD-294
  with the detector on the arc, for `k ≥ 5`, `m ≤ n`, every Hermitian `T` and every site
  ray of the clock;
* ★★★ `released_narrow_idle_open_starts`, ★★★ `released_narrow_idle_measure_pos` — the
  control.

## Honest scope

⚠️ **The arc is narrow in angle, not in sites.** Its width is `14/k` of a radian, the
fraction `7/(πk)` of the ring, for `k ≥ 5`. The ring has at least `640000 n³` sites and
`n ≥ 100 k³`, so the arc holds many sites and grows in sites as `k` grows. No gate of a
fixed number of sites is reached: the packet bound of `regionWeight_ringPacket_le` needs
the margin `1/k` to stay large against `n^(-1/2)`.

⚠️ **The event ring is no larger than the return ring** (`m ≤ n`). The arc has to hold the
return carrier for every value its released clock can have at the second reading, and the
bound on that clock is the crude one, release at the earliest time. With `m ≤ n` that is the
angle `π/2 + 13/k`.

⚠️ **The clock's place is not used.** The detector's term is the region projector of the
arc, a fixed set of sites. The stamp reads the clock's quadrature wherever the clock is.
That is why any hop and any site ray are allowed: the clock may drift or spread over the
whole ring and the statement does not change. On a ring of `4H` sites a clock on the site
`H` is on the first site of the arc (`clockSite_mem_aheadArc`), but no term of the energy
compares the clock's site with the return carrier's. A detector coupled to the coincidence projector
of the two sites would do that; a pointer coupled to a bare coincidence projector is not
among the admitted terms (UA-18 (c) has it times a clock's level swap).

⚠️ **The clock's levels do not feel its motion.** The Hamiltonian is
`T ⊗ 1 + 1 ⊗ diag(0, R)`: a moving clock ticks at the same rate `R` in flow time as one at
rest. It is not UA-12's device, whose tick is the carrier's rest energy, and no dilation
can be read from it.

⚠️ **The count is held on the same short window** as in UD-292, up to
`1250 (m² + n²)(π/2 + 8/k) − θ`. The return carrier leaves the arc later, and nothing is
said after the window.

⚠️ **Everything else as UD-292 to UD-294**: a stopped count and not a copy, fixed late
(thirty-one ticks), a smooth window of the detector's angle, the measure the symplectic
volume times Haar, the open set without a size, flow times, the speeds and `c = 1`
supplied.

No new assumption: the detector's term is the region projector of UD-285 on a smaller
region.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-8, UA-12,
UA-15, UA-17, UA-18, UA-20, UA-22, UO-26, UD-108, UD-285, UD-287, UD-289, UD-292, UD-293,
UD-294, UD-295; §9.4, R7); `specs/unified-records-spacetime-task-plans.md` (§9, route (γ8i));
`RecordLayer/DiracArrival.lean` (`regionWeight_ringPacket_le`, `farHalf`, `angle_farHalf`);
`RecordLayer/DiracTiming.lean` (`cos_le_cos_of_abs`); `RecordLayer/UnifiedFineTransit.lean`
(`finePacket`, `fine_budget`, `regionWeight_fine_near`);
`RecordLayer/UnifiedReleasedLocated.lean` (`fineTail_le`, `arenaObs_farHalf_finePacket_le`);
`RecordLayer/UnifiedReleasedOpen.lean` (`released_detector_late_shift_bounds`,
`released_shifted_shift_bounds`, `released_shifted_idle_shift_le`);
`RecordLayer/UnifiedReleasedStamp.lean` (`stamp_arrival_reading`, `stamp_idle_reading`,
`released_stamp_open_starts`, `placedClockY`); `RecordLayer/UnifiedReleasedReading.lean`
(`tickClockH`, `arenaObs_tickClockY`, `arenaKick_idxCarrierU_kronecker_add_prodRay`);
`RecordLayer/UnifiedReleasedPlacedClock.lean` (`placedClockH`: the clock with no hop);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### An arc of sites -/

section Arc

variable {L : ℕ} [NeZero L]

open Classical in
/-- **The sites at angles in `[a, a + w]`**, the angle of the site `s` being `2π s / L`. -/
def aheadArc (L : ℕ) [NeZero L] (a w : ℝ) : Finset (ZMod L) :=
  Finset.univ.filter fun s =>
    a ≤ 2 * Real.pi * s.val / L ∧ 2 * Real.pi * s.val / L ≤ a + w

theorem mem_aheadArc {a w : ℝ} {s : ZMod L} :
    s ∈ aheadArc L a w ↔ a ≤ 2 * Real.pi * s.val / L ∧ 2 * Real.pi * s.val / L ≤ a + w := by
  simp [aheadArc]

/-- The angle of a site is in `[0, 2π)`. -/
theorem siteAngle_mem (s : ZMod L) :
    0 ≤ 2 * Real.pi * s.val / L ∧ 2 * Real.pi * s.val / L < 2 * Real.pi := by
  have hπ := Real.pi_pos
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hk : (s.val : ℝ) < L := by exact_mod_cast s.val_lt
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hLpos]
  nlinarith

/-- An arc inside `[π/2, 3π/2]` is part of the far half. -/
theorem aheadArc_subset_farHalf (h64 : 640000 ≤ L) {a w : ℝ} (ha : Real.pi / 2 ≤ a)
    (hw : a + w ≤ 3 * Real.pi / 2) : aheadArc L a w ⊆ farHalf L := by
  intro s hs
  obtain ⟨h1, h2⟩ := mem_aheadArc.1 hs
  by_contra hn
  rcases (angle_farHalf h64 s).2 hn with ⟨-, h3⟩ | ⟨h3, -⟩ <;> linarith

/-- On a ring of `4H` sites the site `H` is at the angle `π/2`. -/
theorem clockSite_angle {H : ℕ} (hL : L = 4 * H) :
    2 * Real.pi * (((H : ℕ) : ZMod L)).val / L = Real.pi / 2 := by
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hHL : H < L := by omega
  have hH0 : (0 : ℝ) < H := by
    have : 0 < H := by omega
    exact_mod_cast this
  have hLr : (L : ℝ) = 4 * H := by exact_mod_cast hL
  rw [ZMod.val_natCast_of_lt hHL, hLr]
  field_simp
  ring

/-- ★ **On a ring of `4H` sites the site `H` is the first site of the arc from `π/2`.** -/
theorem clockSite_mem_aheadArc {H : ℕ} (hL : L = 4 * H) {w : ℝ} (hw : 0 ≤ w) :
    ((H : ℕ) : ZMod L) ∈ aheadArc L (Real.pi / 2) w := by
  rw [mem_aheadArc, clockSite_angle hL]
  exact ⟨le_rfl, by linarith⟩

variable {n : ℕ} (hn : 0 < n) (hL : 640000 * n ^ 3 ≤ L)
include hn hL

/-- ★★ **While the predicted position is at least the angle `δ` inside the arc, the weight
outside the arc times `1 − cos δ` is at most `1/(6n)`**: for
`1250 n² (a + δ) ≤ t ≤ 1250 n² (a + w − δ)`, the arc inside `[0, 3π/2]`. -/
theorem regionWeight_fine_arc {a w δ t : ℝ} (ha0 : 0 ≤ a) (haw : a + w ≤ 3 * Real.pi / 2)
    (hδ0 : 0 ≤ δ) (ht0 : 1250 * (n : ℝ) ^ 2 * (a + δ) ≤ t)
    (ht : t ≤ 1250 * (n : ℝ) ^ 2 * (a + w - δ)) :
    (1 - regionWeight (finePacket (L := L) n t) (aheadArc L a w)) * (1 - Real.cos δ)
      ≤ 1 / (6 * (n : ℝ)) := by
  have hπ := Real.pi_pos
  have hr : (0 : ℝ) < n := by exact_mod_cast hn
  have hr2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hr 2
  have hθ0 : a + δ ≤ 1 / (1250 * (n : ℝ) ^ 2) * t := by
    rw [one_div, le_inv_mul_iff₀ (by positivity)]
    exact ht0
  have hθ : 1 / (1250 * (n : ℝ) ^ 2) * t ≤ a + w - δ := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact ht
  have h := regionWeight_ringPacket_le (L := L) (c := 1) (μ := 3)
    (ℓ := 2000 * Real.pi * (n : ℝ) ^ 2) (P := 4) (D := 1 / (125 * (n : ℝ))) (p₀ := 4)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (by positivity)
    (fine_win hn hL) (fine_spread hn) _ (fine_norm hn hL) (B := (aheadArc L a w)ᶜ)
    (γ := Real.cos δ) t
    (fun k hk => by
      rw [omega_fine hn]
      obtain ⟨g0, g1⟩ := siteAngle_mem k
      have hk' : ¬ (a ≤ 2 * Real.pi * k.val / L ∧ 2 * Real.pi * k.val / L ≤ a + w) :=
        fun hc => (Finset.mem_compl.1 hk) (mem_aheadArc.2 hc)
      rcases lt_or_ge (2 * Real.pi * k.val / L) a with h1 | h1
      · apply cos_le_cos_of_abs hδ0 <;> rw [abs_of_neg (by linarith)] <;> linarith
      · have h2 : a + w < 2 * Real.pi * k.val / L := by
          by_contra hc
          exact hk' ⟨h1, not_lt.1 hc⟩
        apply cos_le_cos_of_abs hδ0 <;> rw [abs_of_pos (by linarith)] <;> linarith)
  have ht0' : 0 ≤ t := le_trans (by positivity) ht0
  have hδr := mul_nonneg hr2.le hδ0
  have hπr := mul_pos hπ hr2
  have hb := fine_budget hn hL ht0' (by nlinarith)
  have hsum := regionWeight_add_compl (finePacket (L := L) n t) (aheadArc L a w)
  have hnorm := (dirac_packet_limit (L := L) (c := 1) (μ := 3)
    (ℓ := 2000 * Real.pi * (n : ℝ) ^ 2) (P := 4) (D := 1 / (125 * (n : ℝ))) (p₀ := 4)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (by positivity)
    (fine_win hn hL) (fine_spread hn) _ (fine_norm hn hL)).1 t
  unfold finePacket at hb h hsum ⊢
  rw [hnorm, Complex.one_re] at hsum
  have e : 1 - regionWeight (ringPacket (L := L) 1 3 (2000 * Real.pi * (n : ℝ) ^ 2)
      (Finset.Ico (4000 * (n : ℤ) ^ 2) (4000 * (n : ℤ) ^ 2 + ((8 * n : ℕ) : ℤ)))
      (fun _ => ((1 / Real.sqrt ((8 * n : ℕ) : ℝ) : ℝ) : ℂ)) t) (aheadArc L a w)
      = regionWeight (ringPacket (L := L) 1 3 (2000 * Real.pi * (n : ℝ) ^ 2)
      (Finset.Ico (4000 * (n : ℤ) ^ 2) (4000 * (n : ℤ) ^ 2 + ((8 * n : ℕ) : ℤ)))
      (fun _ => ((1 / Real.sqrt ((8 * n : ℕ) : ℝ) : ℝ) : ℂ)) t) (aheadArc L a w)ᶜ := by
    linarith
  rw [e]
  linarith

end Arc

/-! ### The free packet's occupancy of the arc -/

section Occupancy

variable {K n k : ℕ}

/-- Along the uncoupled carrier the expectation of a region's projector is the fine packet's
weight on the region. -/
theorem arenaObs_regionProj_free_finePacket (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (B : Finset (ZMod (K + 1))) (s : ℝ) :
    arenaObs (regionProj B)
        (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) s)
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)))
      = regionWeight (finePacket (L := K + 1) n s) B := by
  rw [arenaObs_regionProj_free_chainRay, chainProp_finePacket, fine_chainInner hn hK 0,
    Complex.one_re, div_one]

/-- A smaller region has a smaller occupancy, at every ray. -/
theorem arenaObs_regionProj_mono {A B : Finset (ZMod (K + 1))} (h : A ⊆ B)
    (p : GenArena (ZMod (K + 1) × Fin 2)) :
    arenaObs (regionProj A) p ≤ arenaObs (regionProj B) p := by
  have h0 := arenaObs_regionProj_nonneg (B \ A) p
  rw [arenaObs_regionProj] at h0
  rw [arenaObs_regionProj B, ← Finset.sum_sdiff h, ← arenaObs_regionProj A]
  linarith

/-- ★★ **Once the fine packet is the angle `1/k` inside the arc from `π/2` of width `14/k`,
its free occupancy of the arc is at least `1 − 1/(100k)`**: for `n ≥ 100 k³` and `k ≥ 5`, at
its own times in `[1250 n² (π/2 + 1/k), 1250 n² (π/2 + 13/k)]`. -/
theorem le_arenaObs_arc_finePacket (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (hk : 5 ≤ k) (hnk : 100 * k ^ 3 ≤ n) {τ : ℝ}
    (h0 : 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) ≤ τ)
    (h1 : τ ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 13 / (k : ℝ))) :
    1 - 1 / (100 * (k : ℝ))
      ≤ arenaObs (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
        (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) τ)
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))) := by
  have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hkr : (1 : ℝ) ≤ k := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hnr : (100 : ℝ) * (k : ℝ) ^ 3 ≤ n := by exact_mod_cast hnk
  have hπ0 := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hx0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one hk0]
    exact hkr
  have h14 : (14 : ℝ) / (k : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hk0]
    nlinarith
  have e13 : Real.pi / 2 + 14 / (k : ℝ) - 1 / (k : ℝ) = Real.pi / 2 + 13 / (k : ℝ) := by
    ring
  have hw1 := arenaObs_regionProj_le_one (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ)))
    (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) τ)
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)))
  rw [arenaObs_regionProj_free_finePacket hn hK _ τ] at hw1 ⊢
  have key := fineTail_le hkr hnr (sub_nonneg.2 hw1) (two_fifths_sq_le_one_sub_cos hx0 hx1)
    (regionWeight_fine_arc (L := K + 1) hn hK (by positivity) (by linarith) hx0 h0
      (by rw [e13]; exact h1))
  linarith

end Occupancy

/-! ### A detector that reads less is displaced less -/

section Mono

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {HR : Matrix κ κ ℂ} {f b h : ℝ → ℝ}

/-- With a rate `ρ ≥ 0`, a detector whose observable reads less at every ray is displaced
less at every flow time. -/
theorem returnDetectorShift_mono_obs (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hh : Function.Periodic h 1)
    (hbc : Continuous b) (c : ℝ) {Q Q' : Matrix κ κ ℂ}
    (hQ : ∀ p : GenArena κ, arenaObs Q p ≤ arenaObs Q' p) (pa : GenArena ι) (r : GenArena κ)
    (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) {χ₂ : AddCircle (1 : ℝ)}
    (hρ : 0 ≤ -2 * hh.deriv_periodic.lift χ₂) {t : ℝ} (ht : 0 ≤ t) :
    returnDetectorShift hHa hP hHR hf hh b c Q pa r a₀ φ χ₂ t
      ≤ returnDetectorShift hHa hP hHR hf hh b c Q' pa r a₀ φ χ₂ t := by
  rw [returnDetectorShift_eq, returnDetectorShift_eq]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht
    ((continuous_arenaObs_returnClock hHa hP hHR hf hbc c Q pa r a₀ φ).intervalIntegrable 0 t)
    ((continuous_arenaObs_returnClock hHa hP hHR hf hbc c Q' pa r a₀ φ).intervalIntegrable 0 t)
    fun _ _ => hQ _) hρ

end Mono

/-! ### The detector on the arc: its displacement at the prepared start -/

/-- ★★ **The displacement of the detector on the arc at the prepared start of UD-285**, on
the fibres `0`, for `k ≥ 5` and `m ≤ n`: at most `1/100` at the first reading time, between
`9/25` and `2/3` at the second. -/
theorem released_arc_shift_bounds {J K m n k : ℕ} (hk5 : 5 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))) :
    returnDetectorShift (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
        (regionProj_isHermitian (farHalf (J + 1)))
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
        (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
        (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) ≤ 1 / 100
      ∧ 9 / 25 ≤ returnDetectorShift (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
        (regionProj_isHermitian (farHalf (J + 1)))
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
        (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
        (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ∧ returnDetectorShift (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
        (regionProj_isHermitian (farHalf (J + 1)))
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
        (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
        (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ 2 / 3 := by
  have hk : 2 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk5r : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have hπ3 := Real.pi_gt_three
  have harc : aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ)) ⊆ farHalf (K + 1) :=
    aheadArc_subset_farHalf (fine_sites hn hK) le_rfl (by
      have h14 : (14 : ℝ) / (k : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith)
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
  obtain ⟨d1, d2, d3, -⟩ := releasedLate_detector_margin hS hkr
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
  obtain ⟨b1, b2, b3⟩ := released_detector_late_shift_bounds hH hPh hHR
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)).continuous
    (c := 1) (by norm_num) (Q := regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
    (arenaObs_regionProj_nonneg _) (arenaObs_regionProj_le_one _)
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
    (ε' := 1 / (100 * (k : ℝ))) (q' := 1 - 1 / (100 * (k : ℝ)))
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
    (fun τ hτ hτ1 => (arenaObs_regionProj_mono harc _).trans
      (arenaObs_farHalf_finePacket_le hn hK (by omega) hnk hτ hτ1))
    (fun τ hτ hτ1 => le_arenaObs_arc_finePacket hn hK hk5 hnk hτ hτ1)
    (by rw [sub_sub_sub_cancel_right]; exact c1)
    (by rw [sub_sub_sub_cancel_right]; exact c2)
    (by rw [sub_sub_sub_cancel_right]; exact c3')
  rw [hρe] at b1 b2 b3
  rw [sub_sub_sub_cancel_right] at b2 b3
  exact ⟨b1.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0).trans d1),
    d2.trans b2,
    b3.trans ((mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) _) hρ0).trans d3)⟩

/-- **The displacement of the detector on the arc at the prepared start of the control**, on
the fibres `0`: at most `1/100` at the second reading time. -/
theorem released_arc_idle_shift_le {J K m n k : ℕ} (hk5 : 5 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hnk : 100 * k ^ 3 ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))) :
    returnDetectorShift (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
        (Matrix.isHermitian_zero :
          (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian)
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
        (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
        (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ 1 / 100 := by
  have hk : 2 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk5r : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hπ3 := Real.pi_gt_three
  have hπ1 := Real.pi_gt_d2
  have harc : aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ)) ⊆ farHalf (K + 1) :=
    aheadArc_subset_farHalf (fine_sites hn hK) le_rfl (by
      have h14 : (14 : ℝ) / (k : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hk0]
        nlinarith
      linarith)
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have hT : 0 ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ := by
    have h1 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) :=
      mul_le_mul (by linarith)
        (by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hk0, one_div_pos.2 hk0])
        (by linarith) (by positivity)
    linarith
  exact (returnDetectorShift_mono_obs _ _ _ _ _
    (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)).continuous 1
    (fun p => arenaObs_regionProj_mono harc p) _ _ _ _
    (by rw [hρe]; positivity) hT).trans
    (released_shifted_idle_shift_le hk hm hn hnk hJ hK hθ0 hθ1)

/-! ### A clock that hops -/

section HopClock

variable {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Fintype κ] [DecidableEq κ] {T : Matrix S S ℂ} {Ha P : Matrix ι ι ℂ} {f : ℝ → ℝ}

/-- **The Hamiltonian of a clock that hops**: `T` on its sites, and two levels `0`, `R` at
every site. The levels do not feel the motion. -/
def hopClockH (T : Matrix S S ℂ) (R : ℝ) : Matrix (S × Fin 2) (S × Fin 2) ℂ :=
  T ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : Matrix S S ℂ) ⊗ₖ tickClockH R

omit [Fintype S] in
theorem hopClockH_isHermitian (hT : T.IsHermitian) (R : ℝ) : (hopClockH T R).IsHermitian :=
  kronecker_add_isHermitian hT (tickClockH_isHermitian R)

omit [Fintype S] in
/-- With no hop it is the clock of UD-289. -/
theorem hopClockH_zero (R : ℝ) : hopClockH (0 : Matrix S S ℂ) R = placedClockH S R := by
  rw [hopClockH, Matrix.zero_kronecker, zero_add]
  rfl

/-- **A clock with the site ray `qs`**, its levels in the equal superposition. -/
def hopClockRay (qs : GenArena S) : GenArena (S × Fin 2) :=
  prodRay qs (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)

/-- ★ **The clock moves on its sites and its levels run**, each on its own. -/
theorem arenaKick_hopClockRay (hT : T.IsHermitian) (R u : ℝ) (qs : GenArena S) :
    arenaKick (idxFreeU (hopClockH_isHermitian hT R) u) (hopClockRay qs)
      = prodRay (arenaKick (idxFreeU hT u) qs)
        (arenaKick (idxFreeU (tickClockH_isHermitian R) u)
          (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)) := by
  have hP : (0 : Matrix S S ℂ).IsHermitian := Matrix.isHermitian_zero
  have e3 := arenaKick_idxCarrierU_kronecker_add_prodRay hT hP (tickClockH_isHermitian R)
    (scaledTrainF_periodic 1) (0 : AddCircle (1 : ℝ)) u qs
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
  rw [idxCarrierU_of_lift_eq_zero _ _ _ (scaledTrainF_lift_zero 1),
    idxCarrierU_of_lift_eq_zero _ _ _ (scaledTrainF_lift_zero 1)] at e3
  exact e3

/-- ★★ **The quadrature of a clock that hops is the clock's sine along the released run**,
wherever the clock and the return carrier are. -/
theorem arenaObs_hopClockY_run (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hf : Function.Periodic f 1) (hT : T.IsHermitian) (R : ℝ) (φ : AddCircle (1 : ℝ))
    (u : ℝ) (pa : GenArena ι) (qs : GenArena S) (r : GenArena κ) :
    arenaObs (placedClockY ι S κ)
      (prodRay (arenaKick (idxCarrierU
          (kronecker_add_isHermitian hHa (hopClockH_isHermitian hT R))
          (kronecker_isHermitian hP (Matrix.isHermitian_one :
            (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ).IsHermitian)) hf φ u)
          (prodRay pa (hopClockRay qs))) r)
      = Real.sin (R * u) := by
  rw [arenaKick_idxCarrierU_kronecker_add_prodRay hHa hP (hopClockH_isHermitian hT R),
    arenaKick_hopClockRay hT, arenaObs_placedClockY, arenaObs_tickClockY]

end HopClock

/-! ### The instance: the arrival at a narrow gate stops the count -/

section Instance

variable {N : ℕ}

/-- **The prepared start of the arena with one added pointer**: the event packet at `θ`, the
clock with the site ray `qs`, the return packet, the event pointer at `1/6` and the
detector's pointer at `1/12`, both fibres `0`. -/
def hopClockStart {J K : ℕ} (qs : GenArena (ZMod (K + 1))) {m n : ℕ} (hm : 0 < m)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (θ : ℝ) (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    KSigma (N + 1) × KTorus :=
  ((idxArenaEquiv e (prodRay
      (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
      (hopClockRay qs))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
    ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

/-- **The prepared start with the stamp**: as `hopClockStart`, the stamp's pointer at `1/12`
on the fibre `0`. -/
def hopOneRunStart {J K : ℕ} (qs : GenArena (ZMod (K + 1))) {m n : ℕ} (hm : 0 < m)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (θ : ℝ) (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    TriSigma N :=
  (hopClockStart qs hm hJ θ hn hK e,
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

set_option synthInstance.maxSize 1024 in
/-- **The tick readout of the arena of UD-292 with the detector on a narrow arc and a clock
with the hop `T`**: pointer `0` is the event's, pointer `1` the detector's, coupled to the
arc from `π/2` of width `14/k` of the return carrier's ring with the rate
`k/(13750 (m² + n²))`, pointer `2` the stamp's, coupled to the clock's quadrature through
the window `arcWindow (1/6) (7/30) (1/6)` of the detector's angle. -/
def narrowStampReadout {J K : ℕ} (T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ) (m k : ℕ)
    {n : ℕ} (hn : 0 < n)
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
      (Matrix.reindex e e ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ)))))))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (placedClockY (ZMod (J + 1) × Fin 2) (ZMod (K + 1))
        (ZMod (K + 1) × Fin 2)))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)) (contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6))

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The arrival at a narrow gate stops the count of a clock that hops.** The arena of
UD-292 with the detector on the arc from `π/2` of width `14/k` of the return carrier's ring
and a clock with any Hermitian hop `T` and any site ray `qs`, for `k ≥ 5`, `m ≤ n` and
every start `θ` of UD-289: there is an open set of starts of the whole arena,
containing the prepared start, such that from each of its starts, on whatever fibre, at
every flow time `t` of
`[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, there is a number `c` for
which the three facts "the detector has counted `0` at `1250 (m² + n²)(π/2 − 1/k) − θ`",
"the detector has counted `1` at `1250 (m² + n²)(π/2 + 6/k) − θ`" and "the stamp has
counted `c` at `t`" are recorded facts of the one run, and
`|2π c − R (625π (m² + n²) − θ)| ≤ 62π`, `R = k/(250 (m² + n²))`. -/
theorem released_narrow_open_starts {J K m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (hopOneRunStart qs hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (narrowStampReadout T m k hn hK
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
      (Matrix.reindex e e ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ)))))))
  have hGd0 := releasedDetectorObs_nonpos e
    (ι := (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
    (Q := regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
    fun p => arenaObs_one_kronecker_regionProj_nonneg _ p
  have hGdb := abs_releasedObs_le_two e
    (M := (1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
      ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
    (fun p => abs_arenaObs_one_kronecker_regionProj_le_one _ p)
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
  have E1 : ∀ t : ℝ, stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) t
      = returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) hhd
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t := fun t =>
    (stepShift_released e (kronecker_add_isHermitian hH' hHc)
      (kronecker_isHermitian hPh (Matrix.isHermitian_one :
        (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
      hHR
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      hhd (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd 1
      (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
      (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (hopClockRay qs))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
      (0 : AddCircle (1 : ℝ))
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
      (scaledTrainF_lift_zero _) t).trans
    (returnDetectorShift_kronecker_add hH' hPh hHc hHR _ hhd _ 1 _ _ _ _ _ _ _ t)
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
        ((1 : Matrix _ _ ℂ) ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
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
  obtain ⟨b1, b2, b3⟩ := released_arc_shift_bounds hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1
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
    exact ⟨e1, (dm u _ h1 h2 hTAC).trans ((E1 _).le.trans b1)⟩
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
    have e4 := (E1
      (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)).le.trans b3
    exact ⟨(b2.trans (E1 _).ge).trans (dm _ u ht2 h1 h2), by linarith [e3.2]⟩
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
    ((E1 _).trans_lt (lt_of_le_of_lt b1 (by norm_num)))
    (lt_of_lt_of_le (by norm_num) (b2.trans (E1 _).ge))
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
/-- ★★★ **The control, on an open set of starts.** With the detector on the arc and the event
pointer coupled to nothing (`P = 0`): there is an open set of starts of the whole arena,
containing the prepared start, such that from each of its starts, on whatever fibre, at
every flow time `t` of `[0, 1250 (m² + n²)(π/2 + 6/k) − θ]`, there is a number `c` for which
"the detector has counted `0` at `1250 (m² + n²)(π/2 + 6/k) − θ`" and "the stamp has counted
`c` at `t`" are recorded facts of the one run, and `|2π c − R t| ≤ 2π`. -/
theorem released_narrow_idle_open_starts {J K m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (hopOneRunStart qs hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (narrowStampReadout T m k hn hK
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
      (Matrix.reindex e e ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ)))))))
  have hGd0 := releasedDetectorObs_nonpos e
    (ι := (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
    (Q := regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
    fun p => arenaObs_one_kronecker_regionProj_nonneg _ p
  have hGdb := abs_releasedObs_le_two e
    (M := (1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
      ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
    (fun p => abs_arenaObs_one_kronecker_regionProj_le_one _ p)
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
  have E1 : ∀ t : ℝ, stepShift hHs hGd hhd hcd (hopClockStart qs hm hJ θ hn hK e) t
      = returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) hhd
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t := fun t =>
    (stepShift_released e (kronecker_add_isHermitian hH' hHc)
      (kronecker_isHermitian hPh (Matrix.isHermitian_one :
        (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
      hHR
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      hhd (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd 1
      (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
      (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (hopClockRay qs))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
      (0 : AddCircle (1 : ℝ))
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
      (scaledTrainF_lift_zero _) t).trans
    (returnDetectorShift_kronecker_add hH' hPh hHc hHR _ hhd _ 1 _ _ _ _ _ _ _ t)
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
        ((1 : Matrix _ _ ℂ) ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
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
  have d1 := released_arc_idle_shift_le hk5 hm hn hnk hJ hK hθ0 hθ1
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
    exact ⟨e1, (dm u _ h1 h2 le_rfl).trans ((E1 _).le.trans d1)⟩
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
      ((E1 _).trans_lt (lt_of_le_of_lt d1 (by norm_num)))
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
/-- ★★★ **The arrival at a narrow gate stops the count, from a set of starts of positive
measure.** The set of starts of the whole arena from which the detector on the arc has
counted `0` and then `1` at the two flow times of UD-285 and, at every flow time of
`[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, the stamp has counted a `c`
with `|2π c − R (625π (m² + n²) − θ)| ≤ 62π`, all as facts of the one run, has positive
measure for the measure of the dynamics. -/
theorem released_narrow_measure_pos {J K m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (narrowStampReadout T m k hn hK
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
    released_narrow_open_starts hT qs hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 e
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control, from a set of starts of positive measure.** With the detector on the
arc and the event pointer coupled to nothing: the set of starts from which the detector has
counted `0` at `1250 (m² + n²)(π/2 + 6/k) − θ` and, at every flow time `t` up to it, the
stamp has counted a `c` with `|2π c − R t| ≤ 2π`, as facts of the one run, has positive
measure for the measure of the dynamics. -/
theorem released_narrow_idle_measure_pos {J K m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (narrowStampReadout T m k hn hK
            (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_narrow_idle_open_starts hT qs hk5 hm hn hnk hmn hJ hK hθ0 hθ1 e
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

end Instance

end CSD.RecordLayer

end
