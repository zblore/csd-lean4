/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedNarrowGate

/-!
# The released return: a gate at the clock's place

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22 (d); link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4,
condition R7; route (γ8j) of the task plans; contract UD-296; first use of UA-18 (c′)).

In UD-295 the detector whose record stops the stamp reads a fixed arc of sites. Here it
reads the **coincidence** of two carriers: the projector that is `1` exactly where the
return carrier's site is at the clock's site or up to the angle `14/k` past it. No site of
the ring is named by the term. The detector's pointer drifts while the return carrier is
at the clock, and the stamp, which counts that clock's ticks, is stopped by the detector's
record. So the count is stopped by the arrival at the clock.

* `aheadRel`, `meetProj` — the relation "at the clock's site or up to the angle `w` past
  it" and its coincidence projector, for a clock beside the event carrier;
* `coincProj_eq_diagonal_ofReal`, ★ `arenaObs_coincProj_nonneg`,
  ★ `abs_arenaObs_coincProj_le_one` — a coincidence projector reads between `0` and `1` at
  every ray, entangled or not;
* `arenaObs_siteSel_placed`, ★★ `arenaObs_coincProj_placed` — with the clock on one site
  `s₀`, on a product ray, the coincidence projector reads the return carrier's weight on
  the sites related to `s₀`;
* `sum_aheadRel_clockSite`, ★★ `arenaObs_meetProj_run` — on a ring of `4H` sites with the
  clock on the site `H`, along the released run, that is the return carrier's occupancy of
  the arc from `π/2` of width `w`;
* `releasedObs_nonpos`, ★★ `stepShift_released_reads` — the displacement of a pointer coupled
  to any observable of the composite that reads an observable of the return carrier along
  the run is `returnDetectorShift`;
* `meetingStampReadout`;
* ★★★ `released_meeting_open_starts`, ★★★ `released_meeting_measure_pos` — **the arrival
  at the clock stops the clock's count**: the statements of UD-293 and UD-294 with the
  detector on the coincidence projector, for `k ≥ 5`, `m ≤ n` and a ring of `4H` sites with
  the clock on the site `H`;
* ★★★ `released_meeting_idle_open_starts`, ★★★ `released_meeting_idle_measure_pos` — the
  control.

## Honest scope

⚠️ **The term is admitted by a clause the author has not confirmed.** A pointer coupled to
a coincidence projector alone is UA-18 (c′), added on 2026-12-01 on a reading of the
charter: it is clause (c) with the level swap replaced by the identity, a local term. If
the author strikes the clause this module goes with it.

⚠️ **The clock does not hop.** It is the clock of UD-289, on one site. With a clock that
hops the coincidence projector reads the two carriers' joint site weights, and the
statement would need the clock's packet kept within a stated width over the run. That is
not done. UD-295 allows any hop only because its detector ignores the clock.

⚠️ **At the prepared start the coincidence reads what the fixed arc reads.** The clock is on
the site `H` of a ring of `4H` sites, at the angle `π/2`, so that the arc past it is the
arc of UD-295 and the times of UD-285 stand. The difference from UD-295 is in the energy,
which names no site, and on the open set of starts, where the clock need not be exactly on
its site. A clock prepared on another site would move the times; that instance is not
stated.

⚠️ **The gate is one-sided and narrow in angle, not in sites**: from the clock's site to the
angle `14/k` past it, in the direction the return carrier moves. It holds many sites.

⚠️ **Everything else as UD-292 to UD-295**: `m ≤ n`; a stopped count and not a copy, fixed
late (thirty-one ticks) and held on a short window; the clock's rate does not depend on
motion; the measure the symplectic volume times Haar; the open set without a size; flow
times, the speeds and `c = 1` supplied.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-5, UA-12,
UA-15, UA-17, UA-18 (c) (c′) (e), UA-20, UA-22, UO-26, UD-145, UD-289, UD-292, UD-293,
UD-294, UD-295, UD-296; §9.4, R7); `specs/unified-records-spacetime-task-plans.md` (§9,
route (γ8j)); `specs/CSD-CHARTER.md`; `RecordLayer/UnifiedCoincidence.lean` (`coincProj`,
`siteSel`, `arenaObs_coincProj_prodRay`); `RecordLayer/UnifiedReleasedPlacedClock.lean`
(`placedClockH`, `placedClockRay`, `oneSiteRay`, `arenaKick_placedClockRay`);
`RecordLayer/UnifiedReleasedNarrowGate.lean` (`aheadArc`, `clockSite_angle`,
`released_arc_shift_bounds`, `released_arc_idle_shift_le`);
`RecordLayer/UnifiedReleasedStamp.lean` (`sectorEnergy_released_run`,
`stampShift_released_sine`, `stamp_arrival_reading`); `RecordLayer/UnifiedReleasedOneRun.lean`
(`stepFlow_fst_of_lift_eq_zero`, `returnDetectorShift_kronecker_add`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### A coincidence projector at every ray -/

section Bounds

variable {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (σ : ι → S) (τ : κ → S) (r : S → S → Prop) [DecidableRel r]

omit [Fintype ι] [Fintype κ] in
/-- A coincidence projector is a real diagonal matrix with entries `0` and `1`. -/
theorem coincProj_eq_diagonal_ofReal :
    coincProj σ τ r
      = Matrix.diagonal fun x : ι × κ => (((if r (σ x.1) (τ x.2) then 1 else 0 : ℝ)) : ℂ) := by
  rw [coincProj]
  congr 1
  funext x
  split_ifs <;> simp

/-- ★ **A coincidence projector reads at least `0` at every ray.** -/
theorem arenaObs_coincProj_nonneg (p : GenArena (ι × κ)) :
    0 ≤ arenaObs (coincProj σ τ r) p := by
  rw [coincProj_eq_diagonal_ofReal, arenaObs_diagonal_ofReal]
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (by split_ifs <;> norm_num) (momentMap_nonneg p x)

/-- ★ **A coincidence projector reads at most `1` in size at every ray.** -/
theorem abs_arenaObs_coincProj_le_one [Nonempty ι] [Nonempty κ] (p : GenArena (ι × κ)) :
    |arenaObs (coincProj σ τ r) p| ≤ 1 := by
  rw [coincProj_eq_diagonal_ofReal]
  exact (abs_arenaObs_le_norm _ p).trans
    (Matrix.l2_opNorm_diagonal_le _ zero_le_one fun i => by split_ifs <;> simp)

end Bounds

/-! ### The coincidence with a clock on one site -/

section Placed

variable {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Fintype κ] [DecidableEq κ]

/-- The projector "the clock is on the site `s'`", read with the clock on the site `s₀`. -/
theorem arenaObs_siteSel_placed (pa : GenArena ι) (s₀ s' : S) (q₂ : GenArena (Fin 2)) :
    arenaObs (siteSel (fun x : ι × (S × Fin 2) => x.2.1) s')
        (prodRay pa (prodRay (oneSiteRay s₀) q₂))
      = if s₀ = s' then 1 else 0 := by
  have hD : (Matrix.diagonal fun c : S =>
      (((if c = s' then 1 else 0 : ℝ)) : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by
      funext c
      simp [Pi.star_apply])
  have e : siteSel (fun x : ι × (S × Fin 2) => x.2.1) s'
      = (1 : Matrix ι ι ℂ) ⊗ₖ
        ((Matrix.diagonal fun c : S => (((if c = s' then 1 else 0 : ℝ)) : ℂ))
          ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [siteSel, ← Matrix.diagonal_one (n := Fin 2), Matrix.diagonal_kronecker_diagonal,
      ← Matrix.diagonal_one (n := ι), Matrix.diagonal_kronecker_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  rw [e, arenaObs_one_kronecker, arenaObs_kronecker_one, arenaObs_diagonal_oneSiteRay]

/-- ★★ **The coincidence projector with the clock on the site `s₀`**, on a product ray: the
return carrier's weight on the sites related to `s₀`. -/
theorem arenaObs_coincProj_placed (β : κ → S) (rel : S → S → Prop) [DecidableRel rel]
    (pa : GenArena ι) (s₀ : S) (q₂ : GenArena (Fin 2)) (r : GenArena κ) :
    arenaObs (coincProj (fun x : ι × (S × Fin 2) => x.2.1) β rel)
        (prodRay (prodRay pa (prodRay (oneSiteRay s₀) q₂)) r)
      = ∑ s, if rel s₀ s then arenaObs (siteSel β s) r else 0 := by
  rw [arenaObs_coincProj_prodRay, Finset.sum_eq_single s₀]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [arenaObs_siteSel_placed]
    simp only [↓reduceIte, one_mul]
  · intro s _ hs
    refine Finset.sum_eq_zero fun s' _ => ?_
    rw [arenaObs_siteSel_placed]
    have : ¬ s₀ = s := fun h => hs h.symm
    simp [this]
  · simp

end Placed

/-! ### At the clock's site or a little past it -/

section Meet

variable {K : ℕ}

/-- **The relation of the meeting gate**: the site `s` is at the site `s'` or up to the
angle `w` past it. -/
def aheadRel (L : ℕ) [NeZero L] (w : ℝ) (s' s : ZMod L) : Prop :=
  s ∈ aheadArc L (2 * Real.pi * s'.val / L) w

instance aheadRel.instDecidableRel (L : ℕ) [NeZero L] (w : ℝ) : DecidableRel (aheadRel L w) :=
  fun s' s => inferInstanceAs (Decidable (s ∈ aheadArc L (2 * Real.pi * s'.val / L) w))

/-- **The meeting projector**: the coincidence projector of the clock's site and the return
carrier's site for `aheadRel`, the clock beside a carrier with the index `ι`. -/
def meetProj (ι : Type*) [DecidableEq ι] (K : ℕ) (w : ℝ) :
    Matrix ((ι × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2))
      ((ι × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) ℂ :=
  coincProj (fun x : ι × (ZMod (K + 1) × Fin 2) => x.2.1)
    (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) (aheadRel (K + 1) w)

/-- On a ring of `4H` sites, the return carrier's weight on the sites at the site `H` or up
to the angle `w` past it is its occupancy of the arc from `π/2` of width `w`. -/
theorem sum_aheadRel_clockSite {H : ℕ} (hL : K + 1 = 4 * H) (w : ℝ)
    (r : GenArena (ZMod (K + 1) × Fin 2)) :
    (∑ s : ZMod (K + 1), if aheadRel (K + 1) w ((H : ℕ) : ZMod (K + 1)) s
        then arenaObs (siteSel (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) s) r else 0)
      = arenaObs (regionProj (aheadArc (K + 1) (Real.pi / 2) w)) r := by
  have h : ∀ s : ZMod (K + 1), aheadRel (K + 1) w ((H : ℕ) : ZMod (K + 1)) s
      ↔ s ∈ aheadArc (K + 1) (Real.pi / 2) w := fun s => by
    unfold aheadRel
    rw [clockSite_angle hL]
  have h2 : arenaObs (regionProj (aheadArc (K + 1) (Real.pi / 2) w)) r
      = ∑ s : ZMod (K + 1), if s ∈ aheadArc (K + 1) (Real.pi / 2) w
        then arenaObs (siteSel (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) s) r
        else 0 := by
    rw [arenaObs_regionProj, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ => rfl
    ext k
    simp
  rw [h2]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ aheadArc (K + 1) (Real.pi / 2) w
  · have hr := (h s).2 hs
    simp only [hs, hr, ↓reduceIte]
  · have hr : ¬ aheadRel (K + 1) w ((H : ℕ) : ZMod (K + 1)) s := fun hc => hs ((h s).1 hc)
    simp only [hs, hr, ↓reduceIte]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ha P : Matrix ι ι ℂ} {f : ℝ → ℝ}

/-- ★★ **The meeting projector along the released run.** The clock is on the site `H` of the
return carrier's ring of `4H` sites, beside the event carrier, and does not hop. Along the
run from a product ray the projector reads the return carrier's occupancy of the arc from
`π/2` of width `w`, wherever the event carrier is. -/
theorem arenaObs_meetProj_run {H : ℕ} (hL : K + 1 = 4 * H) (hHa : Ha.IsHermitian)
    (hP : P.IsHermitian) (hf : Function.Periodic f 1) (R w : ℝ) (φ : AddCircle (1 : ℝ))
    (u : ℝ) (pa : GenArena ι) (r : GenArena (ZMod (K + 1) × Fin 2)) :
    arenaObs (meetProj ι K w)
      (prodRay (arenaKick (idxCarrierU
          (kronecker_add_isHermitian hHa (placedClockH_isHermitian (S := ZMod (K + 1)) R))
          (kronecker_isHermitian hP (Matrix.isHermitian_one :
            (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian)) hf φ u)
          (prodRay pa (placedClockRay ((H : ℕ) : ZMod (K + 1))))) r)
      = arenaObs (regionProj (aheadArc (K + 1) (Real.pi / 2) w)) r := by
  rw [arenaKick_idxCarrierU_kronecker_add_prodRay hHa hP
    (placedClockH_isHermitian (S := ZMod (K + 1)) R), arenaKick_placedClockRay, meetProj,
    arenaObs_coincProj_placed, sum_aheadRel_clockSite hL]

end Meet

/-! ### A pointer on any observable that reads the return carrier along the run -/

section Obs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {HR : Matrix κ κ ℂ} {f b h : ℝ → ℝ} {N : ℕ}
  (e : ι × κ ≃ Fin (N + 1))

omit [DecidableEq κ] [DecidableEq ι] in
/-- The detector's observable is nowhere positive when its matrix has nonnegative
expectations. -/
theorem releasedObs_nonpos {M : Matrix (ι × κ) (ι × κ) ℂ}
    (hM : ∀ p : GenArena (ι × κ), 0 ≤ arenaObs M p) (s : KSigma (N + 1)) :
    sectorEnergy (schrodingerHamiltonian (Matrix.reindex e e M)) s ≤ 0 := by
  obtain ⟨q, hq⟩ := (idxArenaEquiv e).surjective s.1
  show schrodingerHamiltonian (Matrix.reindex e e M) s.1 ≤ 0
  rw [← hq, schrodingerHamiltonian_reindex]
  linarith [hM q]

/-- ★★ **The displacement of a pointer coupled to any observable of the composite.** On a
fibre where the pointer's profile vanishes, from a product ray: if the observable `M_d`
reads the observable `Q` of the return carrier along the released run, the pointer's
displacement is `returnDetectorShift` for `Q`. -/
theorem stepShift_released_reads (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)
    (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b)
    (hch : ContDiff ℝ ∞ h) (c : ℝ) (Md : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix κ κ ℂ)
    (pa : GenArena ι) (r : GenArena κ) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (χ : KTorus)
    (h0 : hh.lift χ.2 = 0)
    (hMd : ∀ u, arenaObs Md (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
        (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r))
      = arenaObs Q (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r))
    (t : ℝ) :
    stepShift
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e Md))) hh hch
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) t
      = returnDetectorShift hHa hP hHR hf hh b c Q pa r a₀ φ χ.2 t := by
  rw [stepShift_released_obs e hHa hP hHR hf hb hh hc hcb hch c Md pa r a₀ φ χ h0 t,
    returnDetectorShift_eq,
    show ∀ I : ℝ, -2 * hh.deriv_periodic.lift χ.2 * I
      = hh.deriv_periodic.lift χ.2 * (-2 * I) from fun I => by ring]
  refine congrArg (fun z : ℝ => hh.deriv_periodic.lift χ.2 * z) ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show -2 * arenaObs Md _ = -2 * arenaObs Q _
  rw [hMd u]

end Obs

/-! ### The instance: the arrival at the clock stops the clock's count -/

section Instance

variable {N : ℕ}

set_option synthInstance.maxSize 1024 in
/-- **The tick readout of the arena of UD-292 with the detector on the meeting projector**:
pointer `0` is the event's, pointer `1` the detector's, coupled to the coincidence projector
"the return carrier is at the clock's site or up to the angle `14/k` past it" with the rate
`k/(13750 (m² + n²))`, pointer `2` the stamp's, coupled to the placed clock's quadrature
through the window `arcWindow (1/6) (7/30) (1/6)` of the detector's angle. -/
def meetingStampReadout {J K : ℕ} (m k : ℕ) {n : ℕ} (hn : 0 < n)
    (hK : 640000 * n ^ 3 ≤ K + 1) (P : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :=
  stampReadout
    (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ placedClockH (ZMod (K + 1)) ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
/-- ★★★ **The arrival at the clock stops the clock's count.** The arena of UD-292 with the
detector on the meeting projector, on a ring of `K + 1 = 4H` sites with the clock on the
site `H`, for `k ≥ 5`, `m ≤ n` and every start `θ` of UD-289: there is an open set of starts
of the whole arena, containing the prepared start, such that from each of its starts, on
whatever fibre, at every flow time `t` of
`[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, there is a number `c` for
which the three facts "the detector has counted `0` at `1250 (m² + n²)(π/2 − 1/k) − θ`",
"the detector has counted `1` at `1250 (m² + n²)(π/2 + 6/k) − θ`" and "the stamp has
counted `c` at `t`" are recorded facts of the one run, and
`|2π c − R (625π (m² + n²) − θ)| ≤ 62π`, `R = k/(250 (m² + n²))`. -/
theorem released_meeting_open_starts {J K H m n k : ℕ} (hQ4 : K + 1 = 4 * H)
    (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (placedOneRunStart H hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingStampReadout m k hn hK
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
  have hHc := placedClockH_isHermitian (S := ZMod (K + 1))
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
            ⊗ₖ placedClockH (ZMod (K + 1)) ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
  have E1 : ∀ t : ℝ, stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) t
      = returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) hhd
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t := fun t =>
    (stepShift_released_reads e (kronecker_add_isHermitian hH' hHc)
      (kronecker_isHermitian hPh (Matrix.isHermitian_one :
        (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
      hHR
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      hhd (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd 1
      (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ)))
      (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
      (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (placedClockRay ((H : ℕ) : ZMod (K + 1))))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
      (0 : AddCircle (1 : ℝ))
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
      (scaledTrainF_lift_zero _)
      (fun u => arenaObs_meetProj_run hQ4 hH' hPh _ _ _ _ u _ _) t).trans
    (returnDetectorShift_kronecker_add hH' hPh hHc hHR _ hhd _ 1 _ _ _ _ _ _ _ t)
  have d0 := stepShift_zero hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e)
  have E3 : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (placedOneRunStart H hm hJ θ hn hK e) t
      = gatedSineShift ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        (fun u => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
          (1 / 12 + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u)) t :=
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
        (placedClockRay ((H : ℕ) : ZMod (K + 1))))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ))
        (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _)
        (R := ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (fun u => arenaObs_placedClockY_run hH' hPh _ _ _ u _ _ _) (1 / 12) rfl t
      dsimp only at h
      rw [hρe] at h
      exact h
  have hWc : Continuous fun u : ℝ => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
      (1 / 12 + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u) :=
    continuous_const.sub (hcw.continuous.comp
      (continuous_const.add
        (continuous_stepShift_time hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e))))
  obtain ⟨b1, b2, b3⟩ := released_arc_shift_bounds hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1
  have hbc : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) :=
    sub_le_sub_right m3 θ
  have hTAC : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) := hab.trans hbc
  have hmono := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (placedClockStart H hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ)
  have dm : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) a
        ≤ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) b := fun a b h1 h2 h3 =>
    hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have dA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      0 ≤ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u ≤ 1 / 100 := by
    intro u h1 h2
    have e1 := dm 0 u le_rfl h1 (h2.trans hTAC)
    rw [d0] at e1
    exact ⟨e1, (dm u _ h1 h2 hTAC).trans ((E1 _).le.trans b1)⟩
  have dB : ∀ u, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      9 / 25 ≤ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u ≤ 17 / 20 := by
    intro u h1 h2
    have e1 : |stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u
        - stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e)
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)|
        ≤ |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
          * (2 * (u - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))) :=
      abs_stepShift_sub_le hHs hGd hhd hcd hGdb (placedClockStart H hm hJ θ hn hK e) h1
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
        (1 / 12 + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u) = 1 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dA u h1 h2
      exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_le]; constructor <;> linarith)
  have gB : ∀ u, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u) = 0 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dB u h1 h2
      have hnn : 0 ≤ 1 / 12
          + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u - 1 / 6 := by
        linarith
      exact arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_of_nonneg hnn]; linarith) (by rw [abs_of_nonneg hnn]; linarith)
  have hopen2 : ∀ t, 0 ≤ t →
      t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (placedOneRunStart H hm hJ θ hn hK e) t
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
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (placedOneRunStart H hm hJ θ hn hK e) t
        - stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (placedOneRunStart H hm hJ θ hn hK e) s|
        ≤ 0 := fun s t h1 h2 h3 => by
    rw [E3 t, E3 s]
    refine (abs_gatedSineShift_sub_le hWc hρ0.le h2 (C := 0)
      fun u hu1 hu2 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gB u (h1.trans hu1) (hu2.trans h3)]
    norm_num
  obtain ⟨τ, bd, hτ1, hbd0, hbd2, hz1⟩ := exists_mem_stampArrivalStarts hHs hGd hKc hhd hcd
    hhc hcc hw hcw (placedClockStart H hm hJ θ hn hK e)
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hta hab
    (hmono.mono (Icc_subset_Icc_right hbc))
    ((E1 _).trans_lt (lt_of_le_of_lt b1 (by norm_num)))
    (lt_of_lt_of_le (by norm_num) (b2.trans (E1 _).ge))
    (by linarith [(dB _ le_rfl hbc).2])
  have hz2 : (placedOneRunStart H hm hJ θ hn hK e)
      ∈ stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (placedOneRunStart H hm hJ θ hn hK e)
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
/-- ★★★ **The control, on an open set of starts.** With the detector on the meeting projector
and the event pointer coupled to nothing (`P = 0`): there is an open set of starts of the
whole arena, containing the prepared start, such that from each of its starts, on whatever
fibre, at every flow time `t` of `[0, 1250 (m² + n²)(π/2 + 6/k) − θ]`, there is a number `c`
for which "the detector has counted `0` at `1250 (m² + n²)(π/2 + 6/k) − θ`" and "the stamp
has counted `c` at `t`" are recorded facts of the one run, and `|2π c − R t| ≤ 2π`. -/
theorem released_meeting_idle_open_starts {J K H m n k : ℕ} (hQ4 : K + 1 = 4 * H)
    (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (placedOneRunStart H hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingStampReadout m k hn hK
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
  have hHc := placedClockH_isHermitian (S := ZMod (K + 1))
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
            ⊗ₖ placedClockH (ZMod (K + 1)) ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
  have E1 : ∀ t : ℝ, stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) t
      = returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) hhd
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t := fun t =>
    (stepShift_released_reads e (kronecker_add_isHermitian hH' hHc)
      (kronecker_isHermitian hPh (Matrix.isHermitian_one :
        (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
      hHR
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      hhd (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd 1
      (meetProj (ZMod (J + 1) × Fin 2) K (14 / (k : ℝ)))
      (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
      (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (placedClockRay ((H : ℕ) : ZMod (K + 1))))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
      (0 : AddCircle (1 : ℝ))
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
      (scaledTrainF_lift_zero _)
      (fun u => arenaObs_meetProj_run hQ4 hH' hPh _ _ _ _ u _ _) t).trans
    (returnDetectorShift_kronecker_add hH' hPh hHc hHR _ hhd _ 1 _ _ _ _ _ _ _ t)
  have d0 := stepShift_zero hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e)
  have E3 : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (placedOneRunStart H hm hJ θ hn hK e) t
      = gatedSineShift ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        (fun u => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
          (1 / 12 + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u)) t :=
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
        (placedClockRay ((H : ℕ) : ZMod (K + 1))))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ))
        (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _)
        (R := ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (fun u => arenaObs_placedClockY_run hH' hPh _ _ _ u _ _ _) (1 / 12) rfl t
      dsimp only at h
      rw [hρe] at h
      exact h
  have hWc : Continuous fun u : ℝ => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
      (1 / 12 + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u) :=
    continuous_const.sub (hcw.continuous.comp
      (continuous_const.add
        (continuous_stepShift_time hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e))))
  have d1 := released_arc_idle_shift_le hk5 hm hn hnk hJ hK hθ0 hθ1
  have hmono := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (placedClockStart H hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
  have dm : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) a
        ≤ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) b := fun a b h1 h2 h3 =>
    hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have dA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      0 ≤ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u ≤ 1 / 100 := by
    intro u h1 h2
    have e1 := dm 0 u le_rfl h1 h2
    rw [d0] at e1
    exact ⟨e1, (dm u _ h1 h2 le_rfl).trans ((E1 _).le.trans d1)⟩
  have gA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u) = 1 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dA u h1 h2
      exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_le]; constructor <;> linarith)
  have hopen2 : ∀ t, 0 ≤ t →
      t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (placedOneRunStart H hm hJ θ hn hK e) t
        - ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          / ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          * (1 - Real.cos (((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t))|
        ≤ 0 := fun t h1 h2 => by
    rw [E3 t]
    refine (abs_gatedSineShift_sub_swing_le hWc hR.ne' hρ0.le h1 (ε := 0)
      fun u hu0 hu1 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gA u hu0 (hu1.trans h2), sub_self]
    exact ⟨le_rfl, le_rfl⟩
  have hz1 : (placedOneRunStart H hm hJ θ hn hK e)
      ∈ stampZeroStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    mem_stampZeroStarts_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw
      (placedClockStart H hm hJ θ hn hK e)
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hmono
      ((E1 _).trans_lt (lt_of_le_of_lt d1 (by norm_num)))
  have hz2 : (placedOneRunStart H hm hJ θ hn hK e)
      ∈ stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (placedOneRunStart H hm hJ θ hn hK e)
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
/-- ★★★ **The arrival at the clock stops the clock's count, from a set of starts of positive
measure.** The set of starts of the whole arena from which the detector on the meeting
projector has counted `0` and then `1` at the two flow times of UD-285 and, at every flow
time of `[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, the stamp has
counted a `c` with `|2π c − R (625π (m² + n²) − θ)| ≤ 62π`, all as facts of the one run, has
positive measure for the measure of the dynamics. -/
theorem released_meeting_measure_pos {J K H m n k : ℕ} (hQ4 : K + 1 = 4 * H)
    (hk5 : 5 ≤ k) (hm : 0 < m)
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
        ∃ c : ℕ, z ∈ compatibleSet (meetingStampReadout m k hn hK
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
    released_meeting_open_starts hQ4 hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 e
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control, from a set of starts of positive measure.** With the detector on the
meeting projector and the event pointer coupled to nothing: the set of starts from which the
detector has counted `0` at `1250 (m² + n²)(π/2 + 6/k) − θ` and, at every flow time `t` up
to it, the stamp has counted a `c` with `|2π c − R t| ≤ 2π`, as facts of the one run, has
positive measure for the measure of the dynamics. -/
theorem released_meeting_idle_measure_pos {J K H m n k : ℕ} (hQ4 : K + 1 = 4 * H)
    (hk5 : 5 ≤ k) (hm : 0 < m)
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
        ∃ c : ℕ, z ∈ compatibleSet (meetingStampReadout m k hn hK
            (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_meeting_idle_open_starts hQ4 hk5 hm hn hnk hmn hJ hK hθ0 hθ1 e
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

end Instance

end CSD.RecordLayer

end
