/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TorusOneArenaOpenStarts

/-!
# A record that switches a clock's reading off, on the torus family

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447 (S5 and S8 of
`specs/operational-spacetime-architecture.md`: a record that controls a further measurement,
on the family), towards #298 and #446. Assumptions UA-18 (c′), UA-20, UA-22 (d); no new assumption.

`torus_meeting_record_stops_timer` and `torus_confined_messenger_record` have a record that
stops a timer, a pointer driven by the constant `1`. Here the third pointer is a measurement:
it reads the quadrature of a two-level clock, through a window of the detector pointer's
angle. While the detector pointer has not moved the clock is read and the third pointer
counts its ticks; once the record is made the reading is switched off and the count stays.
The count therefore reads the record's own time, by a clock that the record controls, and
distance over that reading is the rate `2J`.

* ★ `stampShift_sector_of_lift_eq_zero` — the third pointer's displacement on the fibre where
  the profiles vanish, for sector energies of matrices;
* `freeShift_famGate_prodRay'` — the detector pointer's displacement beside any second system;
* `ClkIdx`, `clkReadout`, `clkStart` — the family's messenger with a clock of rate `50/Q`, a
  detector pointer on "the messenger is within `π/(20000 k)` of the site `24576 Q k`", and a
  third pointer on the clock's quadrature through `arcWindow (1/12) (1/10) (1/24)` of the
  detector pointer's angle; one energy;
* ★★★ `torus_record_stops_clock` — **there are open sets of starts around the preparations
  with the family's messenger along the first axis and along the second such that: from
  every start of the first set, "the detector pointer counted `0` at `t₀`", "it counted `1`
  at `t₁`" and "the third pointer counted `n` at `t`" are recorded facts of the one run, for
  every `t` in `[6144 Q k + (384/2875) Q, t₁]`, and `24576 Q k` over `n` ticks is within
  `4/(235 k)` of `2 · 2`; from every start of the second set the detector pointer has
  counted `0` at `t₁` and the third pointer's count follows the flow time, within one tick,
  at every time up to `t₁`.**

## Exact scope

* **The measurement that is switched is the reading of a clock**, and the switch is off: the
  record ends it. A record that starts a measurement, or releases a carrier, is not here.
* **Open sets, not quantified.** `U` and `V` are intersections of the framework's start sets
  (`stampArrivalStarts`, `stampZeroStarts`, `stampReadingStarts`); they are open and contain
  the prepared starts, with no radius given.
* **The frozen count is stated up to `t₁`** only. After that the detector pointer's angle is
  not bounded here and the window may open again.
* **The two runs' counts are not compared at one time**: over the window's width the running
  count gains about seven ticks, less than the first bound's error of thirty-six.
* **The record's lower end is the packet's estimate**, for the family's messenger, as in
  `torus_record_and_two_groups_one_flow`; one detector, along the first axis.
* **Supplied:** the clock's rate `50/Q`, the strengths `575/(1152 Q)` and `50/(8 Q)`, the
  window, the detector's site.

References: `specs/BACKLOG.md` #447, #445, #437; `specs/operational-spacetime-architecture.md`
(N2, N3; S5, S8); `specs/unified-record-spacetime-plan.md` (UA-18, UA-20, UA-22, UD-302,
UD-380, UD-384, UD-390); `RecordLayer/UnifiedReleasedStamp.lean` (`stampReadout`,
`stampShift_of_lift_eq_zero`, `stamp_arrival_reading`, `stamp_idle_reading`,
`mem_stampReadingStarts_self`); `RecordLayer/TorusRecordControlledTimer.lean`
(`stepShift_sector_eq_freeShift`, `exists_mem_stampArrivalStarts_of_level`);
`RecordLayer/TorusOneArenaRecord.lean` (`famDet_shift_aimed`, `famDet_shift_missed`);
`RecordLayer/TorusConeRecord.lean` (`torus_confined_messenger_record`, `famConeWindow_rate`);
`RecordLayer/UnifiedReleasedReading.lean` (`arenaObs_tickClockY`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The third pointer's displacement for sector energies -/

section Bridge

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {N : ℕ} (e : ν ≃ Fin (N + 1))
  {A G M : Matrix ν ν ℂ} {h₁ h₃ w : ℝ → ℝ}

/-- ★ **The third pointer's displacement on the fibre where the profiles vanish**, for the
sector energies of three matrices: with the detector's angle at `r₀`,
`h₃'(ψ₂) ∫₀ᵗ w(r₀ + d(u)) (−2 ⟨M⟩(u)) du`, `d` the detector's displacement and `⟨M⟩` read along
the carrier's uncoupled orbit. -/
theorem stampShift_sector_of_lift_eq_zero (hA : A.IsHermitian)
    (hh₁ : Function.Periodic h₁ 1) (hch₁ : ContDiff ℝ ∞ h₁) (hh₃ : Function.Periodic h₃ 1)
    (hch₃ : ContDiff ℝ ∞ h₃) (hw : Function.Periodic w 1) (hcw : ContDiff ℝ ∞ w)
    (p : GenArena ν) (θ : KTorus) {χ ψ : KTorus} (h1 : hh₁.lift χ.2 = 0)
    (h3 : hh₃.lift ψ.2 = 0) {r₀ : ℝ} (hχ : χ.1 = (r₀ : AddCircle (1 : ℝ))) (t : ℝ) :
    stampShift
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e A)))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e G)))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e M))) hh₁ hch₁ hh₃ hch₃ hw hcw
        (((idxArenaEquiv e p, θ), χ), ψ) t
      = hh₃.deriv_periodic.lift ψ.2 * ∫ u in (0 : ℝ)..t,
          w (r₀ + stepShift
            (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
              (Matrix.reindex e e A)))
            (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
              (Matrix.reindex e e G))) hh₁ hch₁ ((idxArenaEquiv e p, θ), χ) u)
            * (-2 * arenaObs M (arenaKick (idxFreeU hA u) p)) := by
  rw [stampShift_of_lift_eq_zero _ _ _ hh₁ hch₁ hh₃ hch₃ hw hcw (idxArenaEquiv e p, θ) h1 h3 t]
  refine congrArg (fun r : ℝ => hh₃.deriv_periodic.lift ψ.2 * r)
    (intervalIntegral.integral_congr fun u _ => ?_)
  show hw.lift (χ.1 + ((stepShift _ _ hh₁ hch₁ ((idxArenaEquiv e p, θ), χ) u : ℝ)
      : AddCircle (1 : ℝ)))
    * sectorEnergy (schrodingerHamiltonian (Matrix.reindex e e M))
      ((arenaForm_isSymplectic N).hamiltonianFlow
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e A))) u (idxArenaEquiv e p, θ)) = _
  rw [hχ, ← AddCircle.coe_add, Function.Periodic.lift_coe,
    hamiltonianFlow_sectorEnergy_schrodinger (hA.reindex e), sectorEnergy_apply]
  show _ * schrodingerHamiltonian (Matrix.reindex e e M)
    (Matrix.schrodingerUnitary (hA.reindex e) u • (idxArenaEquiv e p : CPN (N + 1))) = _
  rw [← idxArenaEquiv_kick_free e hA, schrodingerHamiltonian_reindex]

end Bridge

/-! ### The arena: the messenger, a clock, a detector pointer and a reading pointer -/

section Arena

variable {L : ℕ} [NeZero L]

/-- The messenger with a two-level clock. -/
abbrev ClkIdx (L : ℕ) : Type := MsgIdx L × Fin 2

/-- **The detector pointer's displacement beside any second system** is its displacement for
the messenger alone. -/
theorem freeShift_famGate_prodRay' {κ : Type*} [Fintype κ] [DecidableEq κ] {C₀ : Matrix κ κ ℂ}
    (hC : C₀.IsHermitian) (Q k : ℕ) (z : ℝ) (p : GenArena (MsgIdx L)) (q : GenArena κ)
    (u : ℝ) :
    freeShift (compositeH_isHermitian (famMsgH_isHermitian L k) hC)
        (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
          (fun _ : κ => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
          (torusNear L (fun _ => Real.pi / (20000 * k)))) z (prodRay p q) u
      = freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) z p u := by
  rw [freeShift_prodRay (famMsgH_isHermitian L k) hC, coincShift, freeShift]
  simp only [arenaObs_famGate_prodRay]

set_option synthInstance.maxSize 4096 in
/-- **The tick readout of the messenger and a clock, with a detector pointer and a reading
pointer.** Pointer `0` is the arena's own and is coupled to nothing; pointer `1` is the
detector's, on "the messenger is within `π/(20000 k)` of the site `24576 Q k`" with the
strength `575/(1152 Q)`; pointer `2` reads the clock's quadrature, with the strength
`50/(8 Q)`, through the window `arcWindow (1/12) (1/10) (1/24)` of the detector pointer's
angle. -/
def clkReadout (L : ℕ) (Q k : ℕ) {N : ℕ} (e : ClkIdx L ≃ Fin (N + 1)) :=
  stampReadout
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (compositeH (famMsgH L k) (tickClockH (50 / (Q : ℝ)))))))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e
        (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
          (fun _ : Fin 2 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
          (torusNear L (fun _ => Real.pi / (20000 * k)))))))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e ((1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ tickClockY))))
    (scaledTrainF_periodic (575 / (1152 * (Q : ℝ))))
    (contDiff_scaledTrainF (575 / (1152 * (Q : ℝ))))
    (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) (contDiff_scaledTrainF (50 / (8 * (Q : ℝ))))
    (arcWindow_periodic (1 / 12) (1 / 10) (1 / 24)) (contDiff_arcWindow (1 / 12) (1 / 10) (1 / 24))

/-- **A prepared start**: the ray `P` of the messenger and the clock, the three pointers at
`1/12` on the fibre `0`. -/
def clkStart {N : ℕ} (e : ClkIdx L ≃ Fin (N + 1)) (P : GenArena (ClkIdx L)) : TriSigma N :=
  (((idxArenaEquiv e P, ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

end Arena

/-! ### The record switches the clock's reading off -/

section Main

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **A record that switches a clock's reading off, on the torus family.** The family's
messenger with a two-level clock of rate `50/Q`, a detector pointer at `24576 Q k` on the
first axis and a third pointer that reads the clock's quadrature through a window of the
detector pointer's angle; one energy. Write `t₀ = (6144 Q k − Q)(1 − 1/(1000 k))` and
`t₁ = 6144 Q k + (384/2875) Q + (192/14375) Q`. There are open sets `U`, `V` of starts around
the preparations with the family's messenger along the first axis and along the second such
that:

* for every `z ∈ U` and every `t` in `[6144 Q k + (384/2875) Q, t₁]` there is `n` with "the
  detector pointer counted `0` at `t₀`", "it counted `1` at `t₁`" and "the third pointer
  counted `n` at `t`" recorded facts of the one run from `z`, and `24576 Q k` over `n` ticks
  of the clock within `4/(235 k)` of `2 · 2`;
* for every `z' ∈ V` and every `t` in `[0, t₁]` there is `n` with "the detector pointer
  counted `0` at `t₁`" and "the third pointer counted `n` at `t`" recorded facts of the one
  run from `z'`, and `|2π n − (50/Q) t| ≤ 2π`: the clock is read throughout. -/
theorem torus_record_stops_clock {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : ClkIdx L ≃ Fin (N + 1)) :
    ∃ U V : Set (TriSigma N), IsOpen U ∧ IsOpen V
      ∧ clkStart e (prodRay (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
          tickRay) ∈ U
      ∧ clkStart e (prodRay (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))
          tickRay) ∈ V
      ∧ (∀ z ∈ U, ∀ t, 6144 * (Q : ℝ) * k + 384 / 2875 * Q ≤ t →
          t ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q → ∃ n : ℕ,
          z ∈ compatibleSet (clkReadout L Q k e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) 0,
                TickReadout.startFact (1 : Fin 3)
                  (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) 1,
                TickReadout.startFact (2 : Fin 3) t n]
            ∧ |24576 * (Q : ℝ) * k / ((n : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
                ≤ 4 / (235 * (k : ℝ)))
      ∧ ∀ z' ∈ V, ∀ t, 0 ≤ t →
          t ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q → ∃ n : ℕ,
          z' ∈ compatibleSet (clkReadout L Q k e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) 0,
                TickReadout.startFact (2 : Fin 3) t n]
            ∧ |(n : ℝ) * (2 * Real.pi) - 50 / (Q : ℝ) * t| ≤ 2 * Real.pi := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQ0 := one_Q_pos hk hQ
  have hQle : (Q : ℝ) ≤ Q * k := by nlinarith
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have he : (0 : ℝ) ≤ 52 * Q := by positivity
  have hR : (0 : ℝ) < 50 / (Q : ℝ) := by positivity
  have hl0 : (0 : ℝ) < 1 / (1000 * (k : ℝ)) := by positivity
  have hTA0 : 0 ≤ ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) := by
    have hl1 : 1 / (1000 * (k : ℝ)) ≤ 1 / 1000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    exact mul_nonneg (by nlinarith) (by linarith)
  have hTAle : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) ≤ 6144 * (Q : ℝ) * k - Q := by
    have h6 : (0 : ℝ) ≤ 6144 * (Q : ℝ) * k - Q := by nlinarith
    nlinarith [mul_nonneg h6 hl0.le]
  have hTAP : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
      ≤ 6144 * (Q : ℝ) * k - 1536 / 2225 * Q := by linarith
  have hta0 : (0 : ℝ) ≤ 6144 * (Q : ℝ) * k - 1536 / 2225 * Q := hTA0.trans hTAP
  have hab : 6144 * (Q : ℝ) * k - 1536 / 2225 * Q ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q := by
    nlinarith
  have hbc : 6144 * (Q : ℝ) * k + 384 / 2875 * Q
      ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q := by nlinarith
  have hTD7 : 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q ≤ 7000 * (Q : ℝ) * k := by
    nlinarith
  have hTD0 : 0 ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q := by nlinarith
  have hTAD : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
      ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q := by linarith
  have hM := famMsgH_isHermitian L k
  have hT := tickClockH_isHermitian (50 / (Q : ℝ))
  have hHc := compositeH_isHermitian hM hT
  have hg0 : (0 : ℝ) ≤ 575 / (1152 * (Q : ℝ)) := by positivity
  have hc3 : (0 : ℝ) < 50 / (8 * (Q : ℝ)) := by positivity
  obtain ⟨hsmall, hbig, hcap⟩ := famDet_shift_aimed (L := L) hk hQ hL
  have F0 : ∀ x : GenArena (MsgIdx L), 0 ≤ arenaObs (famDetProj L Q k) x := fun x =>
    arenaObs_proj_nonneg (famDetProj_isHermitian Q k) (famDetProj_mul_self Q k) x
  have dmono : ∀ (m : GenArena (MsgIdx L)) {a b : ℝ}, a ≤ b →
      freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m a
        ≤ freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m b := fun m _ _ hab' =>
    freeShift_mono_of_nonneg hM _ F0 (by linarith) m hab'
  have dnn : ∀ (m : GenArena (MsgIdx L)) {u : ℝ}, 0 ≤ u →
      0 ≤ freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m u := fun m u hu => by
    have h := dmono m hu
    rwa [freeShift_zero] at h
  -- the arena
  have hHs := (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
    (Matrix.reindex e e (compositeH (famMsgH L k) (tickClockH (50 / (Q : ℝ)))))))
  have hGd := (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
    (Matrix.reindex e e
      (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : Fin 2 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k)))))))
  have hKc := (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
    (Matrix.reindex e e ((1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ tickClockY))))
  have hhd := scaledTrainF_periodic (575 / (1152 * (Q : ℝ)))
  have hcd := contDiff_scaledTrainF (575 / (1152 * (Q : ℝ)))
  have hh3 := scaledTrainF_periodic (50 / (8 * (Q : ℝ)))
  have hch3 := contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))
  have hw := arcWindow_periodic (1 / 12) (1 / 10) (1 / 24)
  have hcw := contDiff_arcWindow (1 / 12) (1 / 10) (1 / 24)
  have hY1 : ∀ p : GenArena (ClkIdx L),
      |arenaObs ((1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ tickClockY) p| ≤ 1 := fun p =>
    (abs_arenaObs_le_norm _ p).trans (norm_le_one_of_isHermitian_invol
      (kronecker_isHermitian Matrix.isHermitian_one tickClockY_isHermitian)
      (by rw [← Matrix.mul_kronecker_mul, one_mul, tickClockY_mul_self',
        Matrix.one_kronecker_one]))
  have hKb := abs_releasedObs_le_two e
    (M := (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ tickClockY) hY1
  have hWb := abs_windowObs_le_two hw
    (fun x => by
      rw [abs_of_nonneg (arcWindow_nonneg _ _ _ _)]
      exact arcWindow_le_one _ _ _ _) hKb
  -- the detector pointer's displacement
  have E : ∀ (m : GenArena (MsgIdx L)) (u : ℝ), stepShift hHs hGd hhd hcd
        ((idxArenaEquiv e (prodRay m tickRay),
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u
      = freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m u := fun m u => by
    rw [stepShift_sector_eq_freeShift e hHc hhd hcd _ _ (scaledTrainF_lift_zero _) u,
      scaledTrainF_deriv_lift_zero]
    exact freeShift_famGate_prodRay' hT Q k _ m tickRay u
  -- the third pointer's displacement
  have S : ∀ (m : GenArena (MsgIdx L)) (t : ℝ),
      stampShift hHs hGd hKc hhd hcd hh3 hch3 hw hcw (clkStart e (prodRay m tickRay)) t
        = -(50 / (8 * (Q : ℝ))) * ∫ u in (0 : ℝ)..t,
            arcWindow (1 / 12) (1 / 10) (1 / 24)
                (1 / 12 + freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m u)
              * (-2 * Real.sin (50 / (Q : ℝ) * u)) := fun m t => by
    have h := stampShift_sector_of_lift_eq_zero e
      (G := coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : Fin 2 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k))))
      (M := (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ tickClockY) hHc hhd hcd hh3 hch3 hw hcw
      (prodRay m tickRay)
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
      (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _) (r₀ := 1 / 12) rfl t
    simp only [E, arenaKick_idxFreeU_composite hM hT, arenaObs_one_kronecker,
      arenaObs_tickClockY, scaledTrainF_deriv_lift_zero] at h
    exact h
  have cI : ∀ m : GenArena (MsgIdx L), Continuous fun u : ℝ =>
      arcWindow (1 / 12) (1 / 10) (1 / 24)
          (1 / 12 + freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m u)
        * (-2 * Real.sin (50 / (Q : ℝ) * u)) := fun m =>
    (hcw.continuous.comp (continuous_const.add (continuous_freeShift hM _ _ m))).mul
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  -- while the detector pointer has moved by at most 1/24 the clock is read
  have Sopen : ∀ (m : GenArena (MsgIdx L)) {T : ℝ},
      (∀ u, 0 ≤ u → u ≤ T →
        freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m u ≤ 1 / 24) →
      ∀ t, 0 ≤ t → t ≤ T →
        stampShift hHs hGd hKc hhd hcd hh3 hch3 hw hcw (clkStart e (prodRay m tickRay)) t
          = 1 / 4 * (1 - Real.cos (50 / (Q : ℝ) * t)) := fun m T hd t ht0 htT => by
    rw [S]
    have hcongr : (∫ u in (0 : ℝ)..t, arcWindow (1 / 12) (1 / 10) (1 / 24)
          (1 / 12 + freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m u)
          * (-2 * Real.sin (50 / (Q : ℝ) * u)))
        = ∫ u in (0 : ℝ)..t, -2 * Real.sin (50 / (Q : ℝ) * u) :=
      intervalIntegral.integral_congr fun u hu => by
        rw [Set.uIcc_of_le ht0] at hu
        show arcWindow (1 / 12) (1 / 10) (1 / 24)
            (1 / 12 + freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m u)
          * (-2 * Real.sin (50 / (Q : ℝ) * u)) = _
        rw [arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
          (by rw [add_sub_cancel_left, abs_of_nonneg (dnn m hu.1)]
              exact hd u hu.1 (hu.2.trans htT)), one_mul]
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hR.ne', integral_sin,
      mul_zero, Real.cos_zero, smul_eq_mul]
    field_simp
    ring
  -- once it has moved beyond 1/10 the reading is off
  have Sclosed : ∀ (m : GenArena (MsgIdx L)) {a b : ℝ},
      (∀ u, a ≤ u → u ≤ b →
        1 / 10 ≤ freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m u
          ∧ freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m u ≤ 9 / 10) →
      ∀ s t, a ≤ s → s ≤ t → t ≤ b →
        stampShift hHs hGd hKc hhd hcd hh3 hch3 hw hcw (clkStart e (prodRay m tickRay)) t
          = stampShift hHs hGd hKc hhd hcd hh3 hch3 hw hcw (clkStart e (prodRay m tickRay)) s :=
      fun m a b hd s t has hst htb => by
    rw [S, S]
    have hsub := intervalIntegral.integral_interval_sub_left (μ := volume)
      ((cI m).intervalIntegrable 0 t) ((cI m).intervalIntegrable 0 s)
    have hz : (∫ u in s..t, arcWindow (1 / 12) (1 / 10) (1 / 24)
          (1 / 12 + freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m u)
          * (-2 * Real.sin (50 / (Q : ℝ) * u))) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => by
        rw [Set.uIcc_of_le hst] at hu
        obtain ⟨h1, h2⟩ := hd u (has.trans hu.1) (hu.2.trans htb)
        show arcWindow (1 / 12) (1 / 10) (1 / 24)
            (1 / 12 + freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m u)
          * (-2 * Real.sin (50 / (Q : ℝ) * u)) = 0
        rw [arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
          (by rw [add_sub_cancel_left, abs_of_nonneg (by linarith)]; exact h1)
          (by rw [add_sub_cancel_left, abs_of_nonneg (by linarith)]; linarith), zero_mul]]
      exact intervalIntegral.integral_zero
    rw [hz] at hsub
    have : (∫ u in (0 : ℝ)..t, arcWindow (1 / 12) (1 / 10) (1 / 24)
          (1 / 12 + freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m u)
          * (-2 * Real.sin (50 / (Q : ℝ) * u)))
        = ∫ u in (0 : ℝ)..s, arcWindow (1 / 12) (1 / 10) (1 / 24)
          (1 / 12 + freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m u)
          * (-2 * Real.sin (50 / (Q : ℝ) * u)) := by linarith
    rw [this]
  -- the two prepared starts
  obtain ⟨mA, hmA⟩ : ∃ mA : GenArena (MsgIdx L),
      mA = Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0) := ⟨_, rfl⟩
  obtain ⟨mB, hmB⟩ : ∃ mB : GenArena (MsgIdx L),
      mB = Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1) := ⟨_, rfl⟩
  rw [← hmA, ← hmB]
  rw [← hmA] at hsmall hbig hcap
  have hmiss : ∀ u, 0 ≤ u → u ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q →
      freeShift hM (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) mB u ≤ 1 / 100 :=
    fun u h0 h1 => by
      rw [hmB]
      exact famDet_shift_missed (L := L) hk hQ hL h0 (h1.trans hTD7)
  have hopenA : ∀ t, 0 ≤ t → t ≤ 6144 * (Q : ℝ) * k - 1536 / 2225 * Q →
      |stampShift hHs hGd hKc hhd hcd hh3 hch3 hw hcw (clkStart e (prodRay mA tickRay)) t
        - 1 / 4 * (1 - Real.cos (50 / (Q : ℝ) * t))| ≤ 0 := fun t h0 h1 => by
    rw [Sopen mA (fun u hu0 hu1 => by linarith [hsmall u hu0 hu1]) t h0 h1, sub_self, abs_zero]
  have hclosedA : ∀ s t, 6144 * (Q : ℝ) * k + 384 / 2875 * Q ≤ s → s ≤ t →
      t ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q →
      |stampShift hHs hGd hKc hhd hcd hh3 hch3 hw hcw (clkStart e (prodRay mA tickRay)) t
        - stampShift hHs hGd hKc hhd hcd hh3 hch3 hw hcw (clkStart e (prodRay mA tickRay)) s|
        ≤ 0 := fun s t h0 h1 h2 => by
    rw [Sclosed mA (fun u hu0 hu1 => ⟨by linarith [hbig u hu0],
      hcap u (by linarith) hu1⟩) s t h0 h1 h2, sub_self, abs_zero]
  have hopenB : ∀ t, 0 ≤ t → t ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q →
      |stampShift hHs hGd hKc hhd hcd hh3 hch3 hw hcw (clkStart e (prodRay mB tickRay)) t
        - 1 / 4 * (1 - Real.cos (50 / (Q : ℝ) * t))| ≤ 0 := fun t h0 h1 => by
    rw [Sopen mB (fun u hu0 hu1 => by linarith [hmiss u hu0 hu1]) t h0 h1, sub_self, abs_zero]
  -- the start sets
  have hmonoA : MonotoneOn (fun u : ℝ => stepShift hHs hGd hhd hcd
      ((idxArenaEquiv e (prodRay mA tickRay),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u)
      (Icc 0 (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q)) := fun a _ b _ hab' => by
    show stepShift hHs hGd hhd hcd _ a ≤ stepShift hHs hGd hhd hcd _ b
    rw [E, E]
    exact dmono mA hab'
  have hmonoB : MonotoneOn (fun u : ℝ => stepShift hHs hGd hhd hcd
      ((idxArenaEquiv e (prodRay mB tickRay),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u)
      (Icc 0 (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q)) := fun a _ b _ hab' => by
    show stepShift hHs hGd hhd hcd _ a ≤ stepShift hHs hGd hhd hcd _ b
    rw [E, E]
    exact dmono mB hab'
  obtain ⟨τ, bd, hτ1, hbd0, hbd2, hz1⟩ := exists_mem_stampArrivalStarts_of_level
    hHs hGd hKc hhd hcd hh3 hch3 hw hcw
    ((idxArenaEquiv e (prodRay mA tickRay),
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (r₀ := 1 / 12) (sb := 13 / 50) ⟨by norm_num, by norm_num⟩ rfl
    hTA0 hTAD hmonoA
    (by rw [E]; linarith [hsmall _ hTA0 hTAP]) (by norm_num) (by norm_num)
    (by rw [E]; exact hbig _ hbc)
    (by rw [E]; linarith [hcap _ (hab.trans hbc) le_rfl])
  have hz1B : clkStart e (prodRay mB tickRay) ∈ stampZeroStarts hHs hGd hKc hhd hcd hh3 hch3
      hw hcw (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) :=
    mem_stampZeroStarts_of_lift_eq_zero hHs hGd hKc hhd hcd hh3 hch3 hw hcw
      ((idxArenaEquiv e (prodRay mB tickRay),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hmonoB
      (by rw [E]; linarith [hmiss _ hTD0 le_rfl])
  have hv3 : ∀ P : GenArena (ClkIdx L),
      2 * |hh3.deriv_periodic.lift (clkStart e P).2.2| < 13 / (Q : ℝ) := fun P => by
    show 2 * |hh3.deriv_periodic.lift (0 : AddCircle (1 : ℝ))| < 13 / (Q : ℝ)
    rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hc3]
    have e1 : 2 * (50 / (8 * (Q : ℝ))) = 25 / 2 / Q := by
      field_simp
      ring
    rw [e1]
    exact div_lt_div_of_pos_right (by norm_num) hQ0
  have ha3 : ∀ P : GenArena (ClkIdx L), (clkStart e P).2.1
      ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (1 / 12 - 1 / 1000 : ℝ) (1 / 12 + 1 / 1000) :=
    fun P => ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨_, _,
    (isOpen_stampArrivalStarts hHs hGd hKc hhd hcd hh3 hch3 hw hcw τ bd _).inter
      (isOpen_stampReadingStarts hHs hGd hKc hhd hcd hh3 hch3 hw hcw
        (clkStart e (prodRay mA tickRay))
        (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) (1 / 1000) (13 / (Q : ℝ))
        (1 / 12) (1 / 1000)),
    (isOpen_stampZeroStarts hHs hGd hKc hhd hcd hh3 hch3 hw hcw _).inter
      (isOpen_stampReadingStarts hHs hGd hKc hhd hcd hh3 hch3 hw hcw
        (clkStart e (prodRay mB tickRay))
        (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) (1 / 1000) (13 / (Q : ℝ))
        (1 / 12) (1 / 1000)),
    ⟨hz1, mem_stampReadingStarts_self hHs hGd hKc hhd hcd hh3 hch3 hw hcw _ _ (by norm_num)
      (hv3 _) (ha3 _)⟩,
    ⟨hz1B, mem_stampReadingStarts_self hHs hGd hKc hhd hcd hh3 hch3 hw hcw _ _ (by norm_num)
      (hv3 _) (ha3 _)⟩,
    fun z hz t ht1 ht2 => ?_, fun z' hz' t ht0 ht2 => ?_⟩
  · obtain ⟨n, hmem, hb⟩ := stamp_arrival_reading hHs hGd hKc hhd hcd hh3 hch3 hw hcw hWb
      (z₀ := clkStart e (prodRay mA tickRay)) (z := z) (R := 50 / (Q : ℝ)) (A := 1 / 4)
      (δ := 0) (η := 1 / 1000) (cl := 0) (v := 13 / (Q : ℝ)) (a := 1 / 12) (ζ := 1 / 1000)
      (t₁ := (6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
      (t₂ := 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) (τ := τ) (b := bd)
      (ta := 6144 * (Q : ℝ) * k - 1536 / 2225 * Q) (tb := 6144 * (Q : ℝ) * k + 384 / 2875 * Q)
      (tc := 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q)
      hR (by norm_num) le_rfl (by norm_num) hτ1 hbd0 hbd2 hta0 hab hbc hopenA hclosedA hz.1
      hz.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) t ht1 ht2
    refine ⟨n, hmem, ?_⟩
    have e3 : 3 * (13 / (Q : ℝ)) * (6144 * (Q : ℝ) * k + 384 / 2875 * Q
        - (6144 * (Q : ℝ) * k - 1536 / 2225 * Q)) = 3 * 13 * (384 / 2875 + 1536 / 2225) := by
      field_simp
      ring
    rw [e3] at hb
    have hB : 2 * Real.pi * (3 * 13 * (384 / 2875 + 1536 / 2225) + 7 / 2)
        ≤ 2 * 3.15 * (3565 / 100) := by
      have h1 : (3 * 13 * (384 / 2875 + 1536 / 2225) + 7 / 2 : ℝ) ≤ 3565 / 100 := by norm_num
      have h0 : (0 : ℝ) ≤ 3 * 13 * (384 / 2875 + 1536 / 2225) + 7 / 2 := by norm_num
      nlinarith
    have hb2 := hb.trans hB
    have eX : (n : ℝ) * (2 * Real.pi) - 50 / (Q : ℝ) * (6144 * (Q : ℝ) * k - 1536 / 2225 * Q)
        = 50 / (Q : ℝ) * ((n : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
          - (6144 * (Q : ℝ) * k - 1536 / 2225 * Q)) := by
      field_simp
    rw [eX, abs_mul, abs_of_pos hR] at hb2
    have hb3 : |(n : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
        - (6144 * (Q : ℝ) * k - 1536 / 2225 * Q)| ≤ Q * (4492 / 1000) := by
      have h1 : 50 / (Q : ℝ) * |(n : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
          - (6144 * (Q : ℝ) * k - 1536 / 2225 * Q)| ≤ 50 / (Q : ℝ) * (Q * (4492 / 1000)) := by
        have e : 50 / (Q : ℝ) * (Q * (4492 / 1000)) = 50 * (4492 / 1000) := by field_simp
        rw [e]
        refine hb2.trans ?_
        norm_num
      exact le_of_mul_le_mul_left h1 hR
    have a := abs_le.1 hb3
    have h1 : |restReading Q n - 24576 * (Q : ℝ) * k| ≤ 2 * (52 * Q) := by
      unfold restReading
      rw [abs_le]
      constructor <;> linarith [a.1, a.2]
    have hlt : 2 * (52 * (Q : ℝ)) < 24576 * (Q : ℝ) * k := by nlinarith
    have h2 := (abs_div_sub_one_le h1 he hlt).trans
      (speed_error_le hQ0 hk1 (by norm_num : (0 : ℝ) < 235) (by norm_num))
    have e4 : restReading Q n = 4 * ((n : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) := by
      unfold restReading
      ring
    rw [e4] at h2
    exact (abs_div_sub_rate_le h2).trans (le_of_eq (by ring))
  · exact stamp_idle_reading hHs hGd hKc hhd hcd hh3 hch3 hw hcw
      (z₀ := clkStart e (prodRay mB tickRay)) (z := z') (R := 50 / (Q : ℝ)) (A := 1 / 4)
      (δ := 0) (η := 1 / 1000) (v := 13 / (Q : ℝ)) (a := 1 / 12) (ζ := 1 / 1000)
      (t₂ := 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q)
      (T := 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q)
      hR (by norm_num) le_rfl (by norm_num) hopenB hz'.1 hz'.2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t ht0 ht2

end Main

end CSD.RecordLayer

end
