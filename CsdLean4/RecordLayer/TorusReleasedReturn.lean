/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TorusRecordControlledTimer
public import CsdLean4.RecordLayer.UnifiedReleasedReturn
public import CsdLean4.RecordLayer.UnifiedReleasedClock

/-!
# On the torus family: the record of a meeting releases a carrier

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, owed item (b) of block (27);
nodes N2 and N3 of `specs/operational-spacetime-architecture.md` on the common family.
Assumptions UA-18 (c′) and UA-22; no new assumption.

`torus_meeting_record_stops_timer` (S5) has a record on the torus family that stops a timer.
The released carrier of UA-22 (`hamiltonianFlow_released_return`, UD-272) was on the rings
only. Here it is on the torus family: the out clock and the returning clock, a meeting
pointer coupled to "the two clocks' sites are near" with the strength `61/(96 Q)`, and a
further carrier, with any Hermitian matrix `H_R` and any start `r`, on which the only term is
`c b(θ₁) (−2⟨H_R − ⟨H_R⟩_r⟩)`: a window `b` of the meeting pointer's angle. One energy.

* `torusReleaseRun` — the run;
* ★★★ `torus_meeting_record_releases_return` — **for a window `b` with values in `[0, 1]`,
  shut on `[1/12, 1/12 + 1/100]` and open on `[1/12 + 13/50, 1/12 + 9/10]`, and `c ≥ 0`:**
  **(i)** from the preparation in which the clocks pass three units aside, the further
  carrier is at its start `r` at every flow time up to `t_d`; **(ii)** from the preparation
  in which they meet at `2560 Q k`, it is at `r` at every flow time up to `t_a`;
  **(iii)** and at every flow time `t` of `[t_c, t_d]` it is at `exp(−i κ H_R) r` with
  `c (t − t_c) ≤ κ ≤ c (t − t_a)`. In all three the clocks move by their uncoupled
  propagator and the meeting pointer by its displacement. Here
  `t_a = 2560 Q k − (32/55) Q`, `t_c = 2560 Q k + (32/305) Q`, `t_d = t_c + (16/1525) Q`.

## Exact scope

* **The carrier moves if and only if the record has formed, in these two preparations.** It
  runs free, with its whole weight, for a clock time between `c (t − t_c)` and
  `c (t − t_a)`: with `c = 1` it lags the flow time by at most `t − t_a`'s excess over
  `t − t_c`, about `0.69 Q`.
* **The released carrier is not read.** With `H_R` the lattice's matrix and `r` a packet of
  reversed momentum it is a return messenger whose weight is in the box about its group
  velocity times `κ` (`one_sub_sum_arenaObs_torusArcBox_flatPacket_le`); a radar clock that
  meets it and counts is not in this arena, so **the radar return released by a record is
  released here and not yet read on the torus**. On the rings it is read (UD-415).
* **One fibre, product rays**: the fibre where the meeting pointer's profile vanishes, the
  pointer started at `1/12`. A null set; open sets of starts are not given here (they are in
  S5 for the timer, by continuity).
* **After `t_d`** nothing is said: the window may shut again as the pointer goes on turning.
* Supplied: the clocks' places in the two starts, the flow times, the window's two arcs.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #437;
`specs/operational-spacetime-architecture.md` (N2, N3, S5);
`specs/unified-record-spacetime-plan.md` (UA-18, UA-20, UA-22, UD-271, UD-272, UD-369,
UD-380, UD-415, UD-470); `RecordLayer/TorusRecordControlledTimer.lean`
(`torus_meeting_record_stops_timer`, `integral_le_of_small_then_one`,
`le_integral_of_large`); `RecordLayer/UnifiedReleasedReturn.lean`
(`hamiltonianFlow_released_return`); `RecordLayer/MeetingOperationalEvent.lean`
(`clocksMeetGate`, `outBackRay`, `continuous_freeShift`);
`RecordLayer/TorusFamilyMeetingRecord.lean` (`torus_family_meeting_obs`,
`torus_family_no_meeting_obs`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

section Release

variable {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℕ}

/-- **The run**: the out clock and the returning clock of the family, the meeting pointer
with the strength `61/(96 Q)` started at `1/12` on the fibre where its profile vanishes, and
a further carrier released through the window `b` of the pointer's angle. -/
def torusReleaseRun (L : ℕ) [NeZero L] (Q k : ℕ) (e : MeetIdx L × κ ≃ Fin (N + 1))
    (HR : Matrix κ κ ℂ) (r : GenArena κ) {b : ℝ → ℝ} (hb : Function.Periodic b 1)
    (hcb : ContDiff ℝ ∞ b) (c : ℝ) (pa : GenArena (MeetIdx L)) (t : ℝ) : KSigma (N + 1) :=
  (arenaForm_isSymplectic N).hamiltonianFlow
    (contMDiff_add_const_smul
      (contMDiff_coupledEnergy
        (Matrix.reindex e e (compositeH (famClockH L Q k) (famClockH L Q k)
          ⊗ₖ (1 : Matrix κ κ ℂ)))
        (Matrix.reindex e e (clocksMeetGate L k ⊗ₖ (1 : Matrix κ κ ℂ)))
        (scaledTrainF_periodic (61 / (96 * (Q : ℝ)))) (contDiff_scaledTrainF (61 / (96 * (Q : ℝ)))))
      (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix (MeetIdx L) (MeetIdx L) ℂ)
        ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c) t
    (idxArenaEquiv e (prodRay pa r),
      (((1 / 12 : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **On the torus family the record of a meeting releases a carrier.** The out clock and
the returning clock of the family, a meeting pointer, and a further carrier released through
a window `b` of the pointer's angle that is shut on `[1/12, 1/12 + 1/100]` and open on
`[1/12 + 13/50, 1/12 + 9/10]`. From the preparation in which the clocks pass aside the
further carrier stays at its start up to `t_d`; from the preparation in which they meet it
stays at its start up to `t_a` and at every `t` of `[t_c, t_d]` it has run free for a clock
time between `c (t − t_c)` and `c (t − t_a)`. -/
theorem torus_meeting_record_releases_return {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e : MeetIdx L × κ ≃ Fin (N + 1)) {HR : Matrix κ κ ℂ}
    (hHR : HR.IsHermitian) (r : GenArena κ) {b : ℝ → ℝ} (hb : Function.Periodic b 1)
    (hcb : ContDiff ℝ ∞ b) (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1)
    (hshut : ∀ x, 1 / 12 ≤ x → x ≤ 1 / 12 + 1 / 100 → b x = 0)
    (hopen : ∀ x, 1 / 12 + 13 / 50 ≤ x → x ≤ 1 / 12 + 9 / 10 → b x = 1) {c : ℝ}
    (hc : 0 ≤ c) :
    (∀ t, 0 ≤ t → t ≤ (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) →
      torusReleaseRun L Q k e HR r hb hcb c (outBackRay hk hQ hL ![12288, 3, 0]) t
        = (idxArenaEquiv e (prodRay (arenaKick (idxFreeU (compositeH_isHermitian
            (famClockH_isHermitian L Q k) (famClockH_isHermitian L Q k)) t) (outBackRay hk hQ hL
                ![12288, 3, 0]))
            r),
        (((1 / 12 + freeShift (compositeH_isHermitian (famClockH_isHermitian L Q k)
            (famClockH_isHermitian L Q k))
          (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ hL ![12288, 3, 0]) t :
              ℝ) :
          AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))))
    ∧ (∀ t, 0 ≤ t → t ≤ (2560 * (Q : ℝ) * k - 32 / 55 * Q) →
      torusReleaseRun L Q k e HR r hb hcb c (outBackRay hk hQ hL ![12288, 0, 0]) t
        = (idxArenaEquiv e (prodRay (arenaKick (idxFreeU (compositeH_isHermitian
            (famClockH_isHermitian L Q k) (famClockH_isHermitian L Q k)) t) (outBackRay hk hQ hL
                ![12288, 0, 0]))
            r),
        (((1 / 12 + freeShift (compositeH_isHermitian (famClockH_isHermitian L Q k)
            (famClockH_isHermitian L Q k))
          (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ hL ![12288, 0, 0]) t :
              ℝ) :
          AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))))
    ∧ ∀ t, (2560 * (Q : ℝ) * k + 32 / 305 * Q) ≤ t → t ≤ (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16
        / 1525 * Q) →
      ∃ κt : ℝ, c * (t - (2560 * (Q : ℝ) * k + 32 / 305 * Q)) ≤ κt ∧ κt ≤ c * (t - (2560 * (Q :
          ℝ) * k - 32 / 55 * Q))
        ∧ torusReleaseRun L Q k e HR r hb hcb c (outBackRay hk hQ hL ![12288, 0, 0]) t
          = (idxArenaEquiv e (prodRay (arenaKick (idxFreeU (compositeH_isHermitian
              (famClockH_isHermitian L Q k) (famClockH_isHermitian L Q k)) t) (outBackRay hk hQ
                  hL ![12288, 0, 0]))
            (arenaKick (idxFreeU hHR κt) r)),
        (((1 / 12 + freeShift (compositeH_isHermitian (famClockH_isHermitian L Q k)
            (famClockH_isHermitian L Q k))
          (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ hL ![12288, 0, 0]) t :
              ℝ) :
          AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  have hQle : (Q : ℝ) ≤ Q * k := by nlinarith
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hQ0' := hQ0.ne'
  have hk0' := hk0.ne'
  have hHc := compositeH_isHermitian (famClockH_isHermitian L Q k) (famClockH_isHermitian L Q k)
  -- the family's occupancies
  have hobs := torus_family_meeting_obs (τ := 2560) (D := 4400) (W := 24400)
    hk hQ hL (fastLo Q 0) (backLo Q) (famMom k 0) (backMom k)
    (fun l => famMom_eq_angle hk hQ1 hL 0 l) (fun l => backMom_eq_angle hk hQ1 hL l)
    (fun i => if i = 0 then 24 / 5 else 0)
    (fwd_back_rel_le hk) (![12288, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> norm_num)
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at hobs
  obtain ⟨hlo0, hhi0⟩ := hobs
  have eD : 2560 * (Q : ℝ) * k / (4400 * k) = 32 / 55 * Q := by
    field_simp
    ring
  have eW : 2560 * (Q : ℝ) * k / (24400 * k) = 32 / 305 * Q := by
    field_simp
    ring
  rw [eD] at hlo0
  rw [eW] at hhi0
  have hv := fwd_back_rel_le hk 1
  simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, sub_zero] at hv
  have hpass := torus_family_no_meeting_obs hk hQ hL (fastLo Q 0) (backLo Q) (famMom k 0)
    (backMom k) (fun l => famMom_eq_angle hk hQ1 hL 0 l) (fun l => backMom_eq_angle hk hQ1 hL l)
    (![12288, 3, 0] : Fin 3 → ℤ) 1 hv (by norm_num) (by norm_num)
    (T₁ := 7000 * (Q : ℝ) * k) (by positivity) le_rfl
  have hAlo : ∀ s, 0 ≤ s → s ≤ (2560 * (Q : ℝ) * k - 32 / 55 * Q) →
      arenaObs (clocksMeetGate L k) (arenaKick (idxFreeU hHc s) (outBackRay hk hQ hL ![12288, 0,
          0])) ≤ (2 / (10 ^ 6 * (k : ℝ))) := fun s h0 h1 => by
    rw [outBackRay, arenaObs_clocksMeetGate_placed]
    exact hlo0 s h0 h1
  have hAhi : ∀ s, (2560 * (Q : ℝ) * k - 32 / 305 * Q) ≤ s → s ≤ (2560 * (Q : ℝ) * k + 32 / 305 *
      Q) →
      1 - (2 / (10 ^ 6 * (k : ℝ))) ≤ arenaObs (clocksMeetGate L k) (arenaKick (idxFreeU hHc s)
          (outBackRay hk hQ hL ![12288, 0, 0])) := fun s h0 h1 => by
    rw [outBackRay, arenaObs_clocksMeetGate_placed]
    exact hhi0 s h0 h1
  have hBlo : ∀ s, 0 ≤ s → s ≤ 7000 * (Q : ℝ) * k →
      arenaObs (clocksMeetGate L k) (arenaKick (idxFreeU hHc s) (outBackRay hk hQ hL ![12288, 3,
          0])) ≤ (2 / (10 ^ 6 * (k : ℝ))) := fun s h0 h1 => by
    rw [outBackRay, arenaObs_clocksMeetGate_placed]
    exact hpass s h0 h1
  have hG0 : ∀ x : GenArena (MeetIdx L), 0 ≤ arenaObs (clocksMeetGate L k) x := fun x =>
    arenaObs_coincProj_nonneg _ _ _ x
  have hG1 : ∀ x : GenArena (MeetIdx L), arenaObs (clocksMeetGate L k) x ≤ 1 := fun x =>
    (le_abs_self _).trans (abs_arenaObs_coincProj_le_one _ _ _ x)
  have cA := continuous_arenaObs_idxFreeU hHc (clocksMeetGate L k) (outBackRay hk hQ hL ![12288, 0,
      0])
  have cB := continuous_arenaObs_idxFreeU hHc (clocksMeetGate L k) (outBackRay hk hQ hL ![12288, 3,
      0])
  have hε0 : (0 : ℝ) < (2 / (10 ^ 6 * (k : ℝ))) := by positivity
  have hε1 : (2 / (10 ^ 6 * (k : ℝ))) ≤ 2 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hg0 : (0 : ℝ) < (61 / (96 * (Q : ℝ))) := by positivity
  -- the times
  have hTA0 : 0 ≤ (2560 * (Q : ℝ) * k - 32 / 55 * Q) := by nlinarith
  have hTAB : (2560 * (Q : ℝ) * k - 32 / 55 * Q) ≤ (2560 * (Q : ℝ) * k - 32 / 305 * Q) := by
      nlinarith
  have hTBC : (2560 * (Q : ℝ) * k - 32 / 305 * Q) ≤ (2560 * (Q : ℝ) * k + 32 / 305 * Q) := by
      nlinarith
  have hTCD : (2560 * (Q : ℝ) * k + 32 / 305 * Q) ≤ (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525
      * Q) := by nlinarith
  have hTD7 : (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) ≤ 7000 * (Q : ℝ) * k := by
      nlinarith
  have hTD0 : 0 ≤ (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) := by nlinarith
  -- the meeting pointer's displacement on the fibre, the run with the meeting
  have dA : ∀ u : ℝ, freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ
      hL ![12288, 0, 0]) u
      = 2 * (61 / (96 * (Q : ℝ))) * ∫ s in (0 : ℝ)..u, arenaObs (clocksMeetGate L k) (arenaKick
          (idxFreeU hHc s) (outBackRay hk hQ hL ![12288, 0, 0])) := fun u => by
    rw [freeShift]
    ring
  have dB : ∀ u : ℝ, freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ
      hL ![12288, 3, 0]) u
      = 2 * (61 / (96 * (Q : ℝ))) * ∫ s in (0 : ℝ)..u, arenaObs (clocksMeetGate L k) (arenaKick
          (idxFreeU hHc s) (outBackRay hk hQ hL ![12288, 3, 0])) := fun u => by
    rw [freeShift]
    ring
  have eg1 : 2 * (61 / (96 * (Q : ℝ))) * ((2 / (10 ^ 6 * (k : ℝ))) * (2561 * (Q : ℝ) * k)) ≤ 1 /
      100 := by
    have e : 2 * (61 / (96 * (Q : ℝ))) * ((2 / (10 ^ 6 * (k : ℝ))) * (2561 * (Q : ℝ) * k)) = 2 * 61
        * 2 * 2561 / (96 * 10 ^ 6) := by
      field_simp
    rw [e]
    norm_num
  have dA_small : ∀ u, 0 ≤ u → u ≤ (2560 * (Q : ℝ) * k - 32 / 55 * Q) →
      freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ hL ![12288, 0,
          0]) u ≤ 1 / 100 := fun u h0 h1 => by
    rw [dA]
    have h := integral_le_of_small cA h0 fun s hs0 hs1 => hAlo s hs0 (hs1.trans h1)
    have h2 : (2 / (10 ^ 6 * (k : ℝ))) * u ≤ (2 / (10 ^ 6 * (k : ℝ))) * (2561 * (Q : ℝ) * k) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hε0.le
    nlinarith [mul_le_mul_of_nonneg_left (h.trans h2) (by positivity : (0 : ℝ) ≤ 2 * (61 / (96 * (Q
        : ℝ))))]
  have dA_big : ∀ u, (2560 * (Q : ℝ) * k + 32 / 305 * Q) ≤ u →
      13 / 50 ≤ freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ hL
          ![12288, 0, 0]) u := fun u h1 => by
    rw [dA]
    have h := le_integral_of_large cA (fun s => hG0 _) (hTA0.trans hTAB) hTBC h1 hAhi
    have e : 2 * (61 / (96 * (Q : ℝ))) * ((1 - 2 / 10 ^ 6) * ((2560 * (Q : ℝ) * k + 32 / 305 * Q) -
        (2560 * (Q : ℝ) * k - 32 / 305 * Q))) = 4 / 15 * (1 - 2 / 10 ^ 6) := by
      field_simp
      ring
    have h3 : (1 - 2 / 10 ^ 6) * ((2560 * (Q : ℝ) * k + 32 / 305 * Q) - (2560 * (Q : ℝ) * k - 32 /
        305 * Q)) ≤ (1 - (2 / (10 ^ 6 * (k : ℝ)))) * ((2560 * (Q : ℝ) * k + 32 / 305 * Q) - (2560 *
        (Q : ℝ) * k - 32 / 305 * Q)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left (h3.trans h) (by positivity : (0 : ℝ) ≤ 2 * (61 / (96 * (Q
        : ℝ))))
    rw [e] at h4
    linarith
  have dA_le : ∀ u, (2560 * (Q : ℝ) * k - 32 / 55 * Q) ≤ u → u ≤ (2560 * (Q : ℝ) * k + 32 / 305 * Q
      + 16 / 1525 * Q) →
      freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ hL ![12288, 0,
          0]) u ≤ 9 / 10 := fun u h0 h1 => by
    rw [dA]
    have h := integral_le_of_small_then_one cA (fun s => hG1 _) hTA0 h0 hAlo
    have h2 : (2 / (10 ^ 6 * (k : ℝ))) * (2560 * (Q : ℝ) * k - 32 / 55 * Q) ≤ (2 / (10 ^ 6 * (k :
        ℝ))) * (2561 * (Q : ℝ) * k) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hε0.le
    have e : 2 * (61 / (96 * (Q : ℝ))) * ((2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) -
        (2560 * (Q : ℝ) * k - 32 / 55 * Q)) = 2 * 61 / 96 * (11696 / 16775) := by
      field_simp
      ring
    have h5 : 2 * (61 / (96 * (Q : ℝ))) * (u - (2560 * (Q : ℝ) * k - 32 / 55 * Q)) ≤ 2 * (61 / (96
        * (Q : ℝ))) * ((2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) - (2560 * (Q : ℝ) * k -
        32 / 55 * Q)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * (61 / (96 * (Q : ℝ))))
    have h7 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * (61 / (96 * (Q : ℝ))))
    rw [e] at h5
    nlinarith
  have dB_small : ∀ u, 0 ≤ u → u ≤ (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) →
      freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ hL ![12288, 3,
          0]) u ≤ 1 / 100 := fun u h0 h1 => by
    rw [dB]
    have h := integral_le_of_small cB h0 fun s hs0 hs1 =>
      hBlo s hs0 ((hs1.trans h1).trans hTD7)
    have h2 : (2 / (10 ^ 6 * (k : ℝ))) * u ≤ (2 / (10 ^ 6 * (k : ℝ))) * (2561 * (Q : ℝ) * k) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hε0.le
    nlinarith [mul_le_mul_of_nonneg_left (h.trans h2) (by positivity : (0 : ℝ) ≤ 2 * (61 / (96 * (Q
        : ℝ))))]
  have monoA : ∀ {a b : ℝ}, a ≤ b → freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ))))
      (outBackRay hk hQ hL ![12288, 0, 0]) a
      ≤ freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ hL ![12288,
          0, 0]) b := fun hab =>
    freeShift_mono_of_nonneg hHc _ hG0 (by linarith) _ hab
  have monoB : ∀ {a b : ℝ}, a ≤ b → freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ))))
      (outBackRay hk hQ hL ![12288, 3, 0]) a
      ≤ freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ hL ![12288,
          3, 0]) b := fun hab =>
    freeShift_mono_of_nonneg hHc _ hG0 (by linarith) _ hab
  have zA : freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ hL
      ![12288, 0, 0]) 0 = 0 := freeShift_zero _ _ _ _
  have zB : freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ hL
      ![12288, 3, 0]) 0 = 0 := freeShift_zero _ _ _ _
  have hP := clocksMeetGate_isHermitian (L := L) k
  have hf := scaledTrainF_periodic (61 / (96 * (Q : ℝ)))
  have hcf := contDiff_scaledTrainF (61 / (96 * (Q : ℝ)))
  have hsh : ∀ (pa : GenArena (MeetIdx L)) (u : ℝ),
      idxPointerShift hHc hP hf (0 : AddCircle (1 : ℝ)) pa u
        = freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) pa u := fun pa u => by
    rw [idxPointerShift_of_lift_eq_zero hHc hP hf (scaledTrainF_lift_zero _),
      scaledTrainF_deriv_lift_zero]
    rfl
  have nA : ∀ u, 0 ≤ u → 0 ≤ freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ))))
      (outBackRay hk hQ hL ![12288, 0, 0]) u := fun u hu => by
    have := monoA hu
    rwa [zA] at this
  have nB : ∀ u, 0 ≤ u → 0 ≤ freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ))))
      (outBackRay hk hQ hL ![12288, 3, 0]) u := fun u hu => by
    have := monoB hu
    rwa [zB] at this
  have shut : ∀ (pa : GenArena (MeetIdx L)) (t : ℝ), 0 ≤ t →
      (∀ u, 0 ≤ u → u ≤ t → 0 ≤ freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) pa u) →
      (∀ u, 0 ≤ u → u ≤ t → freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) pa u ≤ 1
          / 100) →
      torusReleaseRun L Q k e HR r hb hcb c pa t
        = (idxArenaEquiv e (prodRay (arenaKick (idxFreeU hHc t) pa) r),
          (((1 / 12 + freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) pa t : ℝ) :
            AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) := by
    intro pa t ht0 h0 h1
    have hκ : c * ∫ u in (0 : ℝ)..t,
        b (1 / 12 + idxPointerShift hHc hP hf (0 : AddCircle (1 : ℝ)) pa u) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun u hu => ?_),
        intervalIntegral.integral_const, smul_zero, mul_zero]
      rw [Set.uIcc_of_le ht0] at hu
      show b (1 / 12 + idxPointerShift hHc hP hf (0 : AddCircle (1 : ℝ)) pa u) = 0
      rw [hsh]
      exact hshut _ (by linarith [h0 u hu.1 hu.2]) (by linarith [h1 u hu.1 hu.2])
    rw [torusReleaseRun, hamiltonianFlow_released_return e hHc hP hHR hf hb hcf hcb c pa r
      (1 / 12) 0 t, hκ, idxFreeU_zero, arenaKick_one,
      idxCarrierU_of_lift_eq_zero hHc hP hf (scaledTrainF_lift_zero _), hsh]
  refine ⟨fun t ht0 htd => shut _ t ht0 (fun u hu _ => nB u hu)
      (fun u hu hut => dB_small u hu (hut.trans htd)),
    fun t ht0 hta => shut _ t ht0 (fun u hu _ => nA u hu)
      (fun u hu hut => dA_small u hu (hut.trans hta)), fun t htc htd => ?_⟩
  have hFc : Continuous fun u : ℝ => b (1 / 12 + freeShift hHc (clocksMeetGate L k)
      (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ hL ![12288, 0, 0]) u) :=
    hcb.continuous.comp (continuous_const.add (continuous_freeShift hHc _ _ _))
  have hTC0 : 0 ≤ (2560 * (Q : ℝ) * k + 32 / 305 * Q) := (hTA0.trans hTAB).trans hTBC
  have hlo := le_integral_of_large hFc (fun s => hb0 _) hTC0 htc le_rfl
    (m := 1) fun s hs1 hs2 => by
      rw [hopen _ (by linarith [dA_big s hs1])
        (by linarith [dA_le s ((hTAB.trans hTBC).trans hs1) (hs2.trans htd)])]
  have hhi := integral_le_of_small_then_one hFc (fun s => hb1 _) hTA0
    ((hTAB.trans hTBC).trans htc) (ε := 0) fun s hs0 hs1 => by
      rw [hshut _ (by linarith [nA s hs0]) (by linarith [dA_small s hs0 hs1])]
  refine ⟨c * ∫ u in (0 : ℝ)..t, b (1 / 12 + freeShift hHc (clocksMeetGate L k)
      (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ hL ![12288, 0, 0]) u), ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) hc
  · exact mul_le_mul_of_nonneg_left (by linarith) hc
  · rw [torusReleaseRun, hamiltonianFlow_released_return e hHc hP hHR hf hb hcf hcb c
      (outBackRay hk hQ hL ![12288, 0, 0]) r (1 / 12) 0 t,
      idxCarrierU_of_lift_eq_zero hHc hP hf (scaledTrainF_lift_zero _)]
    simp only [hsh]

end Release

end CSD.RecordLayer

end
