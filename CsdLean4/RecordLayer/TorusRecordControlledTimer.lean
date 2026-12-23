/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordControlledTimer
public import CsdLean4.RecordLayer.MeetingOperationalEvent

/-!
# On the torus family: the record of a meeting stops a timer

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, step S5 of
`specs/operational-spacetime-architecture.md` (nodes N2 and N3 on the common family; conjunct 2
of its §6). No new assumption beyond UA-18 (c′) and UA-20.

`operationalSpacetime_from_sigma` lacked a conjunct on the torus family in which a record
controls a later interaction. The corpus had one on the rings of #437
(`RecordLayer/RecordControlledTimer.lean`) and none on the torus. Here it is built from the
family's two clocks.

**The arena.** The carrier of the out clock and the returning clock of the family, with no
term between them. A first pointer, the meeting pointer, is coupled to the projector "the two
clocks' sites are near" (`clocksMeetGate`, UA-18 (c′)) with the strength `61/(96 Q)`. A second
pointer, the timer, is driven by the constant `1` through a window of the meeting pointer's
angle (UA-20), at the rate `200/Q`. One energy.

**The two preparations.** The returning clock placed at `Q k · (12288, 0, 0)`, so that the two
clocks meet at the flow time `2560 Q k`; and placed at `Q k · (12288, 3, 0)`, three units aside,
so that they pass.

* `stepShift_sector_eq_freeShift` — on a fibre, a pointer coupled to an observable of a free
  carrier is displaced by `freeShift`;
* `integral_le_of_small`, `integral_le_of_small_then_one`, `le_integral_of_large`;
* `exists_mem_stampArrivalStarts_of_level` — an arrival start from a displacement that reaches
  a level `s_b` with `1/3 < r₀ + s_b < 5/6`;
* `torusTimerReadout`, `torusTimerStart`;
* ★★★ `torus_meeting_record_stops_timer` — **there are open sets `U`, `V` of starts of the
  whole arena around the two preparations such that, for every `z ∈ U` and `z' ∈ V`: a record
  arrives at the meeting pointer in the run from `z` and not in the run from `z'`, in the
  window `[t_a, t_d]` (`TickReadout.RecordArrives`); and at the common flow time `t_d` the
  timer has counted `c` in the run from `z` and `c'` in the run from `z'`, both recorded
  facts, with `c < c'`.** Here `t_a = 2560 Q k − (32/55) Q` and
  `t_d = 2560 Q k + (32/305) Q + (16/1525) Q`.

## Exact scope

* **Why the counts differ.** At the prepared starts the meeting pointer's displacement is at
  most `1/24` up to `t_a` in both runs, and in the run with the meeting it is between `13/50`
  and `9/10` over the last `(16/1525) Q` of flow time before `t_d`, where the window is `0`.
  The timer loses `200/Q · (16/1525) Q > 2` turns against the run without the meeting. The
  open sets come from continuity; their size is not bounded below.
* **One flow time.** After `t_d` neither run is described; the meeting pointer goes on turning
  if the clocks stay near.
* **The meeting pointer's strength is not the corpus's.** It is `61/(96 Q)`, about half of
  `meetStrength 2560 64000 Q`, with the windows `D = 4400`, `W = 24400` of
  `torus_family_meeting_obs`, chosen so that the displacement is located when the window ends.
* **The timer reads the meeting pointer's angle only**, as on the ring.
* **Supplied:** the clocks' places in the two starts, the flow times, the window numbers.

References: `specs/BACKLOG.md` #447, #445 (RS5); `specs/operational-spacetime-architecture.md`
(N2, N3, S5; §6, conjunct 2); `specs/unified-record-spacetime-plan.md` (UA-18, UA-20, UD-369,
UD-380); `RecordLayer/RecordControlledTimer.lean` (`timer_counts_lt`,
`timerShift_of_lift_eq_zero`, `timerStarts`); `RecordLayer/MeetingOperationalEvent.lean`
(`clocksMeetGate`, `outBackRay`, `arenaObs_clocksMeetGate_placed`);
`RecordLayer/TorusFamilyMeetingRecord.lean` (`torus_family_meeting_obs`,
`torus_family_no_meeting_obs`); `RecordLayer/UnifiedReleasedStamp.lean` (`stampReadout`,
`stampArrivalStarts_counts`, `stampZeroStarts_count`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### A pointer on an observable of a free carrier -/

section Bridge

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {N : ℕ} (e : ν ≃ Fin (N + 1))
  {A G : Matrix ν ν ℂ} {h : ℝ → ℝ}

/-- On a fibre where its profile vanishes, a pointer coupled to an observable `G` of a carrier
with no other term is displaced by `freeShift`. -/
theorem stepShift_sector_eq_freeShift (hA : A.IsHermitian) (hh : Function.Periodic h 1)
    (hch : ContDiff ℝ ∞ h) (p : GenArena ν) (θ : KTorus) {χ : KTorus}
    (h0 : hh.lift χ.2 = 0) (u : ℝ) :
    stepShift
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e A)))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e G))) hh hch ((idxArenaEquiv e p, θ), χ) u
      = freeShift hA G (hh.deriv_periodic.lift χ.2) p u := by
  have key : ∀ v : ℝ,
      sectorEnergy (schrodingerHamiltonian (Matrix.reindex e e G))
          ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
            (contMDiff_stepEnergy
              (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
                (Matrix.reindex e e A)))
              (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
                (Matrix.reindex e e G))) hh hch) v ((idxArenaEquiv e p, θ), χ)).1
        = -2 * arenaObs G (arenaKick (idxFreeU hA v) p) := fun v => by
    rw [stepFlow_fst_of_lift_eq_zero
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e A)))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e G))) hh hch _ h0 v,
      hamiltonianFlow_sectorEnergy_schrodinger (hA.reindex e), sectorEnergy_apply]
    show schrodingerHamiltonian (Matrix.reindex e e G)
      (Matrix.schrodingerUnitary (hA.reindex e) v • (idxArenaEquiv e p : CPN (N + 1))) = _
    rw [← idxArenaEquiv_kick_free e hA, schrodingerHamiltonian_reindex]
  rw [stepShift, freeShift]
  simp only [key]
  rw [intervalIntegral.integral_const_mul]
  ring

end Bridge

/-! ### Three integrals -/

/-- An integral of a function at most `ε` on `[0, u]`. -/
theorem integral_le_of_small {f : ℝ → ℝ} (hf : Continuous f) {ε u : ℝ} (hu : 0 ≤ u)
    (hε : ∀ s, 0 ≤ s → s ≤ u → f s ≤ ε) : ∫ s in (0 : ℝ)..u, f s ≤ ε * u := by
  have h := intervalIntegral.integral_mono_on hu (hf.intervalIntegrable 0 u)
    (intervalIntegrable_const (μ := volume) (c := ε)) fun s hs => hε s hs.1 hs.2
  rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at h

/-- An integral of a function at most `ε` on `[0, a]` and at most `1` after. -/
theorem integral_le_of_small_then_one {f : ℝ → ℝ} (hf : Continuous f) (h1 : ∀ s, f s ≤ 1)
    {ε a u : ℝ} (ha : 0 ≤ a) (hau : a ≤ u) (hε : ∀ s, 0 ≤ s → s ≤ a → f s ≤ ε) :
    ∫ s in (0 : ℝ)..u, f s ≤ ε * a + (u - a) := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a u)
  have h2 := integral_le_of_small hf ha hε
  have h3 := intervalIntegral.integral_mono_on hau (hf.intervalIntegrable a u)
    (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) fun s _ => h1 s
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h3
  linarith

/-- An integral of a non-negative function that is at least `m` on `[b, c]`. -/
theorem le_integral_of_large {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ s, 0 ≤ f s)
    {m b c u : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hcu : c ≤ u)
    (hm : ∀ s, b ≤ s → s ≤ c → m ≤ f s) : m * (c - b) ≤ ∫ s in (0 : ℝ)..u, f s := by
  have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 b) (hf.intervalIntegrable b c)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 c) (hf.intervalIntegrable c u)
  have n1 := intervalIntegral.integral_nonneg (μ := volume) hb fun s _ => h0 s
  have n2 := intervalIntegral.integral_nonneg (μ := volume) hcu fun s _ => h0 s
  have h3 := intervalIntegral.integral_mono_on hbc (intervalIntegrable_const (μ := volume) (c := m))
    (hf.intervalIntegrable b c) fun s hs => hm s hs.1 hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h3
  linarith

/-! ### Arrival starts from a level -/

section Level

variable {N : ℕ} {h₁ h₃ w : ℝ → ℝ} {H G₁ K : KSigma (N + 1) → ℝ}
  (hH : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H)
  (hG₁ : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ G₁)
  (hK : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ K)
  (hh₁ : Function.Periodic h₁ 1) (hch₁ : ContDiff ℝ ∞ h₁)
  (hh₃ : Function.Periodic h₃ 1) (hch₃ : ContDiff ℝ ∞ h₃)
  (hw : Function.Periodic w 1) (hcw : ContDiff ℝ ∞ w)

/-- **An arrival start from a displacement that reaches a level.** As
`exists_mem_stampArrivalStarts`, with the displaying angle reached at a level `s_b` with
`1/3 < r₀ + s_b < 5/6` in place of `1/3`. -/
theorem exists_mem_stampArrivalStarts_of_level (x : EchoSigma N) {ψ : KTorus}
    (h0 : hh₃.lift ψ.2 = 0) {r₀ t₁ t sb : ℝ} (hr : r₀ ∈ Ioo (0 : ℝ) (1 / 6))
    (hx : x.2.1 = (r₀ : AddCircle (1 : ℝ))) (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t)
    (hm : MonotoneOn (fun u : ℝ => stepShift hH hG₁ hh₁ hch₁ x u) (Icc 0 t))
    (h1 : stepShift hH hG₁ hh₁ hch₁ x t₁ < 1 / 6) (hb1 : 1 / 3 < r₀ + sb)
    (hb2 : r₀ + sb < 5 / 6) (h2 : sb ≤ stepShift hH hG₁ hh₁ hch₁ x t)
    (h3 : r₀ + stepShift hH hG₁ hh₁ hch₁ x t < 1) :
    ∃ τ b : ℝ, t₁ ≤ τ ∧ 0 < b ∧ b ≤ t
      ∧ (x, ψ) ∈ stampArrivalStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw τ b t := by
  have hc := (continuous_stepShift_time hH hG₁ hh₁ hch₁ x).continuousOn (s := Icc t₁ t)
  have hd0 := stepShift_zero hH hG₁ hh₁ hch₁ x
  have hsb : (1 : ℝ) / 6 < sb := by linarith [hr.2]
  obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc h12 hc
    (show (1 / 6 : ℝ) ∈ Icc _ _ from ⟨h1.le, by linarith⟩)
  obtain ⟨b, hb, hbe⟩ := intermediate_value_Icc h12 hc
    (show sb ∈ Icc _ _ from ⟨by linarith, h2⟩)
  dsimp only at hτe hbe
  have hτ0 : 0 ≤ τ := ht₁.trans hτ.1
  have hb0 : 0 < b := by
    rcases (ht₁.trans hb.1).lt_or_eq with h | h
    · exact h
    · rw [← h, hd0] at hbe
      linarith
  have ang : ∀ u, (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u (x, ψ)).1.2.1
      = ((r₀ + stepShift hH hG₁ hh₁ hch₁ x u : ℝ) : AddCircle (1 : ℝ)) := fun u => by
    rw [stampDetectorAngle_of_lift_eq_zero hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw x h0 u, hx,
      AddCircle.coe_add]
  refine ⟨τ, b, hτ.1, hb0, hb.2, ⟨r₀, hr, hx.symm⟩, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · have e1 := hm ⟨le_rfl, hu.1.trans (hu.2.trans hτ.2)⟩ ⟨hu.1, hu.2.trans hτ.2⟩ hu.1
    have e2 := hm ⟨hu.1, hu.2.trans hτ.2⟩ ⟨hτ0, hτ.2⟩ hu.2
    dsimp only at e1 e2
    rw [hd0] at e1
    rw [hτe] at e2
    exact ⟨_, ⟨by linarith [hr.1], by linarith [hr.2]⟩, (ang u).symm⟩
  · have e1 := hm ⟨hτ0, hτ.2⟩ ⟨hτ0.trans hu.1, hu.2⟩ hu.1
    have e2 := hm ⟨hτ0.trans hu.1, hu.2⟩ ⟨hτ0.trans (hu.1.trans hu.2), le_rfl⟩ hu.2
    dsimp only at e1 e2
    rw [hτe] at e1
    exact ⟨_, ⟨by linarith [hr.1], by linarith⟩, (ang u).symm⟩
  · refine ⟨r₀ + stepShift hH hG₁ hh₁ hch₁ x b, ⟨?_, ?_⟩, (ang b).symm⟩
    · rw [hbe]
      exact hb1
    · rw [hbe]
      exact hb2

end Level

/-! ### The instance on the torus family -/

section Torus

variable {L : ℕ} [NeZero L]

set_option synthInstance.maxSize 4096 in
/-- **The tick readout of two clocks of the family with a meeting pointer and a timer.** Pointer
`0` is the arena's own and is coupled to nothing; pointer `1` is the meeting pointer, on the
projector "the two clocks' sites are near" with the strength `61/(96 Q)`; pointer `2` is the
timer, driven by the constant `1` through the window `arcWindow (1/12) (1/10) (1/24)` of the
meeting pointer's angle at the rate `200/Q`. -/
def torusTimerReadout (L : ℕ) (Q k : ℕ) {N : ℕ} (e : MeetIdx L ≃ Fin (N + 1)) :=
  stampReadout
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (compositeH (famClockH L Q k) (famClockH L Q k)))))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (clocksMeetGate L k))))
    (contMDiff_const :
      ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ fun _ : KSigma (N + 1) => (1 : ℝ))
    (scaledTrainF_periodic (61 / (96 * (Q : ℝ)))) (contDiff_scaledTrainF (61 / (96 * (Q : ℝ))))
    (scaledTrainF_periodic (-(200 / (Q : ℝ)))) (contDiff_scaledTrainF (-(200 / (Q : ℝ))))
    (arcWindow_periodic (1 / 12) (1 / 10) (1 / 24)) (contDiff_arcWindow (1 / 12) (1 / 10) (1 / 24))

/-- **A prepared start**: the two clocks' ray `P`, the three pointers at `1/12` on the fibre
`0`. -/
def torusTimerStart {N : ℕ} (e : MeetIdx L ≃ Fin (N + 1)) (P : GenArena (MeetIdx L)) :
    TriSigma N :=
  (((idxArenaEquiv e P, ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **On the torus family the record of a meeting stops a timer.** The out clock and the
returning clock of the family, a meeting pointer and a timer, one energy. Two preparations:
the returning clock placed so that the clocks meet at `2560 Q k`, and placed three units aside.
There are open sets `U`, `V` of starts of the whole arena around the two preparations such
that, for every `z ∈ U` and `z' ∈ V`:

* a record arrives at the meeting pointer in the run from `z` and not in the run from `z'`, in
  the window `[2560 Q k − (32/55) Q, 2560 Q k + (32/305) Q + (16/1525) Q]` of flow time;
* at the later of those two flow times the timer has counted `c` in the run from `z` and `c'`
  in the run from `z'`, both recorded facts, and `c < c'`. -/
theorem torus_meeting_record_stops_timer {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : MeetIdx L ≃ Fin (N + 1)) :
    ∃ U V : Set (TriSigma N), IsOpen U ∧ IsOpen V
      ∧ (torusTimerStart e (outBackRay hk hQ hL ![12288, 0, 0])) ∈ U
      ∧ (torusTimerStart e (outBackRay hk hQ hL ![12288, 3, 0])) ∈ V
      ∧ ∀ z ∈ U, ∀ z' ∈ V,
        (torusTimerReadout L Q k e).RecordArrives (1 : Fin 3) z z'
          (2560 * (Q : ℝ) * k - 32 / 55 * Q)
          (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q)
        ∧ ∃ c c' : ℕ,
          z ∈ (torusTimerReadout L Q k e).semantics.event
              (TickReadout.startFact (2 : Fin 3)
                (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) c)
          ∧ z' ∈ (torusTimerReadout L Q k e).semantics.event
              (TickReadout.startFact (2 : Fin 3)
                (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) c')
          ∧ c < c' := by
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
  -- the arena
  have hHs := (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
    (Matrix.reindex e e (compositeH (famClockH L Q k) (famClockH L Q k)))))
  have hGd := (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
    (Matrix.reindex e e (clocksMeetGate L k))))
  have hKc : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ fun _ : KSigma (N + 1) => (1 : ℝ) :=
    contMDiff_const
  have hhd := scaledTrainF_periodic (61 / (96 * (Q : ℝ)))
  have hcd := contDiff_scaledTrainF (61 / (96 * (Q : ℝ)))
  have hhc := scaledTrainF_periodic (-(200 / (Q : ℝ)))
  have hcc := contDiff_scaledTrainF (-(200 / (Q : ℝ)))
  have hw := arcWindow_periodic (1 / 12) (1 / 10) (1 / 24)
  have hcw := contDiff_arcWindow (1 / 12) (1 / 10) (1 / 24)
  have hw0 : ∀ x, 0 ≤ arcWindow (1 / 12) (1 / 10) (1 / 24) x := fun x => arcWindow_nonneg _ _ _ _
  have hK0 : ∀ _s : KSigma (N + 1), (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hlam : hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ)) = (200 / (Q : ℝ)) := by
    rw [scaledTrainF_deriv_lift_zero, neg_neg]
  have hlam0 : (0 : ℝ) < (200 / (Q : ℝ)) := by positivity
  have EA : ∀ u : ℝ, stepShift hHs hGd hhd hcd
        ((idxArenaEquiv e (outBackRay hk hQ hL ![12288, 0, 0]), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1
            : ℝ)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u
      = freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ hL ![12288,
          0, 0]) u := fun u => by
    rw [stepShift_sector_eq_freeShift e hHc hhd hcd _ _ (scaledTrainF_lift_zero _) u,
      scaledTrainF_deriv_lift_zero]
  have EB : ∀ u : ℝ, stepShift hHs hGd hhd hcd
        ((idxArenaEquiv e (outBackRay hk hQ hL ![12288, 3, 0]), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1
            : ℝ)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u
      = freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay hk hQ hL ![12288,
          3, 0]) u := fun u => by
    rw [stepShift_sector_eq_freeShift e hHc hhd hcd _ _ (scaledTrainF_lift_zero _) u,
      scaledTrainF_deriv_lift_zero]
  -- the window along the two runs
  have gZ : ∀ u, (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) - 16 / 1525 * Q ≤ u → u ≤
      (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) →
      arcWindow (1 / 12) (1 / 10) (1 / 24) (1 / 12 + stepShift hHs hGd hhd hcd
        ((idxArenaEquiv e (outBackRay hk hQ hL ![12288, 0, 0]), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1
            : ℝ)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u) = 0 := fun u h1
              h2 => by
    rw [EA]
    have a1 := dA_big u (by linarith)
    have a2 := dA_le u (by nlinarith) h2
    have hnn : 0 ≤ 1 / 12 + freeShift hHc (clocksMeetGate L k) (-(61 / (96 * (Q : ℝ)))) (outBackRay
        hk hQ hL ![12288, 0, 0]) u - 1 / 12 := by
      linarith
    exact arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_of_nonneg hnn]; linarith) (by rw [abs_of_nonneg hnn]; linarith)
  have gB : ∀ u, 0 ≤ u → u ≤ (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) →
      arcWindow (1 / 12) (1 / 10) (1 / 24) (1 / 12 + stepShift hHs hGd hhd hcd
        ((idxArenaEquiv e (outBackRay hk hQ hL ![12288, 3, 0]), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1
            : ℝ)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u) = 1 := fun u h1
              h2 => by
    rw [EB]
    have a1 := dB_small u h1 h2
    have a2 := monoB h1
    rw [zB] at a2
    exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_le]; constructor <;> linarith)
  have hcA : Continuous fun u : ℝ => arcWindow (1 / 12) (1 / 10) (1 / 24)
      (1 / 12 + stepShift hHs hGd hhd hcd
        ((idxArenaEquiv e (outBackRay hk hQ hL ![12288, 0, 0]), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1
            : ℝ)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u) :=
    hcw.continuous.comp (continuous_const.add (continuous_stepShift_time hHs hGd hhd hcd _))
  -- the timer's displacements
  have TAe : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (torusTimerStart e (outBackRay
      hk hQ hL ![12288, 0, 0])) t
      = hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t, arcWindow (1 / 12) (1 / 10) (1 / 24)
            (1 / 12 + stepShift hHs hGd hhd hcd
              ((idxArenaEquiv e (outBackRay hk hQ hL ![12288, 0, 0]), ((((1 / 12 : ℝ) : ℝ) :
                  AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
                ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u) :=
    fun t => timerShift_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw (fun _ => rfl)
      (idxArenaEquiv e (outBackRay hk hQ hL ![12288, 0, 0]), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 :
          ℝ)), (0 : AddCircle (1 : ℝ))))
      (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _) (r₀ := 1 / 12) rfl t
  have TBe : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (torusTimerStart e (outBackRay
      hk hQ hL ![12288, 3, 0])) t
      = hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t, arcWindow (1 / 12) (1 / 10) (1 / 24)
            (1 / 12 + stepShift hHs hGd hhd hcd
              ((idxArenaEquiv e (outBackRay hk hQ hL ![12288, 3, 0]), ((((1 / 12 : ℝ) : ℝ) :
                  AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
                ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u) :=
    fun t => timerShift_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw (fun _ => rfl)
      (idxArenaEquiv e (outBackRay hk hQ hL ![12288, 3, 0]), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 :
          ℝ)), (0 : AddCircle (1 : ℝ))))
      (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _) (r₀ := 1 / 12) rfl t
  have hΔ0 : (0 : ℝ) ≤ 16 / 1525 * Q := by positivity
  have hA : stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (torusTimerStart e (outBackRay hk hQ hL
      ![12288, 0, 0])) (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q)
      ≤ (200 / (Q : ℝ)) * ((2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) - 16 / 1525 * Q) :=
          by
    rw [TAe, hlam]
    exact mul_le_mul_of_nonneg_left (integral_le_sub_of_tail_zero hcA hΔ0 (by nlinarith)
      (fun u => arcWindow_le_one _ _ _ _) gZ) hlam0.le
  have hB : stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (torusTimerStart e (outBackRay hk hQ hL
      ![12288, 3, 0])) (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q)
      = (200 / (Q : ℝ)) * (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) := by
    rw [TBe, hlam, integral_eq_of_eq_one hTD0 gB]
  have hAB : stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (torusTimerStart e (outBackRay hk hQ hL
      ![12288, 0, 0])) (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) + 7 / 6 + 2 * (1 / 200)
      ≤ stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (torusTimerStart e (outBackRay hk hQ hL
          ![12288, 3, 0])) (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) := by
    have e1 : (200 / (Q : ℝ)) * ((2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) - 16 / 1525 *
        Q) = (200 / (Q : ℝ)) * (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) - 3200 / 1525 :=
        by
      field_simp
      ring
    rw [hB]
    linarith
  -- the meeting pointer's two counts, and none
  have hmonoA : MonotoneOn (fun u : ℝ => stepShift hHs hGd hhd hcd
      ((idxArenaEquiv e (outBackRay hk hQ hL ![12288, 0, 0]), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 :
          ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u) (Icc 0 (2560 * (Q :
            ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q)) := fun a _ b _ hab => by
    show stepShift hHs hGd hhd hcd _ a ≤ stepShift hHs hGd hhd hcd _ b
    rw [EA, EA]
    exact monoA hab
  have hmonoB : MonotoneOn (fun u : ℝ => stepShift hHs hGd hhd hcd
      ((idxArenaEquiv e (outBackRay hk hQ hL ![12288, 3, 0]), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 :
          ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u) (Icc 0 (2560 * (Q :
            ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q)) := fun a _ b _ hab => by
    show stepShift hHs hGd hhd hcd _ a ≤ stepShift hHs hGd hhd hcd _ b
    rw [EB, EB]
    exact monoB hab
  obtain ⟨τ, bd, hτ1, hbd0, hbd2, hz1⟩ := exists_mem_stampArrivalStarts_of_level
    hHs hGd hKc hhd hcd hhc hcc hw hcw
    ((idxArenaEquiv e (outBackRay hk hQ hL ![12288, 0, 0]), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 :
        ℝ)), (0 : AddCircle (1 : ℝ)))),
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (r₀ := 1 / 12) (sb := 13 / 50) ⟨by norm_num, by norm_num⟩ rfl
    hTA0 (by linarith) hmonoA
    (by rw [EA]; linarith [dA_small _ hTA0 le_rfl]) (by norm_num) (by norm_num)
    (by rw [EA]; exact dA_big _ hTCD)
    (by rw [EA]; linarith [dA_le _ (by linarith) le_rfl])
  have hz1B : (torusTimerStart e (outBackRay hk hQ hL ![12288, 3, 0])) ∈ stampZeroStarts hHs hGd
      hKc hhd hcd hhc hcc hw hcw (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) :=
    mem_stampZeroStarts_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw
      ((idxArenaEquiv e (outBackRay hk hQ hL ![12288, 3, 0]), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 :
          ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hmonoB
      (by rw [EB]; linarith [dB_small _ hTD0 le_rfl])
  have hzA : (torusTimerStart e (outBackRay hk hQ hL ![12288, 0, 0])) ∈ timerStarts hHs hGd hKc hhd
      hcd hhc hcc hw hcw (torusTimerStart e (outBackRay hk hQ hL ![12288, 0, 0])) (2560 * (Q : ℝ) *
      k + 32 / 305 * Q + 16 / 1525 * Q) (1 / 200) :=
    ⟨by rw [sub_self, abs_zero]; norm_num,
      by
        show 0 < hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        rw [hlam]
        exact hlam0,
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hzB : (torusTimerStart e (outBackRay hk hQ hL ![12288, 3, 0])) ∈ timerStarts hHs hGd hKc hhd
      hcd hhc hcc hw hcw (torusTimerStart e (outBackRay hk hQ hL ![12288, 3, 0])) (2560 * (Q : ℝ) *
      k + 32 / 305 * Q + 16 / 1525 * Q) (1 / 200) :=
    ⟨by rw [sub_self, abs_zero]; norm_num,
      by
        show 0 < hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        rw [hlam]
        exact hlam0,
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  refine ⟨_, _, (isOpen_stampArrivalStarts hHs hGd hKc hhd hcd hhc hcc hw hcw τ bd _).inter
      (isOpen_timerStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ _),
    (isOpen_stampZeroStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _).inter
      (isOpen_timerStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ _),
    ⟨hz1, hzA⟩, ⟨hz1B, hzB⟩, fun z hz z' hz' => ?_⟩
  obtain ⟨c0, c1⟩ := stampArrivalStarts_counts hHs hGd hKc hhd hcd hhc hcc hw hcw hτ1 hbd0 hbd2 hz.1
  have c0' := stampZeroStarts_count hHs hGd hKc hhd hcd hhc hcc hw hcw hz'.1
  obtain ⟨c, c', hc, hc', hlt⟩ := timer_counts_lt hHs hGd hKc hhd hcd hhc hcc hw hcw hw0 hK0
    hTD0 hz.2 hz'.2 hAB
  refine ⟨TickReadout.recordArrives_of_facts _ (1 : Fin 3) hTD0 ?_ ?_ ?_, c, c', ?_, ?_, hlt⟩
  · exact (TickReadout.mem_event_startFact _ _ _ _ _).2 c0
  · exact (TickReadout.mem_event_startFact _ _ _ _ _).2 c1
  · exact (TickReadout.mem_event_startFact _ _ _ _ _).2 c0'
  · exact (TickReadout.mem_event_startFact _ _ _ _ _).2 hc
  · exact (TickReadout.mem_event_startFact _ _ _ _ _).2 hc'

end Torus

end CSD.RecordLayer

end
