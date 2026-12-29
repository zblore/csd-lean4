/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TorusRecordStopsClock

/-!
# A record that stops a reading, from the detector's expectations

**Category:** 7-SigmaLayer (the record layer). BACKLOG #448 (SP2, item (b): a reading
triggered by a record), #447 (S5, S8). Assumptions UA-18 (c′), UA-20, UA-22 (d); no new
assumption.

`torus_record_stops_clock` (UD-390) has one clock whose reading a record switches off. Its
proof is here separated from that clock: two carriers with one energy, a detector pointer on
an observable `G` with expectations in `[0, 1]`, and a third pointer that reads an observable
`M` through a window of the detector pointer's angle. The hypotheses are the detector's
expectation along the uncoupled orbit (small up to `t_a`, large on `[t_b₀, t_b]`) and the swing
of the reading while the window is open. The detector pointer starts at `4/25`, so that a
displacement of `9/50` shows the record and the window stays shut up to a displacement of
`83/100`: the lead before the arrival may then be up to about seven times the arrival's
window, which the family's twenty readings need.

* `arenaObs_proj_le_one` — a projector's expectation is at most `1`;
* `coincProj_translate_sites` — the coincidence projector depends only on the difference of
  the sites;
* `torus_moving_gate_obs` — the projector "within `w`" of a flat messenger and a second
  carrier in a moving box: at most `ε` up to `t_a`, at least `1 − ε` on `[t_b, t_c]`;
* `stopReadout`, `stopStart`, `StopFacts` — the arena, a prepared start, and the three
  recorded facts "the detector pointer counted `0` at `t₀`", "it counted `1` at `t₁`", "the
  third pointer counted `n` at `t`";
* ★★★ `record_stops_reading` — **there is an open set of starts around the prepared one from
  each of which, at every `t` in `[t_b, t_c]`, the three facts are recorded in the one run for
  some `n` with `|2π n − R t_a| ≤ 2π (3 v (t_b − t_a) + 7/2)`.**

## Exact scope

* **The frozen count is stated on `[t_b, t_c]`**, where `t_c` is limited by the detector
  pointer's displacement staying below `83/100`. After that the window may open again.
* **Open set, no radius.** The set is an intersection of the framework's start sets.
* **Supplied:** the two strengths, the window `arcWindow (4/25) (1/10) (1/24)`, the detector
  pointer's start `4/25`, the bounds on the expectations and the swing.
* **One detector, one reading.** The control run (a carrier that misses) of UD-390 is not
  repeated here.

References: `specs/BACKLOG.md` #448, #447; `specs/operational-spacetime-architecture.md`
(§10, SP2 task 3); `specs/unified-record-spacetime-plan.md` (UA-18, UA-20, UA-22, UD-390,
UD-520); `RecordLayer/TorusRecordStopsClock.lean` (`torus_record_stops_clock`,
`stampShift_sector_of_lift_eq_zero`); `RecordLayer/UnifiedReleasedStamp.lean`
(`stamp_arrival_reading`); `RecordLayer/TorusRecordControlledTimer.lean`
(`exists_mem_stampArrivalStarts_of_level`); `RecordLayer/UnifiedTorusMovingGate.lean`
(`torus_moving_gate_reading`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Two facts about projectors -/

/-- **A projector's expectation is at most `1`.** -/
theorem arenaObs_proj_le_one {ν : Type*} [Fintype ν] [DecidableEq ν] {P : Matrix ν ν ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) (x : GenArena ν) : arenaObs P x ≤ 1 := by
  have h1 : ((1 : Matrix ν ν ℂ) - P).IsHermitian := Matrix.isHermitian_one.sub hP
  have h2 : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP]
    simp
  have h := arenaObs_proj_nonneg h1 h2 x
  rw [arenaObs_one_sub] at h
  linarith

/-- **The coincidence projector depends only on the difference of the sites**: a messenger at
`p.1 + s` and a second carrier whose levels sit at `τ' q = τ q + s` give the projector of a
messenger at `p.1` and the carrier at `τ`. -/
theorem coincProj_translate_sites {ι S κ : Type*} [Fintype ι] [DecidableEq S]
    [DecidableEq κ] {L : ℕ} [NeZero L] (w : ι → ℝ)
    {τ τ' : κ → ι → ZMod L} {s : ι → ZMod L} (h : ∀ q, τ' q = τ q + s) :
    coincProj (fun p : (ι → ZMod L) × S => p.1 + s) τ' (torusNear L w)
      = coincProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ (torusNear L w) := by
  have hc : ∀ (p : (ι → ZMod L) × S) (q : κ),
      torusNear L w (p.1 + s) (τ' q) ↔ torusNear L w p.1 (τ q) := fun p q => by
    rw [h, torusNear_add_add]
  unfold coincProj
  congr 1
  funext pq
  simp only [hc]

/-! ### The detector's expectation for a second carrier in a moving box -/

section Obs

variable {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}
  (τ : κ → ι → ZMod L) {C₀ : Matrix κ κ ℂ}

/-- **A flat messenger and a second carrier in a moving box, at the detector.** The second
carrier keeps all but `ε_c` of its weight in the box about `y s` at every `s ≤ t_c`; the
messenger's predicted angle is more than `w + 2δ` from `y s` on some axis up to `t_a`, and
within `w − 2δ` on every axis on `[t_b, t_c]`. Then the projector "within `w i` on every axis"
has expectation at most `ε` up to `t_a` and at least `1 − ε` on `[t_b, t_c]`. -/
theorem torus_moving_gate_obs (h : IsCliffordFamily α β) {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀)
    (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) (hC : C₀.IsHermitian) (lo : ι → ℤ)
    {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ) {wk : ι → ℝ}
    (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j)
    (hp : (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
      (unitAmpD L J μ (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    (q : GenArena κ) {w δ : ι → ℝ} {y : ℝ → ι → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hγ : ∀ i, Real.cos (δ i) < 1) (hw : ∀ i, 2 * δ i ≤ w i)
    (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi) {ε εc ta tb tc : ℝ}
    (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ i)) tc + εc ≤ ε) (hta : 0 ≤ ta)
    (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hbox : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (y s) δ, arenaObs (siteSel τ k) (arenaKick (idxFreeU hC s) q) ≤ εc)
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s - y s i) < Real.cos (w i + 2 * δ i))
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i,
      Real.cos (w i - 2 * δ i) ≤ Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s - y s i)) :
    (∀ s, 0 ≤ s → s ≤ ta →
        arenaObs (coincProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ (torusNear L w))
          (prodRay (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
            (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q)) ≤ ε)
      ∧ ∀ s, tb ≤ s → s ≤ tc →
        1 - ε ≤ arenaObs (coincProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
            (torusNear L w))
          (prodRay (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
            (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q)) := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hδ i, hw i]
  have hwπ' : ∀ i, w i ≤ Real.pi := fun i => by linarith [hδ i, hwπ i]
  have hγ1 : ∀ i, (fun i => Real.cos (δ i)) i < 1 := hγ
  have hmess : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s) δ,
          arenaObs (siteSel (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) k)
            (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
              (Projectivization.mk ℂ _ hp))
        ≤ flatTailD L J μ Nw wk (fun i => Real.cos (δ i)) tc := fun s hs hstc =>
    (one_sub_sum_arenaObs_torusArcBox_flatPacket_le h he hn hμ lo hN hNL k₀ hwk0 hwk hγ hp
      hs).trans (flatTailD_mono hμ Nw hwk0 hγ1 hstc)
  refine ⟨fun s hs0 hs => ?_, fun s hbs hs => ?_⟩
  · obtain ⟨i, hi⟩ := hapart s hs0 hs
    have h1 := torusGate_le (S := S) τ
      (x := fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s) (y := y s) (hδ i) (hw0 i)
      (hwπ i) hi
      (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
        (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q)
    linarith [hmess s hs0 (hs.trans (hab.trans hbc)), hbox s hs0 (hs.trans (hab.trans hbc))]
  · have hs0 : 0 ≤ s := (hta.trans hab).trans hbs
    have h1 := torusGate_not_le (S := S) τ
      (x := fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s) (y := y s) hδ hw hwπ'
      (hnear s hbs hs)
      (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
        (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q)
    have h3 := arenaObs_coincProj_add_not
      (σ := (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)) (τ := τ) (r := torusNear L w)
      (prodRay (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
        (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q))
    linarith [hmess s hs0 hs, hbox s hs0 hs]

end Obs

/-! ### The arena -/

section Generic

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {N : ℕ}
  (e : ι × κ ≃ Fin (N + 1))

set_option synthInstance.maxSize 4096 in
/-- **The tick readout of two carriers with a detector pointer and a reading pointer.** Pointer
`0` is the arena's own and is coupled to nothing; pointer `1` is the detector's, on the
observable `G` with the strength `g`; pointer `2` reads the observable `M`, with the strength
`c₃`, through the window `arcWindow (4/25) (1/10) (1/24)` of the detector pointer's angle. -/
def stopReadout (A G M : Matrix (ι × κ) (ι × κ) ℂ) (g c₃ : ℝ) :=
  stampReadout
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) (Matrix.reindex e e A)))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) (Matrix.reindex e e G)))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) (Matrix.reindex e e M)))
    (scaledTrainF_periodic g) (contDiff_scaledTrainF g)
    (scaledTrainF_periodic c₃) (contDiff_scaledTrainF c₃)
    (arcWindow_periodic (4 / 25) (1 / 10) (1 / 24)) (contDiff_arcWindow (4 / 25) (1 / 10) (1 / 24))

/-- **A prepared start**: the ray `P` of the two carriers, the arena's pointer and the reading
pointer at `1/12`, the detector pointer at `4/25`, all on the fibre `0`. -/
def stopStart (P : GenArena (ι × κ)) : TriSigma N :=
  (((idxArenaEquiv e P, ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
    ((((4 / 25 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

set_option synthInstance.maxSize 4096 in
/-- **The three recorded facts of a stopped reading**, of the one run from `z`: "the detector
pointer counted `0` at `t₀`", "it counted `1` at `t₁`", "the reading pointer counted `n` at
`t`". -/
def StopFacts (A G M : Matrix (ι × κ) (ι × κ) ℂ) (g c₃ : ℝ) (z : TriSigma N) (t₀ t₁ t : ℝ)
    (n : ℕ) : Prop :=
  z ∈ compatibleSet (stopReadout e A G M g c₃).semantics
    [TickReadout.startFact (1 : Fin 3) t₀ 0, TickReadout.startFact (1 : Fin 3) t₁ 1,
      TickReadout.startFact (2 : Fin 3) t n]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **A record stops a reading.** Two carriers with the energy `A`, a detector pointer on
`G` (expectations in `[0, 1]`) with the strength `g`, a reading pointer on `M` (expectations in
`[−1, 1]`) with the strength `c₃` through a window of the detector pointer's angle; one
energy. Along the uncoupled orbit of the ray `P` the expectation of `G` is at most `ε` up to
`t_a` and at least `m` on `[t_b₀, t_b]`, and the reading's swing up to `t_a` is within `δ` of
`Amp (1 − cos R t)`. With `2 g ε t_a ≤ 1/100`, `9/50 ≤ 2 g m (t_b − t_b₀)` and
`2 g (ε t_a + (t_c − t_a)) ≤ 83/100`: there is an open set of starts around the prepared one
from each of which, at every `t` of `[t_b, t_c]`, "the detector pointer counted `0` at `t_a`",
"it counted `1` at `t_c`" and "the reading pointer counted `n` at `t`" are recorded facts of the
one run for some `n` with `|2π n − R t_a| ≤ 2π (3 v (t_b − t_a) + 7/2)`. -/
theorem record_stops_reading {A G M : Matrix (ι × κ) (ι × κ) ℂ} (hA : A.IsHermitian)
    (hG0 : ∀ x : GenArena (ι × κ), 0 ≤ arenaObs G x)
    (hG1 : ∀ x : GenArena (ι × κ), arenaObs G x ≤ 1)
    (hM1 : ∀ x : GenArena (ι × κ), |arenaObs M x| ≤ 1) (P : GenArena (ι × κ))
    {g c₃ R Amp δ ε m v ta tb₀ tb tc : ℝ} (hg : 0 ≤ g) (hc₃ : 0 < c₃) (hv : 2 * c₃ < v)
    (hR : 0 < R) (hAmp : 0 < Amp) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 100)
    (hA3 : 1 / 3 + δ + 1 / 500 ≤ 1 / 12 + 2 * Amp)
    (hA4 : 1 / 12 + 2 * Amp + δ + 1 / 500 ≤ 5 / 6)
    (hta : 0 ≤ ta) (hab₀ : ta ≤ tb₀) (hb₀ : tb₀ ≤ tb) (hbc : tb ≤ tc)
    (hlo : ∀ s, 0 ≤ s → s ≤ ta → arenaObs G (arenaKick (idxFreeU hA s) P) ≤ ε)
    (hhi : ∀ s, tb₀ ≤ s → s ≤ tb → m ≤ arenaObs G (arenaKick (idxFreeU hA s) P))
    (hD1 : 2 * g * (ε * ta) ≤ 1 / 100)
    (hD2 : 9 / 50 ≤ 2 * g * (m * (tb - tb₀)))
    (hD3 : 2 * g * (ε * ta + (tc - ta)) ≤ 83 / 100)
    (hclock : ∀ t, 0 ≤ t → t ≤ ta →
      |-2 * -c₃ * (∫ u in (0 : ℝ)..t, arenaObs M (arenaKick (idxFreeU hA u) P))
        - Amp * (1 - Real.cos (R * t))| ≤ δ) :
    ∃ U : Set (TriSigma N), IsOpen U ∧ stopStart e P ∈ U
      ∧ ∀ z ∈ U, ∀ t, tb ≤ t → t ≤ tc → ∃ n : ℕ, StopFacts e A G M g c₃ z ta tc t n
        ∧ |(n : ℝ) * (2 * Real.pi) - R * ta| ≤ 2 * Real.pi * (3 * v * (tb - ta) + 7 / 2) := by
  have h2g : (0 : ℝ) ≤ 2 * g := mul_nonneg zero_le_two hg
  have hab : ta ≤ tb := hab₀.trans hb₀
  have hHs := (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
    (Matrix.reindex e e A)))
  have hGd := (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
    (Matrix.reindex e e G)))
  have hKc := (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
    (Matrix.reindex e e M)))
  have hhd := scaledTrainF_periodic g
  have hcd := contDiff_scaledTrainF g
  have hh3 := scaledTrainF_periodic c₃
  have hch3 := contDiff_scaledTrainF c₃
  have hw := arcWindow_periodic (4 / 25) (1 / 10) (1 / 24)
  have hcw := contDiff_arcWindow (4 / 25) (1 / 10) (1 / 24)
  have hKb := abs_releasedObs_le_two e (M := M) hM1
  have hWb := abs_windowObs_le_two hw
    (fun x => by
      rw [abs_of_nonneg (arcWindow_nonneg _ _ _ _)]
      exact arcWindow_le_one _ _ _ _) hKb
  -- the detector pointer's displacement
  have cF : Continuous fun s : ℝ => arenaObs G (arenaKick (idxFreeU hA s) P) :=
    continuous_arenaObs_idxFreeU hA G P
  have dF : ∀ u : ℝ, freeShift hA G (-g) P u
      = 2 * g * ∫ s in (0 : ℝ)..u, arenaObs G (arenaKick (idxFreeU hA s) P) := fun u => by
    rw [freeShift]
    ring
  have hε0 : 0 ≤ ε := (hG0 _).trans (hlo 0 le_rfl hta)
  have dmono : ∀ {a b : ℝ}, a ≤ b → freeShift hA G (-g) P a ≤ freeShift hA G (-g) P b :=
    fun hab' => freeShift_mono_of_nonneg hA G hG0 (by linarith) P hab'
  have dnn : ∀ {u : ℝ}, 0 ≤ u → 0 ≤ freeShift hA G (-g) P u := fun hu => by
    have h := dmono hu
    rwa [freeShift_zero] at h
  have dsmall : ∀ u, 0 ≤ u → u ≤ ta → freeShift hA G (-g) P u ≤ 1 / 100 := fun u h0 h1 => by
    rw [dF]
    have h := integral_le_of_small cF h0 fun s hs0 hs1 => hlo s hs0 (hs1.trans h1)
    have h2 : ε * u ≤ ε * ta := mul_le_mul_of_nonneg_left h1 hε0
    have h3 := mul_le_mul_of_nonneg_left (h.trans h2) h2g
    linarith
  have dbig : ∀ u, tb ≤ u → 9 / 50 ≤ freeShift hA G (-g) P u := fun u h1 => by
    rw [dF]
    have h := le_integral_of_large cF (fun s => hG0 _) (hta.trans hab₀) hb₀ h1 hhi
    have h3 := mul_le_mul_of_nonneg_left h h2g
    linarith
  have dcap : ∀ u, ta ≤ u → u ≤ tc → freeShift hA G (-g) P u ≤ 83 / 100 := fun u h0 h1 => by
    rw [dF]
    have h := integral_le_of_small_then_one cF (fun s => hG1 _) hta h0 hlo
    have h3 := mul_le_mul_of_nonneg_left
      (h.trans (by linarith : ε * ta + (u - ta) ≤ ε * ta + (tc - ta))) h2g
    linarith
  have E : ∀ u : ℝ, stepShift hHs hGd hhd hcd
        ((idxArenaEquiv e P,
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
          ((((4 / 25 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u
      = freeShift hA G (-g) P u := fun u => by
    rw [stepShift_sector_eq_freeShift e hA hhd hcd _ _ (scaledTrainF_lift_zero _) u,
      scaledTrainF_deriv_lift_zero]
  -- the reading pointer's displacement
  have S : ∀ t : ℝ,
      stampShift hHs hGd hKc hhd hcd hh3 hch3 hw hcw (stopStart e P) t
        = -c₃ * ∫ u in (0 : ℝ)..t,
            arcWindow (4 / 25) (1 / 10) (1 / 24) (4 / 25 + freeShift hA G (-g) P u)
              * (-2 * arenaObs M (arenaKick (idxFreeU hA u) P)) := fun t => by
    have h := stampShift_sector_of_lift_eq_zero e (G := G) (M := M) hA hhd hcd hh3 hch3 hw hcw
      P ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
      (χ := ((((4 / 25 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _) (r₀ := 4 / 25) rfl t
    simp only [E, scaledTrainF_deriv_lift_zero] at h
    exact h
  have cI : Continuous fun u : ℝ =>
      arcWindow (4 / 25) (1 / 10) (1 / 24) (4 / 25 + freeShift hA G (-g) P u)
        * (-2 * arenaObs M (arenaKick (idxFreeU hA u) P)) :=
    (hcw.continuous.comp (continuous_const.add (continuous_freeShift hA _ _ P))).mul
      (continuous_const.mul (continuous_arenaObs_idxFreeU hA M P))
  have hopen : ∀ t, 0 ≤ t → t ≤ ta →
      |stampShift hHs hGd hKc hhd hcd hh3 hch3 hw hcw (stopStart e P) t
        - Amp * (1 - Real.cos (R * t))| ≤ δ := fun t h0 h1 => by
    rw [S]
    have hcongr : (∫ u in (0 : ℝ)..t,
          arcWindow (4 / 25) (1 / 10) (1 / 24) (4 / 25 + freeShift hA G (-g) P u)
            * (-2 * arenaObs M (arenaKick (idxFreeU hA u) P)))
        = ∫ u in (0 : ℝ)..t, -2 * arenaObs M (arenaKick (idxFreeU hA u) P) :=
      intervalIntegral.integral_congr fun u hu => by
        rw [Set.uIcc_of_le h0] at hu
        show arcWindow (4 / 25) (1 / 10) (1 / 24) (4 / 25 + freeShift hA G (-g) P u)
          * (-2 * arenaObs M (arenaKick (idxFreeU hA u) P)) = _
        rw [arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
          (by rw [add_sub_cancel_left, abs_of_nonneg (dnn hu.1)]
              linarith [dsmall u hu.1 (hu.2.trans h1)]), one_mul]
    rw [hcongr, intervalIntegral.integral_const_mul,
      show ∀ I : ℝ, -c₃ * (-2 * I) = -2 * -c₃ * I from fun I => by ring]
    exact hclock t h0 h1
  have hclosed : ∀ s t, tb ≤ s → s ≤ t → t ≤ tc →
      |stampShift hHs hGd hKc hhd hcd hh3 hch3 hw hcw (stopStart e P) t
        - stampShift hHs hGd hKc hhd hcd hh3 hch3 hw hcw (stopStart e P) s| ≤ 0 :=
      fun s t hs hst ht => by
    rw [S, S]
    have hsub := intervalIntegral.integral_interval_sub_left (μ := volume)
      (cI.intervalIntegrable 0 t) (cI.intervalIntegrable 0 s)
    have hz : (∫ u in s..t,
          arcWindow (4 / 25) (1 / 10) (1 / 24) (4 / 25 + freeShift hA G (-g) P u)
            * (-2 * arenaObs M (arenaKick (idxFreeU hA u) P))) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => by
        rw [Set.uIcc_of_le hst] at hu
        have h1 := dbig u (hs.trans hu.1)
        have h2 := dcap u (hab.trans (hs.trans hu.1)) (hu.2.trans ht)
        show arcWindow (4 / 25) (1 / 10) (1 / 24) (4 / 25 + freeShift hA G (-g) P u)
          * (-2 * arenaObs M (arenaKick (idxFreeU hA u) P)) = 0
        rw [arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
          (by rw [add_sub_cancel_left, abs_of_nonneg (by linarith)]; linarith)
          (by rw [add_sub_cancel_left, abs_of_nonneg (by linarith)]; linarith), zero_mul]]
      exact intervalIntegral.integral_zero
    rw [hz] at hsub
    have : (∫ u in (0 : ℝ)..t,
          arcWindow (4 / 25) (1 / 10) (1 / 24) (4 / 25 + freeShift hA G (-g) P u)
            * (-2 * arenaObs M (arenaKick (idxFreeU hA u) P)))
        = ∫ u in (0 : ℝ)..s,
          arcWindow (4 / 25) (1 / 10) (1 / 24) (4 / 25 + freeShift hA G (-g) P u)
            * (-2 * arenaObs M (arenaKick (idxFreeU hA u) P)) := by linarith
    rw [this, sub_self, abs_zero]
  -- the start sets
  have hmono : MonotoneOn (fun u : ℝ => stepShift hHs hGd hhd hcd
      ((idxArenaEquiv e P,
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((4 / 25 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u)
      (Icc 0 tc) := fun a _ b _ hab' => by
    show stepShift hHs hGd hhd hcd _ a ≤ stepShift hHs hGd hhd hcd _ b
    rw [E, E]
    exact dmono hab'
  obtain ⟨τ, bd, hτ1, hbd0, hbd2, hz1⟩ := exists_mem_stampArrivalStarts_of_level
    hHs hGd hKc hhd hcd hh3 hch3 hw hcw
    ((idxArenaEquiv e P,
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
      ((((4 / 25 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (r₀ := 4 / 25) (sb := 9 / 50) ⟨by norm_num, by norm_num⟩ rfl
    hta (hab.trans hbc) hmono
    (by rw [E]; linarith [dsmall ta hta le_rfl]) (by norm_num) (by norm_num)
    (by rw [E]; exact dbig tc hbc)
    (by rw [E]; linarith [dcap tc (hab.trans hbc) le_rfl])
  have hv3 : 2 * |hh3.deriv_periodic.lift (stopStart e P).2.2| < v := by
    show 2 * |hh3.deriv_periodic.lift (0 : AddCircle (1 : ℝ))| < v
    rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hc₃]
    exact hv
  have ha3 : (stopStart e P).2.1
      ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (1 / 12 - 1 / 1000 : ℝ) (1 / 12 + 1 / 1000) :=
    ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨_,
    (isOpen_stampArrivalStarts hHs hGd hKc hhd hcd hh3 hch3 hw hcw τ bd _).inter
      (isOpen_stampReadingStarts hHs hGd hKc hhd hcd hh3 hch3 hw hcw
        (stopStart e P) tc (1 / 1000) v (1 / 12) (1 / 1000)),
    ⟨hz1, mem_stampReadingStarts_self hHs hGd hKc hhd hcd hh3 hch3 hw hcw _ _ (by norm_num)
      hv3 ha3⟩, fun z hz t ht1 ht2 => ?_⟩
  exact stamp_arrival_reading hHs hGd hKc hhd hcd hh3 hch3 hw hcw hWb
    (z₀ := stopStart e P) (z := z) (R := R) (A := Amp) (δ := δ) (η := 1 / 1000) (cl := 0)
    (v := v) (a := 1 / 12) (ζ := 1 / 1000) (t₁ := ta) (t₂ := tc) (τ := τ) (b := bd)
    (ta := ta) (tb := tb) (tc := tc)
    hR hAmp hδ (by norm_num) hτ1 hbd0 hbd2 hta hab hbc hopen hclosed hz.1 hz.2
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) t ht1 ht2

end Generic

end CSD.RecordLayer

end
