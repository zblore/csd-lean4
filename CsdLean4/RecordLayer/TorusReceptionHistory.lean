/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusMeetingHistory
public import CsdLean4.RecordLayer.UnifiedTorusMovingFamily
public import CsdLean4.RecordLayer.TorusRemoteRecordSpeed
public import CsdLean4.RecordLayer.TriangleBackReaction

/-!
# The history of the pointer that reads a messenger's reception by a clock

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (one arena for the limiting speed, off the fibre where the profiles vanish),
towards #298 and #446. No new assumption.

`torus_family_count` and `torus_family_moving_count` prove the tick count of the pointer that
reads the family's messenger at a resting clock and at a moving clock, on the fibre where the
pointers' profiles vanish. Inside their proofs the pointer's displacement is a swing while the
messenger is away and nearly constant while it is at the clock. Here those two facts are the
conclusions, as `RecordLayer/UnifiedTorusMeetingHistory.lean` and
`RecordLayer/TorusFamilyMeetingHistory.lean` do for two clocks that meet. A count off that
fibre is obtained by perturbing the history (`fibre_pointer_robust_count`), which the counts
themselves do not allow.

* ★★ `torus_moving_gate_history` — a messenger and a second carrier in a moving box: the
  displacement is within `δ₀ + 2|z| ε t_a` of `A (1 − cos R t)` up to `t_a` and changes by at
  most `2|z| ε (t_c − t_b)` inside `[t_b, t_c]`;
* ★★ `torus_moving_clock_history` — the same for a messenger and a flat moving device;
* ★★★ `torus_family_moving_history` — **the family's messenger `j` and the family's moving
  clock: there are a rate `R` between `4/5` and `4/5 + 10⁻⁶/k` of `16/Q` and an amplitude `A`
  between `19/100` and `1/4` such that the displacement is within `41/1000` of
  `A (1 − cos R t)` up to `T − T/(D k)` and changes by at most `1/1000` inside
  `[T − T/(W k), T + T/(W k)]`;**
* ★★★ `torus_family_rest_history` — **the family's messenger `j` and a resting clock of rate
  `50/Q`: the displacement is within `77/1000` of `(1/4)(1 − cos((50/Q) t))` up to
  `T − T/(5900 k)` and changes by at most `1/1000` inside `[T − T/(46000 k), T + T/(46000 k)]`;**
* ★★ `rest_pointer_robust_reading` — a pointer with that history, off the fibre and from a
  turned ray, has at every reading time within `T/(46000 k)` of `T` a tick count whose
  reading is within `24 Q` of `4 T`.

## Exact scope

* **The estimates of the two count theorems, read before the count is taken.** Nothing new is
  estimated.
* **The resting clock's slack is small.** The swing's error is `77/1000` against the `1/12`
  that a pointer started at `1/12` allows; `rest_pointer_robust_reading` takes a start within
  `1/1000` of `1/12` and a drift of at most `1/1000` over the run.
* **Displacements along the uncoupled orbit of a product ray** in the three history
  statements; no flow, no count.

References: `specs/BACKLOG.md` #447; `RecordLayer/UnifiedTorusMeetingHistory.lean`
(`coincShift_gate_history`); `RecordLayer/UnifiedTorusMovingGate.lean`
(`torus_moving_gate_reading`); `RecordLayer/UnifiedTorusMovingClock.lean`
(`torus_moving_clock_reading`); `RecordLayer/UnifiedTorusMovingFamily.lean`
(`torus_family_moving_count`); `RecordLayer/UnifiedTorusRestFamily.lean`
(`torus_family_count`); `RecordLayer/TorusRemoteRecordSpeed.lean` (`torus_family_aimed_obs`);
`RecordLayer/UnifiedTorusPinnedClock.lean` (`tickClock_swing`);
`RecordLayer/TriangleBackReaction.lean` (`fibre_pointer_robust_count`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### A messenger and a second carrier in a moving box -/

section Gate

variable {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}
  (τ : κ → ι → ZMod L) {C₀ : Matrix κ κ ℂ} {Y : Matrix κ κ ℂ}

/-- ★★ **The history of the pointer that reads a messenger at a carrier in a moving box.** With
the hypotheses of `torus_moving_gate_reading` on the two carriers: up to `t_a` the displacement
is within `δ₀ + 2|z| ε t_a` of `A (1 − cos R t)`, and between flow times of `[t_b, t_c]` it
changes by at most `2|z| ε (t_c − t_b)`. -/
theorem torus_moving_gate_history (h : IsCliffordFamily α β) {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀)
    (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) (hC : C₀.IsHermitian)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j)
    (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ) {wk : ι → ℝ} (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j)
    (hp : (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
      (unitAmpD L J μ (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    (q : GenArena κ) (z : ℝ)
    {w δ : ι → ℝ} {y : ℝ → ι → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hγ : ∀ i, Real.cos (δ i) < 1)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi)
    {R A δ₀ ε εc ta tb tc : ℝ} (hε0 : 0 ≤ ε)
    (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ i)) tc + εc ≤ ε) (hta : 0 ≤ ta)
    (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hclock : ∀ t, 0 ≤ t → t ≤ ta →
      |-2 * z * (∫ s in (0 : ℝ)..t, arenaObs Y (arenaKick (idxFreeU hC s) q))
          - A * (1 - Real.cos (R * t))| ≤ δ₀)
    (hbox : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (y s) δ, arenaObs (siteSel τ k) (arenaKick (idxFreeU hC s) q) ≤ εc)
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s - y s i) < Real.cos (w i + 2 * δ i))
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i,
      Real.cos (w i - 2 * δ i)
        ≤ Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s - y s i)) :
    (∀ t, 0 ≤ t → t ≤ ta →
        |coincShift (latticeDiracHam_isHermitian (L := L) h J μ) hC
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
              (fun k k' => ¬ torusNear L w k k') Y) z (Projectivization.mk ℂ _ hp) q t
            - A * (1 - Real.cos (R * t))| ≤ δ₀ + 2 * |z| * ε * ta)
      ∧ ∀ s t, tb ≤ s → s ≤ t → t ≤ tc →
        |coincShift (latticeDiracHam_isHermitian (L := L) h J μ) hC
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
              (fun k k' => ¬ torusNear L w k k') Y) z (Projectivization.mk ℂ _ hp) q t
          - coincShift (latticeDiracHam_isHermitian (L := L) h J μ) hC
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
              (fun k k' => ¬ torusNear L w k k') Y) z (Projectivization.mk ℂ _ hp) q s|
          ≤ 2 * |z| * ε * (tc - tb) := by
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
  refine coincShift_gate_history (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
    (fun k k' => ¬ torusNear L w k k') (latticeDiracHam_isHermitian (L := L) h J μ) hC hY
    (Projectivization.mk ℂ _ hp) q z hε0 hclock
    (fun s hs0 hs => by
      obtain ⟨i, hi⟩ := hapart s hs0 hs
      have h1 := torusGate_le (S := S) τ
        (x := fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s) (y := y s) (hδ i) (hw0 i)
        (hwπ i) hi
        (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
          (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q)
      rw [← coincProj_not_not (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
        (torusNear L w)] at h1
      linarith [hmess s hs0 (hs.trans (hab.trans hbc)), hbox s hs0 (hs.trans (hab.trans hbc))])
    (fun s hbs hs => by
      have hs0 : 0 ≤ s := (hta.trans hab).trans hbs
      have h1 := torusGate_not_le (S := S) τ
        (x := fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s) (y := y s) hδ hw hwπ'
        (hnear s hbs hs)
        (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
          (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q)
      linarith [hmess s hs0 hs, hbox s hs0 hs])

end Gate

/-! ### A messenger and a flat moving device -/

section Device

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★★ **The history of the pointer that reads a messenger at a moving clock.** A flat
messenger packet and the flat device as in `torus_moving_clock_reading`. The displacement of
the pointer of the gate "not within `w` on every axis" times the device's level swap, along
the uncoupled orbit of the two packets, is within `δ₀ + 2|z| ε t_a` of `A (1 − cos R t)` up to
`t_a`, with `R` the splitting of the device's levels and `A = −2z · (alignment)/R`, and changes
by at most `2|z| ε (t_c − t_b)` inside `[t_b, t_c]`. -/
theorem torus_moving_clock_history (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) {Jd μ₀ μ₁ : ℝ}
    (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁)
    (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ)
    {wk : ι → ℝ} (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j)
    (hp : (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
      (unitAmpD L J μ (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    (lod : ι → ℤ) {Nd : ι → ℕ} (hNd : ∀ j, 0 < Nd j) (hNdL : ∀ j, Nd j < L) (kd : ι → ℝ)
    {wd : ι → ℝ} (hwd0 : ∀ j, 0 ≤ wd j)
    (hwd : ∀ m ∈ boxWindowD lod Nd, ∀ j, |angleZD L m j - kd j| ≤ wd j) {wsum : ℝ}
    (hwsum : ∀ m ∈ boxWindowD lod Nd, ∑ i, |angleZD L m i - kd i| ≤ wsum)
    (x₀ : ι → ZMod L) (hR : 0 < latticeED Jd μ₁ kd - latticeED Jd μ₀ kd) (z : ℝ)
    {w δ' δd : ι → ℝ} {c : ℝ → ι → ℝ} (hδd : ∀ i, 0 ≤ δd i)
    (hγd : ∀ i, Real.cos (δd i) < 1) (hδ' : ∀ i, δd i ≤ δ' i)
    (hγ : ∀ i, Real.cos (δ' i) < 1) (hw : ∀ i, 2 * δ' i ≤ w i)
    (hwπ : ∀ i, w i + 2 * δ' i ≤ Real.pi)
    {δ₀ ε ta tb tc : ℝ} (hε0 : 0 ≤ ε)
    (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ' i)) tc
      + (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2 ≤ ε)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hδ₀ : |z| * (flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
      * (4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * wsum)) * ta ^ 2 ≤ δ₀)
    (hlev0 : ∀ s, 0 ≤ s → s ≤ tc → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jd μ₀ kd i * s - c s i))
    (hlev1 : ∀ s, 0 ≤ s → s ≤ tc → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jd μ₁ kd i * s - c s i))
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s
          - (c s i + 2 * Real.pi * (x₀ i).val / L))
        < Real.cos (w i + 2 * δ' i))
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i, Real.cos (w i - 2 * δ' i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s
          - (c s i + 2 * Real.pi * (x₀ i).val / L))) :
    (∀ t, 0 ≤ t → t ≤ ta →
        |coincShift (latticeDiracHam_isHermitian (L := L) h J μ)
              (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁)
              (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
                (shiftedDeviceSiteD (S := S) x₀)
                (fun k k' => ¬ torusNear L w k k') (levelSwap ((ι → ZMod L) × S))) z
              (Projectivization.mk ℂ _ hp)
              (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0)) t
            - -2 * z * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
                / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
              * (1 - Real.cos ((latticeED Jd μ₁ kd - latticeED Jd μ₀ kd) * t))|
          ≤ δ₀ + 2 * |z| * ε * ta)
      ∧ ∀ s t, tb ≤ s → s ≤ t → t ≤ tc →
        |coincShift (latticeDiracHam_isHermitian (L := L) h J μ)
              (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁)
              (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
                (shiftedDeviceSiteD (S := S) x₀)
                (fun k k' => ¬ torusNear L w k k') (levelSwap ((ι → ZMod L) × S))) z
              (Projectivization.mk ℂ _ hp)
              (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0)) t
            - coincShift (latticeDiracHam_isHermitian (L := L) h J μ)
              (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁)
              (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
                (shiftedDeviceSiteD (S := S) x₀)
                (fun k k' => ¬ torusNear L w k k') (levelSwap ((ι → ZMod L) × S))) z
              (Projectivization.mk ℂ _ hp)
              (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0)) s|
          ≤ 2 * |z| * ε * (tc - tb) := by
  have h1 : 0 < μ₁ := lt_of_lt_of_le h0 h01
  obtain ⟨-, hA0, -⟩ := flatCoherenceD_zero_eq (L := L) h he hn (J := Jd) h0 h1 lod hNd hNdL
  have hπ : ∀ i, δ' i ≤ Real.pi := fun i => by linarith [hδd i, hδ' i, hw i, hwπ i]
  have hδ'0 : ∀ i, 0 ≤ δ' i := fun i => (hδd i).trans (hδ' i)
  have hE0 : 0 ≤ |z| * (flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
      * (4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * wsum)) := by
    have hws : 0 ≤ wsum := by
      obtain ⟨m, hm⟩ : (boxWindowD lod Nd).Nonempty :=
        Finset.card_pos.1 (by exact_mod_cast card_boxWindowD_pos lod hNd)
      exact (Finset.sum_nonneg fun i _ => abs_nonneg _).trans (hwsum m hm)
    have h3 : 0 ≤ 4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    exact mul_nonneg (abs_nonneg _) (mul_nonneg hA0.le (mul_nonneg h3 hws))
  refine torus_moving_gate_history (shiftedDeviceSiteD (S := S) x₀) h he hn hμ
    (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁)
    (fun s' q => abs_arenaObs_siteSel_mul_levelSwap_le
      (fun p : (ι → ZMod L) × S => p.1 + x₀) s' q)
    lo hN hNL k₀ hwk0 hwk hp _ z hδ'0 hγ hw hwπ
    (y := fun s i => c s i + 2 * Real.pi * (x₀ i).val / L)
    (εc := (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2)
    hε0 hε hta hab hbc
    (fun t ht0 hta' => ?_) (fun s hs0 hs => ?_) hapart hnear
  · refine (flatDevice_swing (L := L) h he hn h0 h01 lod hNd hNdL kd hwsum hR.ne' _ ht0).trans
      ((mul_le_mul_of_nonneg_left ?_ hE0).trans hδ₀)
    exact pow_le_pow_left₀ ht0 hta' 2
  · rw [sum_arenaObs_siteSel_shiftedDeviceSiteD]
    have hb := one_sub_sum_arenaObs_torusArcBox_flatDevice_le (L := L) h he hn h0 h1 lod hNd
      hNdL kd hwd0 hwd hδd hγd hδ' hπ hs0 (hlev0 s hs0 hs) (hlev1 s hs0 hs)
    have m0 := flatTailD_mono (L := L) (J := Jd) h0 Nd hwd0 hγd hs
    have m1 := flatTailD_mono (L := L) (J := Jd) h1 Nd hwd0 hγd hs
    linarith

end Device

/-! ### The family's messenger at a moving clock -/

section Moving

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 4000000 in
/-- ★★★ **The history of the pointer that reads the family's messenger at a moving clock.** The
messenger `j` of the family and the family's moving clock started at `Q k · c`,
`famRelV j · τ = c`, under the hypotheses of `torus_family_moving_count`; `T = τ Q k`. Along
the uncoupled orbit of the two packets, the displacement of the pointer of strength
`16/(10 Q)` on the gate "not within `π/(20000 k)` on every axis" times the clock's level swap
is within `41/1000` of `A (1 − cos R t)` up to `T − T/(D k)`, with `R` between `4/5` and
`4/5 + 10⁻⁶/k` of `16/Q` and `19/100 ≤ A ≤ 1/4`, and changes by at most `1/1000` inside
`[T − T/(W k), T + T/(W k)]`. -/
theorem torus_family_moving_history {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, famRelV j l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) :
    ∃ R A : ℝ, 0 < R ∧ 4 / 5 * (16 / (Q : ℝ)) ≤ R
      ∧ R ≤ (4 / 5 + 1 / (10 ^ 6 * (k : ℝ))) * (16 / (Q : ℝ))
      ∧ 19 / 100 ≤ A ∧ A ≤ 1 / 4
      ∧ (∀ t, 0 ≤ t → t ≤ (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (D * k) →
          |coincShift (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
              (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
                (famMovMu k + 16 / (Q : ℝ)))
              (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
                (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
                (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
                (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
              (-(16 / (10 * (Q : ℝ))))
              (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL)) t
              - A * (1 - Real.cos (R * t))| ≤ 41 / 1000)
      ∧ ∀ s t, (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ s → s ≤ t →
          t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k) →
          |coincShift (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
              (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
                (famMovMu k + 16 / (Q : ℝ)))
              (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
                (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
                (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
                (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
              (-(16 / (10 * (Q : ℝ))))
              (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL)) t
              - coincShift (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
              (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
                (famMovMu k + 16 / (Q : ℝ)))
              (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
                (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
                (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
                (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
              (-(16 / (10 * (Q : ℝ))))
              (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL)) s| ≤ 1 / 1000 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have hL0 : (L : ℝ) ≠ 0 := by rw [hLr]; positivity
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hτ0r : (0 : ℝ) < τ := by exact_mod_cast hτ0
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hDk : (0 : ℝ) < D * k := by positivity
  have hWr : (1000 : ℝ) ≤ W := by exact_mod_cast hW
  have hDWr : (D : ℝ) ≤ W := by exact_mod_cast hDW
  have hWk : (1000 : ℝ) ≤ W * k := by nlinarith
  set T : ℝ := (τ : ℝ) * Q * k with hT
  have hT0 : 0 < T := by positivity
  have hμ := famMovMu_pos hk
  have hμlo := one_div_le_famMovMu hk
  -- the rest splitting and the profile
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hΔQ : 16 / (Q : ℝ) * Q = 16 := by field_simp
  have hΔμ : 16 / (Q : ℝ) ≤ 1 / (10 ^ 12 * (k : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hQ0 (by positivity)]
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith
  have hΔ : 16 / (Q : ℝ) ≤ famMovMu k / (10 ^ 9 * k) := by
    have h1 : 1 / (10 ^ 12 * (k : ℝ) ^ 2) = 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) := by
      field_simp
      ring
    have h2 : 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) ≤ famMovMu k / (10 ^ 9 * k) :=
      div_le_div_of_nonneg_right hμlo (by positivity)
    linarith
  have hΔμ9 : 16 / (Q : ℝ) / famMovMu k ≤ 1 / 10 ^ 9 := by
    rw [div_le_iff₀ hμ]
    have : famMovMu k / (10 ^ 9 * k) ≤ famMovMu k / 10 ^ 9 :=
      div_le_div_of_nonneg_left hμ.le (by norm_num) (by nlinarith)
    have e : 1 / 10 ^ 9 * famMovMu k = famMovMu k / 10 ^ 9 := by ring
    linarith
  have hg0 : (0 : ℝ) < 16 / (10 * (Q : ℝ)) := by positivity
  have hgΔ : 16 / (10 * (Q : ℝ)) = 16 / (Q : ℝ) / 10 := by
    field_simp
  obtain ⟨hRlo, hRhi⟩ := famMovRate_mem hk hΔ0 hΔ
  have hR : 0 < latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0)
      - latticeED 2 (famMovMu k) (famMom k 0) := by linarith
  have hd6 : 1 / (10 ^ 6 * (k : ℝ)) ≤ 1 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hR81 : latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0)
      - latticeED 2 (famMovMu k) (famMom k 0) ≤ 81 / 100 * (16 / (Q : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hd6 hΔ0.le
    nlinarith
  -- the lattice spacing in angle
  have hx0 : 0 < 2 * Real.pi / (L : ℝ) := by rw [hLr]; positivity
  have hxQ : 2 * Real.pi / (L : ℝ) * (Q * k) = Real.pi / 32768 := by
    rw [hLr]
    field_simp
    ring
  have hxs' : ∀ s : ℝ, 2 * Real.pi / (L : ℝ) * s = Real.pi / 32768 * (s / (Q * k)) :=
    fun s => by
      rw [← hxQ]
      field_simp
  have hK : (10 : ℝ) ^ 40 * (k : ℝ) ^ 9 ≤ Q * k := by
    have := mul_le_mul_of_nonneg_right hQr hk0.le
    linarith [show (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 * k = 10 ^ 40 * (k : ℝ) ^ 9 by ring]
  have hx9 : 2 * Real.pi / (L : ℝ) * (k : ℝ) ^ 9 ≤ 1 / 10 ^ 44 := by
    have h1 : 2 * Real.pi / (L : ℝ) * (10 ^ 40 * (k : ℝ) ^ 9)
        ≤ 2 * Real.pi / (L : ℝ) * (Q * k) := mul_le_mul_of_nonneg_left hK hx0.le
    rw [hxQ] at h1
    have h2 : Real.pi / 32768 ≤ 1 / 10 ^ 4 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    nlinarith
  -- cosines and widths
  have hδ1 : Real.pi / (120000 * k) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hδ1' : Real.pi / (60000 * k) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hγd : Real.cos (Real.pi / (120000 * k)) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / (120000 * k))
      (by rw [abs_of_pos (by positivity)]; exact hδ1)
    have h2 : 0 < (Real.pi / (120000 * k)) ^ 2 / 4 := by positivity
    linarith
  have hγ : Real.cos (Real.pi / (60000 * k)) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / (60000 * k))
      (by rw [abs_of_pos (by positivity)]; exact hδ1')
    have h2 : 0 < (Real.pi / (60000 * k)) ^ 2 / 4 := by positivity
    linarith
  have hδ'd : Real.pi / (120000 * k) ≤ Real.pi / (60000 * k) :=
    div_le_div_of_nonneg_left hπ0.le (by positivity) (by nlinarith)
  have hw2 : 2 * (Real.pi / (60000 * k)) ≤ Real.pi / (20000 * k) := by
    have e : 2 * (Real.pi / (60000 * k)) = Real.pi / (20000 * k) * (2 / 3) := by
      field_simp
      ring
    rw [e]
    have : 0 < Real.pi / (20000 * k) := by positivity
    linarith
  have hwπ : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)) ≤ Real.pi := by
    have a1 : Real.pi / (20000 * k) ≤ Real.pi / 20000 :=
      div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
    have a2 : Real.pi / (60000 * k) ≤ Real.pi / 60000 :=
      div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
    linarith
  have hwπ' : Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k)) ≤ Real.pi := by
    have : 0 ≤ Real.pi / (60000 * k) := by positivity
    linarith
  -- the windows
  have hwk := abs_angleZD_window_le (L := L) (fastLo Q j) (famMom k j)
    (fun l => famMom_eq_angle hk hQ1 hL j l) (famN k)
  have hwd := abs_angleZD_window_le (L := L) (fastLo Q 0) (famMom k 0)
    (fun l => famMom_eq_angle hk hQ1 hL 0 l) (famDevN k)
  -- the alignment
  obtain ⟨hAlo, hAhi⟩ := flatAlignD_mem (L := L) cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) hμ
    (by linarith : famMovMu k ≤ famMovMu k + 16 / (Q : ℝ))
    (fastLo Q 0) (Nw := fun _ : Fin 3 => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
  have hA99 : 99 / 100 ≤ flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (famMovMu k)
      (famMovMu k + 16 / (Q : ℝ)) chartSpinor (fastLo Q 0) (fun _ : Fin 3 => famDevN k) := by
    refine le_trans ?_ hAlo
    rw [add_sub_cancel_left]
    have h4 : 0 ≤ 16 / (Q : ℝ) / famMovMu k := by positivity
    nlinarith
  -- the relative velocity and the site
  have hcosval : ∀ (θ : ℝ) (i : Fin 3),
      Real.cos (θ - 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
        = Real.cos (θ - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L) :=
    fun θ i => cos_sub_intCast_val _ θ
  have hrel : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
        - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
      = (groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (famMovMu k) (famMom k 0) i
            - famRelV j i) * (Real.pi / 32768 * (s / (Q * k)))
        + famRelV j i * (Real.pi / 32768 * (s / (Q * k) - τ)) := fun s i => by
    have e1a : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = Real.pi / 32768 * (cv i : ℝ) := by
      rw [hLr]
      push_cast
      field_simp
      ring
    have e1 : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = famRelV j i * (Real.pi / 32768 * τ) := by
      rw [e1a, ← hcv i]
      ring
    rw [e1]
    linear_combination (groupVelD 2 (famMu k) (famMom k j) i
      - groupVelD 2 (famMovMu k) (famMom k 0) i) * hxs' s
  have hsplit : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
          + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
      = 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
        - 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L := fun s i => by ring
  -- the times
  have hTD0 : T / (W * k) ≤ T / (D * k) :=
    div_le_div_of_nonneg_left hT0.le hDk (by nlinarith)
  have hTDT : T / (D * k) ≤ T := div_le_self hT0.le (by nlinarith)
  have hta0 : (0 : ℝ) ≤ T - T / (D * k) := by linarith
  have hTle : T ≤ 6144 * (Q * k) := by
    rw [hT]
    have := mul_le_mul_of_nonneg_right hτr hQk.le
    linarith [show (τ : ℝ) * Q * k = τ * (Q * k) by ring]
  have hTW : T / (W * k) ≤ T / 1000 := div_le_div_of_nonneg_left hT0.le (by norm_num) hWk
  have htc7 : T + T / (W * k) ≤ 7000 * Q * k := by
    have : (7000 : ℝ) * Q * k = 7000 * (Q * k) := by ring
    linarith
  have hTDk0 : (0 : ℝ) ≤ T / (D * k) := by positivity
  have hTWk0 : (0 : ℝ) ≤ T / (W * k) := by positivity
  -- the clock's drift error
  have hεta : 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k)) * (T - T / (D * k)) ≤ 40 / 1000 := by
    have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k)) * T = 64 / 10 ^ 7 * τ := by
      rw [hT]
      field_simp
      ring
    have h1 : 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k)) * (T - T / (D * k))
        ≤ 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k)) * T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hεta0 : 0 ≤ 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k)) * (T - T / (D * k)) := by
    positivity
  have hAl : 6 / 25 ≤ -2 * -(16 / (10 * (Q : ℝ)))
      * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (famMovMu k)
        (famMovMu k + 16 / (Q : ℝ)) chartSpinor (fastLo Q 0) (fun _ : Fin 3 => famDevN k)
      / (latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0)
        - latticeED 2 (famMovMu k) (famMom k 0)) := by
    rw [le_div_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_left hA99 hΔ0.le
    nlinarith
  have hAu : -2 * -(16 / (10 * (Q : ℝ)))
      * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (famMovMu k)
        (famMovMu k + 16 / (Q : ℝ)) chartSpinor (fastLo Q 0) (fun _ : Fin 3 => famDevN k)
      / (latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0)
        - latticeED 2 (famMovMu k) (famMom k 0)) ≤ 1 / 4 := by
    rw [div_le_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_left hAhi hΔ0.le
    nlinarith
  obtain ⟨hS, hC⟩ := torus_moving_clock_history cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := famMu k) (famMu_pos hk) (Jd := 2)
    (μ₀ := famMovMu k) (μ₁ := famMovMu k + 16 / (Q : ℝ)) hμ (by linarith)
    (fastLo Q j) (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL)
    (famMom k j) (wk := fun _ => ((famN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (famPacket_ne_zero hk hQ hL j)
    (fastLo Q 0) (Nd := fun _ => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
    (famMom k 0) (wd := fun _ => ((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwd
    (wsum := 3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
    (fun m hm => by
      rw [Fin.sum_univ_three]
      linarith [hwd m hm 0, hwd m hm 1, hwd m hm 2])
    (famMovSite L Q k cv) hR
    (-(16 / (10 * (Q : ℝ))))
    (w := fun _ => Real.pi / (20000 * k)) (δ' := fun _ => Real.pi / (60000 * k))
    (δd := fun _ => Real.pi / (120000 * k))
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => hδ'd) (fun _ => hγ)
    (fun _ => hw2) (fun _ => hwπ)
    (δ₀ := 1 / 1000) (ε := 2 / (10 ^ 6 * k)) (ta := T - T / (D * k))
    (tb := T - T / (W * k)) (tc := T + T / (W * k))
    (by positivity)
    (by
      have a1 := flatTailD_fam_le hk hQ hL (by positivity) htc7
      have a2 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k) hμlo (by positivity) htc7
      have a3 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k + 16 / (Q : ℝ))
        (by linarith) (by positivity) htc7
      have e : (2 : ℝ) / (10 ^ 6 * k) = 1 / (10 ^ 6 * k) + 1 / (10 ^ 6 * k) := by ring
      rw [e]
      linarith)
    hta0 (by linarith) (by
      have : 0 ≤ T / (W * k) := by positivity
      linarith)
    (by
      rw [abs_neg, abs_of_pos hg0, add_sub_cancel_left]
      have hμ2 : 1 ≤ 10 ^ 6 * (k : ℝ) ^ 2 * famMovMu k ^ 2 := by
        have h1 : 1 ≤ 1000 * (k : ℝ) * famMovMu k := by
          have := mul_le_mul_of_nonneg_left hμlo (by positivity : (0 : ℝ) ≤ 1000 * k)
          have e : 1000 * (k : ℝ) * (1 / (1000 * k)) = 1 := by field_simp
          linarith
        nlinarith
      have h1 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / famMovMu k ^ 2
          ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2) := by
        rw [div_le_iff₀ (pow_pos hμ 2)]
        calc 4 * 2 ^ 2 * (16 / (Q : ℝ)) = 16 * (16 / (Q : ℝ)) * 1 := by ring
          _ ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2 * famMovMu k ^ 2) :=
              mul_le_mul_of_nonneg_left hμ2 (by positivity)
          _ = 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2) * famMovMu k ^ 2 := by ring
      have hn : ((famDevN k : ℕ) : ℝ) = 10 ^ 20 * (k : ℝ) ^ 3 := by
        unfold famDevN
        push_cast
        ring
      have h2 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / famMovMu k ^ 2
            * (3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
          ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2)
            * (3 * (10 ^ 20 * (k : ℝ) ^ 3 * (2 * Real.pi / L))) := by
        rw [hn]
        exact mul_le_mul h1 le_rfl (by positivity) (by positivity)
      have h3 := mul_le_mul hAhi h2 (by positivity) zero_le_one
      have h4 : (T - T / (D * k)) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hta0 (by linarith) 2
      have h5 := mul_le_mul (mul_le_mul_of_nonneg_left h3 hg0.le) h4 (sq_nonneg _)
        (by positivity)
      refine h5.trans ?_
      have h6 : 16 / (10 * (Q : ℝ)) * (1 * (16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2)
            * (3 * (10 ^ 20 * (k : ℝ) ^ 3 * (2 * Real.pi / L))))) * T ^ 2
          = 16 / 10 * 16 * 16 * 10 ^ 6 * 3 * 10 ^ 20 * (τ : ℝ) ^ 2
            * (2 * Real.pi / L * (k : ℝ) ^ 7) := by
        rw [hT]
        field_simp
      rw [h6]
      have h7 : 2 * Real.pi / L * (k : ℝ) ^ 7 ≤ 1 / 10 ^ 44 := by
        have : (k : ℝ) ^ 7 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hk1 (by norm_num)
        nlinarith
      have h8 : (τ : ℝ) ^ 2 ≤ 6144 ^ 2 := pow_le_pow_left₀ hτ0r.le hτr 2
      have h9 := mul_le_mul h8 h7 (by positivity) (by positivity)
      nlinarith)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => by
      have hd := abs_groupVelD_levels_sub_le hμ
        (by linarith : famMovMu k ≤ famMovMu k + 16 / (Q : ℝ)) 2 (famMom k 0) i
      rw [abs_two, add_sub_cancel_left] at hd
      have hd' : |groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0) i
          - groupVelD 2 (famMovMu k) (famMom k 0) i| ≤ 4 / (10 ^ 9 * k) := by
        refine hd.trans ?_
        rw [div_le_iff₀ hμ]
        have : 4 / (10 ^ 9 * k) * famMovMu k = 4 * (famMovMu k / (10 ^ 9 * k)) := by ring
        linarith
      have hxs1 : 2 * Real.pi / (L : ℝ) * s ≤ 1 := by
        rw [hxs' s]
        have : s / ((Q : ℝ) * k) ≤ 7000 := by
          rw [div_le_iff₀ hQk]
          linarith
        nlinarith
      have hxs0 : 0 ≤ 2 * Real.pi / (L : ℝ) * s := mul_nonneg hx0.le hs0
      show Real.cos (Real.pi / (60000 * k) - Real.pi / (120000 * k))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0) i * s
          - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s)
      rw [← Real.cos_abs (2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ))
          (famMom k 0) i * s - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by
        have : 0 ≤ Real.pi / (120000 * k) := by positivity
        have : Real.pi / (60000 * k) ≤ Real.pi / 60000 :=
          div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
        linarith) ?_
      rw [show 2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0) i * s
            - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
          = 2 * Real.pi / L * s * (groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0) i
            - groupVelD 2 (famMovMu k) (famMom k 0) i) by ring, abs_mul, abs_of_nonneg hxs0]
      have h9 := mul_le_mul hxs1 hd' (abs_nonneg _) zero_le_one
      have h10 : (1 : ℝ) * (4 / (10 ^ 9 * k)) ≤ Real.pi / (60000 * k) - Real.pi / (120000 * k) := by
        have e : Real.pi / (60000 * k) - Real.pi / (120000 * k) = Real.pi / 120000 / k := by
          field_simp
          ring
        have e2 : (1 : ℝ) * (4 / (10 ^ 9 * k)) = 4 / 10 ^ 9 / k := by
          field_simp
        rw [e, e2]
        exact div_le_div_of_nonneg_right (by linarith) hk0.le
      linarith)
    (fun s hs0 hs => ⟨i₀, by
      have hy0 : 0 ≤ s / ((Q : ℝ) * k) := div_nonneg hs0 hQk.le
      have hy : s / ((Q : ℝ) * k) ≤ τ - τ / (D * k) := by
        rw [div_le_iff₀ hQk]
        have e : ((τ : ℝ) - τ / (D * k)) * (Q * k) = T - T / (D * k) := by
          rw [hT]
          ring
        linarith
      obtain ⟨h1, h2⟩ := fam_apart_bound hk1 (fam_rel_le hk j i₀) (hcv i₀) hτ0r hτr
        hci hD1r hap hy0 hy
      show Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i₀ * s
          - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i₀ * s
            + 2 * Real.pi * ((famMovSite L Q k cv i₀).val : ℝ) / L))
        < Real.cos (Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)))
      rw [hsplit, hcosval, hrel s i₀, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (famMom k j) i₀ - groupVelD 2 (famMovMu k) (famMom k 0) i₀
            - famRelV j i₀) * (Real.pi / 32768 * (s / (Q * k)))
          + famRelV j i₀ * (Real.pi / 32768 * (s / (Q * k) - τ)))]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) h2 h1⟩)
    (fun s hbs hs i => by
      have hy : |s / ((Q : ℝ) * k) - τ| ≤ τ / (W * k) := by
        have e : s / ((Q : ℝ) * k) - τ = (s - T) / (Q * k) := by
          rw [hT]
          field_simp
        have e2 : (τ : ℝ) / (W * k) * (Q * k) = T / (W * k) := by
          rw [hT]
          ring
        rw [e, abs_div, abs_of_pos hQk, div_le_iff₀ hQk, e2, abs_le]
        constructor <;> linarith
      have h1 := fam_near_bound hk1 (fam_rel_le hk j i) (hcv i) hτ0r hWr (hsn i) hy
      show Real.cos (Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k)))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
          - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
            + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L))
      rw [hsplit, hcosval, hrel s i, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (famMovMu k) (famMom k 0) i
            - famRelV j i) * (Real.pi / 32768 * (s / (Q * k)))
          + famRelV j i * (Real.pi / 32768 * (s / (Q * k) - τ)))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hwπ' h1)
  refine ⟨_, _, hR, hRlo, hRhi, le_trans (by norm_num) hAl, hAu,
    fun t ht0 hta' => ?_, fun s t hs hst ht => ?_⟩
  · have h1 := hS t ht0 hta'
    rw [abs_neg, abs_of_pos hg0] at h1
    linarith
  · have h1 := hC s t hs hst ht
    rw [abs_neg, abs_of_pos hg0] at h1
    have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k))
          * (T + T / (W * k) - (T - T / (W * k)))
        = 128 / 10 ^ 7 * τ / (W * (k : ℝ)) := by
      rw [hT]
      field_simp
      ring
    have h2 : 128 / 10 ^ 7 * (τ : ℝ) / (W * (k : ℝ)) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

end Moving

/-! ### The family's messenger at a resting clock -/

section Rest

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 1600000 in
/-- ★★★ **The history of the pointer that reads the family's messenger at a resting clock.** The
messenger `j` of the family and the two-level clock of rate `50/Q` at the site `sv Q k`,
`3 sv = 4 τ n̂_j`, `τ ≤ 6144`, one axis `i₀` with `τ n̂_{j,i₀} ≥ 12288`; `T = τ Q k`. Along the
uncoupled orbit of the two, the displacement of the pointer of strength `50/(8 Q)` on the gate
"not within `π/(20000 k)` on every axis" times the clock's `Y` is within `77/1000` of
`(1/4)(1 − cos((50/Q) t))` up to `T − T/(5900 k)`, and changes by at most `1/1000` inside
`[T − T/(46000 k), T + T/(46000 k)]`. -/
theorem torus_family_rest_history {Q k τ : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (sv : Fin 3 → ℕ)
    (hsv : ∀ l, 3 * sv l = 4 * τ * isoDir j l) (hτ : τ ≤ 6144) (i₀ : Fin 3)
    (hi₀ : 12288 ≤ τ * isoDir j i₀) :
    (∀ t, 0 ≤ t → t ≤ (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (5900 * k) →
        |coincShift (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
            (tickClockH_isHermitian (50 / (Q : ℝ)))
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k sv)
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            (-(50 / (8 * (Q : ℝ))))
            (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
            (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero) t
          - 1 / 4 * (1 - Real.cos (50 / (Q : ℝ) * t))| ≤ 77 / 1000)
      ∧ ∀ s t, (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (46000 * k) ≤ s → s ≤ t →
        t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (46000 * k) →
        |coincShift (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
            (tickClockH_isHermitian (50 / (Q : ℝ)))
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k sv)
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            (-(50 / (8 * (Q : ℝ))))
            (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
            (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero) t
          - coincShift (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
            (tickClockH_isHermitian (50 / (Q : ℝ)))
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k sv)
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            (-(50 / (8 * (Q : ℝ))))
            (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
            (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero) s| ≤ 1 / 1000 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
  have hR : (0 : ℝ) < 50 / (Q : ℝ) := by positivity
  have hg0 : (0 : ℝ) < 50 / (8 * (Q : ℝ)) := by positivity
  set T : ℝ := (τ : ℝ) * Q * k with hT
  have hT0 : 0 ≤ T := by positivity
  have hT5 : T / (5900 * k) ≤ T := div_le_self hT0 (by nlinarith)
  have hT4 : 0 ≤ T / (46000 * k) := by positivity
  have hT45 : T / (46000 * k) ≤ T / (5900 * k) :=
    div_le_div_of_nonneg_left hT0 (by positivity) (by nlinarith)
  obtain ⟨hlo, hhi⟩ := torus_family_aimed_obs hk hQ hL j sv hsv hτ i₀ hi₀
    (tickClockH_isHermitian (50 / (Q : ℝ)))
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
  obtain ⟨hS, hC⟩ := coincShift_gate_history
    (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (fun _ : Fin 2 => famSite L Q k sv)
    (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
    (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
    (tickClockH_isHermitian (50 / (Q : ℝ)))
    (fun s' q => abs_arenaObs_siteSel_const_mul_le (famSite L Q k sv) norm_tickClockY_le_one
      s' q)
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero) (-(50 / (8 * (Q : ℝ))))
    (R := 50 / (Q : ℝ)) (A := 1 / 4) (δ₀ := 0) (ε := 1 / (10 ^ 6 * (k : ℝ)))
    (ta := T - T / (5900 * k)) (tb := T - T / (46000 * k)) (tc := T + T / (46000 * k))
    (by positivity)
    (fun t _ _ => by
      rw [tickClock_swing hR.ne']
      have e : -2 * -(50 / (8 * (Q : ℝ))) / (50 / (Q : ℝ)) = 1 / 4 := by
        field_simp
        ring
      rw [e, sub_self, abs_zero])
    (fun s h0 h1 => by
      rw [coincProj_not_not]
      exact hlo s h0 h1)
    (fun s h0 h1 => by
      have a1 := arenaObs_coincProj_add_not
        (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : Fin 2 => famSite L Q k sv) (torusNear L (fun _ => Real.pi / (20000 * k)))
        (prodRay (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
            (famMu k)) s) (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j)))
          (arenaKick (idxFreeU (tickClockH_isHermitian (50 / (Q : ℝ))) s)
            (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)))
      have a2 := hhi s h0 h1
      linarith)
  refine ⟨fun t ht0 hta' => ?_, fun s t hs hst ht => ?_⟩
  · have h1 := hS t ht0 hta'
    rw [abs_neg, abs_of_pos hg0] at h1
    have e : 2 * (50 / (8 * (Q : ℝ))) * (1 / (10 ^ 6 * (k : ℝ))) * T = 25 / (2 * 10 ^ 6) * τ := by
      rw [hT]
      field_simp
      ring
    have h2 : 2 * (50 / (8 * (Q : ℝ))) * (1 / (10 ^ 6 * (k : ℝ))) * (T - T / (5900 * k))
        ≤ 2 * (50 / (8 * (Q : ℝ))) * (1 / (10 ^ 6 * (k : ℝ))) * T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · have h1 := hC s t hs hst ht
    rw [abs_neg, abs_of_pos hg0] at h1
    have e : 2 * (50 / (8 * (Q : ℝ))) * (1 / (10 ^ 6 * (k : ℝ)))
          * (T + T / (46000 * k) - (T - T / (46000 * k)))
        = 25 / (10 ^ 6 * 46000) * τ / (k : ℝ) := by
      rw [hT]
      field_simp
      ring
    have h2 : 25 / (10 ^ 6 * 46000) * (τ : ℝ) / (k : ℝ) ≤ 1 / 1000 := by
      rw [div_le_iff₀ hk0]
      nlinarith
    linarith

end Rest

/-! ### A resting clock's pointer off the fibre -/

section Robust

variable {ν : Type*} [Fintype ν] [DecidableEq ν] [Nonempty ν] {H H' : Matrix ν ν ℂ}

set_option maxHeartbeats 800000 in
/-- ★★ **A resting clock's pointer off the fibre where the profiles vanish.** A pointer whose
angle is `pshift (freeShift G z′ (V P) t)` along the free orbit of `H′` from the ray `P` turned
by `V`, started at `1/12 + η`. If along the free orbit of `H` from `P`, with the strength
`50/(8 Q)`, its displacement has the history of `torus_family_rest_history` for a reception at
`T = τ Q k`, `τ ≤ 6144`, the drift rate is at most `lam` with `lam (T + T/(46000 k)) ≤ 1/1000`,
and `|η| ≤ 1/1000`: then at every reading time within `T/(46000 k)` of `T` the pointer has a
count whose reading is within `24 Q` of `4 T`. -/
theorem rest_pointer_robust_reading (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (G : Matrix ν ν ℂ) (P : GenArena ν) (V : Matrix.unitaryGroup ν ℂ) {X : Type*}
    {π : X → KTorus} {γ : ℝ → X} {θ : KTorus} {Q k τ z' η lam : ℝ}
    (hQ : 0 < Q) (hk : 1 ≤ k) (hτ : 0 < τ) (hτ6 : τ ≤ 6144)
    (hπ : ∀ t, π (γ t) = pshift (freeShift hH' G z' (arenaKick V P) t) θ)
    (hθ1 : θ.1 = ((1 / 12 + η : ℝ) : AddCircle (1 : ℝ))) (hG : ‖G‖ ≤ 1)
    (hS : ∀ t, 0 ≤ t → t ≤ τ * Q * k - τ * Q * k / (5900 * k) →
      |freeShift hH G (-(50 / (8 * Q))) P t - 1 / 4 * (1 - Real.cos (50 / Q * t))| ≤ 77 / 1000)
    (hC : ∀ s t, τ * Q * k - τ * Q * k / (46000 * k) ≤ s → s ≤ t →
      t ≤ τ * Q * k + τ * Q * k / (46000 * k) →
      |freeShift hH G (-(50 / (8 * Q))) P t - freeShift hH G (-(50 / (8 * Q))) P s|
        ≤ 1 / 1000)
    (hlam : 4 * |z'| * ‖G‖ * (τ * Q * k + τ * Q * k / (46000 * k)) * ‖H' - H‖
      + 2 * |z' - -(50 / (8 * Q))| * ‖G‖ + 4 * (50 / (8 * Q)) * ‖G‖ * ‖V.val - 1‖ ≤ lam)
    (hη : |η| ≤ 1 / 1000) (hlamT : lam * (τ * Q * k + τ * Q * k / (46000 * k)) ≤ 1 / 1000)
    {t : ℝ} (ht : |t - τ * Q * k| ≤ τ * Q * k / (46000 * k)) :
    ∃ N : ℕ, IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ t N
      ∧ |restReading Q N - 4 * (τ * Q * k)| ≤ 24 * Q := by
  have hk0 : 0 < k := by linarith
  have hπ0 := Real.pi_pos
  have hπ4 := Real.pi_lt_d2
  set T : ℝ := τ * Q * k with hT
  have hT0 : 0 < T := by positivity
  have e5 : T / (5900 * k) = τ * Q / 5900 := by
    rw [hT]
    field_simp
  have e4 : T / (46000 * k) = τ * Q / 46000 := by
    rw [hT]
    field_simp
  have hτQ0 : 0 < τ * Q := by positivity
  have hτQ : τ * Q ≤ 6144 * Q := mul_le_mul_of_nonneg_right hτ6 hQ.le
  have hτQk : τ * Q ≤ T := by
    rw [hT]
    have : τ * Q * 1 ≤ τ * Q * k := mul_le_mul_of_nonneg_left hk hτQ0.le
    linarith
  have hlam0 : 0 ≤ lam := le_trans (by positivity) hlam
  have htc0 : 0 < T + T / (46000 * k) := by
    rw [e4]
    linarith
  have wt := abs_le.1 ht
  obtain ⟨N, hN, hb⟩ := fibre_pointer_robust_count hH hH' G P V (π := π) (γ := γ) (θ := θ)
    (g := 50 / (8 * Q)) (z' := z') (η := η) (R := 50 / Q) (A := 1 / 4) (δ := 77 / 1000)
    (c₀ := 1 / 1000) (lam := lam) (ta := T - T / (5900 * k)) (tb := T - T / (46000 * k))
    (tc := T + T / (46000 * k)) hπ hθ1 (by positivity) (by norm_num) (by norm_num)
    (by positivity) hG
    (by rw [e5]; linarith) (by rw [e5, e4]; linarith) (by rw [e4]; linarith) hS hC hlam
    (by have := abs_nonneg η; linarith) (by have := abs_nonneg η; linarith)
    (by have := abs_nonneg η; linarith)
    (by
      have : lam * (T + T / (46000 * k) - (T - T / (46000 * k)))
          ≤ lam * (T + T / (46000 * k)) :=
        mul_le_mul_of_nonneg_left (by rw [e4]; linarith) hlam0
      linarith)
    t (by linarith [wt.1]) (by linarith [wt.2])
  refine ⟨N, hN, ?_⟩
  -- the count as a time
  have hd : T - T / (46000 * k) - (T - T / (5900 * k)) = τ * Q * (401 / 2714000) := by
    rw [e5, e4]
    ring
  rw [hd] at hb
  have hdQ : τ * Q * (401 / 2714000) ≤ Q * (908 / 1000) := by nlinarith
  have hd0 : 0 ≤ τ * Q * (401 / 2714000) := by positivity
  have hld : lam * (τ * Q * (401 / 2714000)) ≤ 1 / 1000 := by
    have h1 : τ * Q * (401 / 2714000) ≤ T + T / (46000 * k) := by
      rw [e4]
      linarith
    exact (mul_le_mul_of_nonneg_left h1 hlam0).trans hlamT
  have eg : 3 * (2 * (50 / (8 * Q)) + lam) * (τ * Q * (401 / 2714000))
      = 75 / 2 * τ * (401 / 2714000) + 3 * (lam * (τ * Q * (401 / 2714000))) := by
    field_simp
    ring
  rw [eg] at hb
  have hτb : 75 / 2 * τ * (401 / 2714000) ≤ 3405 / 100 := by nlinarith
  have hB : 2 * Real.pi * (75 / 2 * τ * (401 / 2714000)
      + 3 * (lam * (τ * Q * (401 / 2714000))) + 7 / 2) ≤ 2 * 3.15 * (3756 / 100) := by
    have h1 : 75 / 2 * τ * (401 / 2714000) + 3 * (lam * (τ * Q * (401 / 2714000))) + 7 / 2
        ≤ 3756 / 100 := by linarith
    have h0 : 0 ≤ 75 / 2 * τ * (401 / 2714000) + 3 * (lam * (τ * Q * (401 / 2714000)))
        + 7 / 2 := by
      have : 0 ≤ lam * (τ * Q * (401 / 2714000)) := mul_nonneg hlam0 hd0
      positivity
    nlinarith
  have hb2 := hb.trans hB
  have eX : (N : ℝ) * (2 * Real.pi) - 50 / Q * (T - T / (5900 * k))
      = 50 / Q * ((N : ℝ) * (2 * Real.pi / (50 / Q)) - (T - T / (5900 * k))) := by
    field_simp
  rw [eX, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 50 / Q)] at hb2
  have hb3 : |(N : ℝ) * (2 * Real.pi / (50 / Q)) - (T - T / (5900 * k))|
      ≤ Q * (4733 / 1000) := by
    have h1 : 50 / Q * |(N : ℝ) * (2 * Real.pi / (50 / Q)) - (T - T / (5900 * k))|
        ≤ 50 / Q * (Q * (4733 / 1000)) := by
      have e : 50 / Q * (Q * (4733 / 1000)) = 50 * (4733 / 1000) := by field_simp
      rw [e]
      refine hb2.trans ?_
      norm_num
    exact le_of_mul_le_mul_left h1 (by positivity)
  rw [e5] at hb3
  have h5 : τ * Q / 5900 ≤ Q * (1042 / 1000) := by nlinarith
  have h50 : 0 ≤ τ * Q / 5900 := by positivity
  have a := abs_le.1 hb3
  unfold restReading
  rw [abs_le]
  constructor <;> linarith [a.1, a.2]

end Robust

end CSD.RecordLayer

end
