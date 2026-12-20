/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusClockMeeting
public import CsdLean4.RecordLayer.UnifiedTorusOneArena

/-!
# The history of a gated pointer, as a statement

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447 (RS2, step (a); work package 4). No
new assumption.

`coincFlow_gated_reading`, `torus_two_box_gate_reading` and `torus_clock_meeting_reading` prove
the count of a gated pointer. Inside their proofs the pointer's displacement is a swing while
the gate is open and nearly constant while it is closed. Here those two facts are the
conclusions, for the same hypotheses. A count off the fibre where the profiles vanish is
obtained by perturbing them, which the counts themselves do not allow.

* ★★ `coincShift_gate_history` — from the weights inside and outside the relation: the
  displacement is within `δ₀ + 2|z| ε t_a` of `A (1 − cos R t)` up to `t_a`, and changes by at
  most `2|z| ε (t_c − t_b)` inside `[t_b, t_c]`;
* ★★ `torus_two_box_gate_history` — the same for two carriers in moving boxes on the torus;
* ★★★ `torus_clock_meeting_history` — the same for two flat devices from their predicted
  angles, with `A = −2z · (alignment)/R` and `R` the splitting of the second device's levels.

## Exact scope

* **The hypotheses of the three count theorems, without those on the pointer's start**; nothing
  new is estimated.
* **Displacements along the uncoupled orbit of a product ray** (`coincShift`); no flow, no
  count, no fibre other than the one where the profiles vanish.

References: `specs/BACKLOG.md` #447; `RecordLayer/UnifiedGatedReading.lean`
(`coincFlow_gated_reading`, `abs_coincShift_sub_le`); `RecordLayer/UnifiedCoincidenceFlow.lean`
(`coincShift_gateOp_add_not`); `RecordLayer/UnifiedTorusClockMeeting.lean`
(`torus_two_box_gate_reading`, `torus_clock_meeting_reading`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

section General

variable {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]
  [DecidableEq S] (σ : ι → S) (τ : κ → S) (r : S → S → Prop) [DecidableRel r]
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {Y : Matrix κ κ ℂ}

/-- ★★ **The history of a gated pointer.** With the hypotheses of `coincFlow_gated_reading` on
the two carriers: up to `t_a` the displacement is within `δ₀ + 2|z| ε t_a` of
`A (1 − cos R t)`, and between flow times of `[t_b, t_c]` it changes by at most
`2|z| ε (t_c − t_b)`. -/
theorem coincShift_gate_history (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (p : GenArena ι) (q : GenArena κ) (z : ℝ) {R A δ₀ ε ta tb tc : ℝ} (hε : 0 ≤ ε)
    (hclock : ∀ t, 0 ≤ t → t ≤ ta →
      |-2 * z * (∫ s in (0 : ℝ)..t, arenaObs Y (arenaKick (idxFreeU hC s) q))
          - A * (1 - Real.cos (R * t))| ≤ δ₀)
    (hopen : ∀ s, 0 ≤ s → s ≤ ta →
      arenaObs (coincProj σ τ fun x y => ¬ r x y)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hclosed : ∀ s, tb ≤ s → s ≤ tc →
      arenaObs (coincProj σ τ r)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε) :
    (∀ t, 0 ≤ t → t ≤ ta →
        |coincShift hA hC (gateOp σ τ r Y) z p q t - A * (1 - Real.cos (R * t))|
          ≤ δ₀ + 2 * |z| * ε * ta)
      ∧ ∀ s t, tb ≤ s → s ≤ t → t ≤ tc →
        |coincShift hA hC (gateOp σ τ r Y) z p q t - coincShift hA hC (gateOp σ τ r Y) z p q s|
          ≤ 2 * |z| * ε * (tc - tb) := by
  constructor
  · intro t ht0 htta
    have e := coincShift_gateOp_add_not σ τ r hA hC Y z p q t
    have hnot := abs_coincShift_sub_le hA hC (gateOp σ τ (fun x y => ¬ r x y) Y) z p q
      (ε := ε) ht0 (fun u hu0 hut =>
        (abs_arenaObs_gateOp_prodRay_le σ τ (fun x y => ¬ r x y) hY _ _).trans
          (hopen u hu0 (hut.trans htta)))
    have h0 : coincShift hA hC (gateOp σ τ (fun x y => ¬ r x y) Y) z p q 0 = 0 := by
      rw [coincShift, intervalIntegral.integral_same, mul_zero]
    rw [h0, sub_zero, sub_zero] at hnot
    have hcl := hclock t ht0 htta
    have hmono : 2 * |z| * ε * t ≤ 2 * |z| * ε * ta :=
      mul_le_mul_of_nonneg_left htta (by positivity)
    rw [abs_le] at hnot hcl ⊢
    constructor <;> linarith [hnot.1, hnot.2, hcl.1, hcl.2]
  · intro s t hbs hst htc
    have h := abs_coincShift_sub_le hA hC (gateOp σ τ r Y) z p q (ε := ε) hst
      (fun u hsu hut => (abs_arenaObs_gateOp_prodRay_le σ τ r hY _ _).trans
        (hclosed u (hbs.trans hsu) (hut.trans htc)))
    have hmono : 2 * |z| * ε * (t - s) ≤ 2 * |z| * ε * (tc - tb) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

end General

section TwoBoxes

variable {ι ν κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L]
  (σ : ν → ι → ZMod L) (τ : κ → ι → ZMod L) {A₀ : Matrix ν ν ℂ} {C₀ : Matrix κ κ ℂ}
  {Y : Matrix κ κ ℂ}

/-- ★★ **The history of the gated pointer of two carriers in moving boxes.** With the
hypotheses of `torus_two_box_gate_reading` on the carriers, the displacement of the pointer of
the gate "not within `w` on every axis" times `Y` is a swing up to `t_a` and nearly constant
inside `[t_b, t_c]`. -/
theorem torus_two_box_gate_history (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (p : GenArena ν) (q : GenArena κ) (z : ℝ)
    {w δ : ι → ℝ} {x y : ℝ → ι → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi)
    {R A δ₀ ε εp εc ta tb tc : ℝ} (hε0 : 0 ≤ ε) (hε : εp + εc ≤ ε) (hta : 0 ≤ ta)
    (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hclock : ∀ t, 0 ≤ t → t ≤ ta →
      |-2 * z * (∫ s in (0 : ℝ)..t, arenaObs Y (arenaKick (idxFreeU hC s) q))
          - A * (1 - Real.cos (R * t))| ≤ δ₀)
    (hboxp : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (x s) δ, arenaObs (siteSel σ k) (arenaKick (idxFreeU hA s) p) ≤ εp)
    (hbox : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (y s) δ, arenaObs (siteSel τ k) (arenaKick (idxFreeU hC s) q) ≤ εc)
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (x s i - y s i) < Real.cos (w i + 2 * δ i))
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i,
      Real.cos (w i - 2 * δ i) ≤ Real.cos (x s i - y s i)) :
    (∀ t, 0 ≤ t → t ≤ ta →
        |coincShift hA hC (gateOp σ τ (fun k k' => ¬ torusNear L w k k') Y) z p q t
            - A * (1 - Real.cos (R * t))| ≤ δ₀ + 2 * |z| * ε * ta)
      ∧ ∀ s t, tb ≤ s → s ≤ t → t ≤ tc →
        |coincShift hA hC (gateOp σ τ (fun k k' => ¬ torusNear L w k k') Y) z p q t
            - coincShift hA hC (gateOp σ τ (fun k k' => ¬ torusNear L w k k') Y) z p q s|
          ≤ 2 * |z| * ε * (tc - tb) := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hδ i, hw i]
  have hwπ' : ∀ i, w i ≤ Real.pi := fun i => by linarith [hδ i, hwπ i]
  refine coincShift_gate_history σ τ (fun k k' => ¬ torusNear L w k k') hA hC hY p q z hε0
    hclock
    (fun s hs0 hs => by
      obtain ⟨i, hi⟩ := hapart s hs0 hs
      have h1 := arenaObs_coincProj_prodRay_le_of_disjoint σ τ (torusNear L w)
        (torusArcBox L (x s) δ) (torusArcBox L (y s) δ)
        (fun _ hk _ hk' => not_torusNear_of_mem_torusArcBox (hδ i) (hw0 i) (hwπ i) hi hk hk')
        (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)
      rw [← coincProj_not_not σ τ (r := torusNear L w)] at h1
      linarith [hboxp s hs0 (hs.trans (hab.trans hbc)), hbox s hs0 (hs.trans (hab.trans hbc))])
    (fun s hbs hs => by
      have hs0 : 0 ≤ s := (hta.trans hab).trans hbs
      have h1 := arenaObs_coincProj_prodRay_le_of_disjoint σ τ
        (fun k k' => ¬ torusNear L w k k')
        (torusArcBox L (x s) δ) (torusArcBox L (y s) δ)
        (fun _ hk _ hk' hn =>
          hn (torusNear_of_mem_torusArcBox hδ hw hwπ' (hnear s hbs hs) hk hk'))
        (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)
      linarith [hboxp s hs0 hs, hbox s hs0 hs])

end TwoBoxes

section Meeting

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★★★ **The history of the pointer that reads a clock at its meeting with another.** Two
flat devices as in `torus_clock_meeting_reading`. The displacement of the pointer of
the gate "the two devices are not within `w` on every axis" times the second device's level
swap, along the uncoupled orbit of the two packets, is within `δ₀ + 2|z| ε t_a` of
`A (1 − cos R t)` up to `t_a`, with `R` the splitting of the second device's levels and
`A = −2z · (alignment)/R`, and changes by at most `2|z| ε (t_c − t_b)` inside `[t_b, t_c]`. -/
theorem torus_clock_meeting_history (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {Jp ν₀ ν₁ : ℝ} (hp0 : 0 < ν₀)
    (hp01 : ν₀ ≤ ν₁) {Jd μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁)
    (lop : ι → ℤ) {Np : ι → ℕ} (hNp : ∀ j, 0 < Np j) (hNpL : ∀ j, Np j < L) (kp : ι → ℝ)
    {wp : ι → ℝ} (hwp0 : ∀ j, 0 ≤ wp j)
    (hwp : ∀ m ∈ boxWindowD lop Np, ∀ j, |angleZD L m j - kp j| ≤ wp j)
    (lod : ι → ℤ) {Nd : ι → ℕ} (hNd : ∀ j, 0 < Nd j) (hNdL : ∀ j, Nd j < L) (kd : ι → ℝ)
    {wd : ι → ℝ} (hwd0 : ∀ j, 0 ≤ wd j)
    (hwd : ∀ m ∈ boxWindowD lod Nd, ∀ j, |angleZD L m j - kd j| ≤ wd j) {wsum : ℝ}
    (hwsum : ∀ m ∈ boxWindowD lod Nd, ∑ i, |angleZD L m i - kd i| ≤ wsum)
    (x₀ : ι → ZMod L) (hR : 0 < latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
    (z : ℝ)
    {w δ' δd : ι → ℝ} {c₁ c : ℝ → ι → ℝ} (hδd : ∀ i, 0 ≤ δd i)
    (hγd : ∀ i, Real.cos (δd i) < 1) (hδ' : ∀ i, δd i ≤ δ' i)
    (hw : ∀ i, 2 * δ' i ≤ w i) (hwπ : ∀ i, w i + 2 * δ' i ≤ Real.pi)
    {δ₀ ε ta tb tc : ℝ} (hε0 : 0 ≤ ε)
    (hε : (flatTailD L Jp ν₀ Np wp (fun i => Real.cos (δd i)) tc
        + flatTailD L Jp ν₁ Np wp (fun i => Real.cos (δd i)) tc) / 2
      + (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2 ≤ ε)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hδ₀ : |z| * (flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
      * (4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * wsum)) * ta ^ 2 ≤ δ₀)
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
      ≤ Real.cos (c₁ s i - (c s i + 2 * Real.pi * (x₀ i).val / L))) :
    (∀ t, 0 ≤ t → t ≤ ta →
        |coincShift (deviceHamD_isHermitian (L := L) h Jp ν₀ ν₁)
              (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁)
              (gateOp (deviceSiteD (ι := ι) (S := S) (L := L))
                (shiftedDeviceSiteD (S := S) x₀)
                (fun k k' => ¬ torusNear L w k k') (levelSwap ((ι → ZMod L) × S))) z
              (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jp) h he hn
                hp0 (lt_of_lt_of_le hp0 hp01) lop hNp hNpL 0))
              (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0)) t
            - -2 * z * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
                / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
              * (1 - Real.cos ((latticeED Jd μ₁ kd - latticeED Jd μ₀ kd) * t))|
          ≤ δ₀ + 2 * |z| * ε * ta)
      ∧ ∀ s t, tb ≤ s → s ≤ t → t ≤ tc →
        |coincShift (deviceHamD_isHermitian (L := L) h Jp ν₀ ν₁)
              (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁)
              (gateOp (deviceSiteD (ι := ι) (S := S) (L := L))
                (shiftedDeviceSiteD (S := S) x₀)
                (fun k k' => ¬ torusNear L w k k') (levelSwap ((ι → ZMod L) × S))) z
              (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jp) h he hn
                hp0 (lt_of_lt_of_le hp0 hp01) lop hNp hNpL 0))
              (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0)) t
            - coincShift (deviceHamD_isHermitian (L := L) h Jp ν₀ ν₁)
              (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁)
              (gateOp (deviceSiteD (ι := ι) (S := S) (L := L))
                (shiftedDeviceSiteD (S := S) x₀)
                (fun k k' => ¬ torusNear L w k k') (levelSwap ((ι → ZMod L) × S))) z
              (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jp) h he hn
                hp0 (lt_of_lt_of_le hp0 hp01) lop hNp hNpL 0))
              (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0)) s|
          ≤ 2 * |z| * ε * (tc - tb) := by
  have h1 : 0 < μ₁ := lt_of_lt_of_le h0 h01
  have hp1 : 0 < ν₁ := lt_of_lt_of_le hp0 hp01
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
  refine torus_two_box_gate_history (deviceSiteD (ι := ι) (S := S) (L := L))
    (shiftedDeviceSiteD (S := S) x₀)
    (deviceHamD_isHermitian (L := L) h Jp ν₀ ν₁)
    (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁)
    (fun s' q => abs_arenaObs_siteSel_mul_levelSwap_le
      (fun p : (ι → ZMod L) × S => p.1 + x₀) s' q)
    _ _ z hδ'0 hw hwπ
    (x := c₁) (y := fun s i => c s i + 2 * Real.pi * (x₀ i).val / L)
    (εp := (flatTailD L Jp ν₀ Np wp (fun i => Real.cos (δd i)) tc
        + flatTailD L Jp ν₁ Np wp (fun i => Real.cos (δd i)) tc) / 2)
    (εc := (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2)
    hε0 hε hta hab hbc
    (fun t ht0 hta' => ?_) (fun s hs0 hs => ?_) (fun s hs0 hs => ?_) hapart hnear
  · refine (flatDevice_swing (L := L) h he hn h0 h01 lod hNd hNdL kd hwsum hR.ne' _ ht0).trans
      ((mul_le_mul_of_nonneg_left ?_ hE0).trans hδ₀)
    exact pow_le_pow_left₀ ht0 hta' 2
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
