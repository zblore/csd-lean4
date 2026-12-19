/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusMovingClock

/-!
# Two clocks that meet: a gate that compares two moving carriers

**Category:** 7-SigmaLayer (the record layer). BACKLOG #446 (towards #298; the cone route, the
meeting of two clocks as a fact of the flow). No new assumption beyond UA-12 and UA-18.

`torus_moving_gate_reading` (UD-325) and `torus_moving_clock_reading` (UD-328) read the arrival
of a messenger, a one-level packet of the lattice field, at a clock. Here the first carrier is
any carrier with a site map that keeps its weight in a moving box, and in particular a second
clock. The gate is "the two carriers are not within `w` on every axis" times the second
carrier's level swap, so the pointer counts the second clock's swings until the two clocks are
near each other.

* ★★★ `torus_two_box_gate_reading` — **the reading for two carriers in moving boxes.** If the
  first carrier keeps all but `ε_p` of its weight in the box about `x s` and the second all but
  `ε_c` in the box about `y s`, the centres are apart by more than `w i + 2δ i` on some axis up
  to `t_a` and within `w i − 2δ i` on every axis on `[t_b, t_c]`, then at every flow time of
  `[t_b, t_c]` the pointer has a tick count `N` with
  `|2π N − R t_a| ≤ 2π (6|z| (t_b − t_a) + 7/2)`;
* ★★★ `torus_clock_meeting_reading` — **two flat devices of the lattice field.** The first
  device at the origin and the second at `x₀`, each keeping both levels' predicted angles near
  its box's centre; the count is of the second device's swings, at the splitting `R` of its
  levels, up to the flow time `t_a` at which the two boxes cease to be apart.

## Exact scope

* **No values.** The conditions on the centres, the tails and the bands are hypotheses.
* **The gate compares the two carriers' sites and reads the second carrier's level swap.** The
  first carrier's levels are not read by this pointer.
* **The reading is of `t_a`**, the last flow time at which the boxes are apart, not of the
  meeting. One pointer; the fibres where both profiles vanish; a product ray; flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #446, #444;
`specs/unified-record-spacetime-plan.md` (UA-12, UA-18, UD-325, UD-326, UD-327, UD-328);
`RecordLayer/UnifiedTorusMovingGate.lean` (`torus_moving_gate_reading`);
`RecordLayer/UnifiedTorusMovingClock.lean` (`torus_moving_clock_reading`,
`shiftedDeviceSiteD`); `RecordLayer/UnifiedGatedReading.lean` (`coincFlow_gated_reading`,
`arenaObs_coincProj_prodRay_le_of_disjoint`); `RecordLayer/UnifiedTorusDevice.lean`
(`one_sub_sum_arenaObs_torusArcBox_flatDevice_le`); `RecordLayer/UnifiedTorusDeviceSwing.lean`
(`flatDevice_swing`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

section TwoBoxes

variable {ι ν κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L] {a b : ℕ}
  (e₁ : ν ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f g : ℝ → ℝ}
  (σ : ν → ι → ZMod L) (τ : κ → ι → ZMod L) {A₀ : Matrix ν ν ℂ} {C₀ : Matrix κ κ ℂ}
  {G₁ : Matrix (ν × κ) (ν × κ) ℂ} {Y : Matrix κ κ ℂ}

/-- ★★★ **The reading for two carriers in moving boxes.** As `torus_moving_gate_reading`, with
the first carrier any carrier with a site map `σ` that keeps all but `ε_p` of its weight in the
box about `x s` at every flow time `s ≤ t_c`. -/
theorem torus_two_box_gate_reading (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian) (hYh : Y.IsHermitian) (hYs : ∀ i j, τ i ≠ τ j → Y i j = 0)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) (p : GenArena ν) (q : GenArena κ) {θ ψ : KTorus}
    (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    {w δ : ι → ℝ} {x y : ℝ → ι → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi)
    {R A δ₀ ε εp εc ta tb tc : ℝ} (hR : 0 < R) (hA' : 0 < A) (hδ₀ : 0 ≤ δ₀) (hε0 : 0 ≤ ε)
    (hε : εp + εc ≤ ε) (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hclock : ∀ t, 0 ≤ t → t ≤ ta →
      |-2 * hg.deriv_periodic.lift ψ.2
            * (∫ s in (0 : ℝ)..t, arenaObs Y (arenaKick (idxFreeU hC s) q))
          - A * (1 - Real.cos (R * t))| ≤ δ₀)
    (hboxp : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (x s) δ, arenaObs (siteSel σ k) (arenaKick (idxFreeU hA s) p) ≤ εp)
    (hbox : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (y s) δ, arenaObs (siteSel τ k) (arenaKick (idxFreeU hC s) q) ≤ εc)
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (x s i - y s i) < Real.cos (w i + 2 * δ i))
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i,
      Real.cos (w i - 2 * δ i) ≤ Real.cos (x s i - y s i))
    (hsmall : 2 * |hg.deriv_periodic.lift ψ.2| * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta < rep ψ.1)
    (h₂ : rep ψ.1 + (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta) ≤ 1 / 6)
    (h₃ : 1 / 3 < rep ψ.1 + 2 * A - (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta))
    (h₄ : rep ψ.1 + 2 * A + (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta) ≤ 5 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincFlow e₁ e₂ A₀ C₀ G₁
            (gateOp σ τ (fun k k' => ¬ torusNear L w k k') Y) hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - R * ta|
            ≤ 2 * Real.pi * (6 * |hg.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hδ i, hw i]
  have hwπ' : ∀ i, w i ≤ Real.pi := fun i => by linarith [hδ i, hwπ i]
  obtain ⟨-, Nb, -, -, -, -, -, hwin⟩ := coincFlow_gated_reading e₁ e₂
    σ τ (fun k k' => ¬ torusNear L w k k') hA hC hG₁ hYh hYs hY hf hg hc hcg
    p q hθ hψ (ε := ε) hR hA' hδ₀ hε0 hta hab hbc hclock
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
    hsmall h₁ h₂ h₃ h₄
  intro t hbt htc
  obtain ⟨N, hN', -, -, hbound⟩ := hwin t hbt htc
  exact ⟨N, hN', hbound⟩

end TwoBoxes

section Meeting

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} {a b : ℕ}
  (e₁ : ((ι → ZMod L) × S) × Fin 2 ≃ Fin (a + 1))
  (e₂ : ((ι → ZMod L) × S) × Fin 2 ≃ Fin (b + 1)) {f g : ℝ → ℝ}
  {G₁ : Matrix ((((ι → ZMod L) × S) × Fin 2) × (((ι → ZMod L) × S) × Fin 2))
    ((((ι → ZMod L) × S) × Fin 2) × (((ι → ZMod L) × S) × Fin 2)) ℂ}

/-- ★★★ **Two clocks that meet.** Two flat devices of the lattice Dirac field: the first with
rest energies `0 < ν₀ ≤ ν₁` and window about `k_p`, started at the origin; the second with
`0 < μ₀ ≤ μ₁` and window about `k_d`, placed at `x₀`; on a fibre where both profiles vanish and
the last pointer's profile has the derivative `z < 0`, the last pointer coupled to the gate "the
two devices are not within `w i` on every axis" times the second device's level swap. Suppose
that up to `t_c` both levels' predicted angles of the first device are within `δ' i − δ_d i` of
`c₁ s i` and those of the second within `δ' i − δ_d i` of `c s i`; that `c₁ s` is more than
`w i + 2δ' i` from `c s i + (2π/L) x₀ i` on some axis at every flow time up to `t_a`, and within
`w i − 2δ' i` of it on every axis on `[t_b, t_c]`. Then at every flow time of `[t_b, t_c]` the
pointer has a tick count `N` with `|2π N − R t_a| ≤ 2π (6|z| (t_b − t_a) + 7/2)`,
`R = E¹(k_d) − E⁰(k_d)` the splitting of the second device's levels. -/
theorem torus_clock_meeting_reading (h : IsCliffordFamily α β) {e₀ : S → ℂ}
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
    (hwd : ∀ m ∈ boxWindowD lod Nd, ∀ j, |angleZD L m j - kd j| ≤ wd j) {wsum : ℝ}
    (hwsum : ∀ m ∈ boxWindowD lod Nd, ∑ i, |angleZD L m i - kd i| ≤ wsum)
    (x₀ : ι → ZMod L) (hR : 0 < latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
    -- the fibre
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hz : hg.deriv_periodic.lift ψ.2 < 0)
    -- the boxes
    {w δ' δd : ι → ℝ} {c₁ c : ℝ → ι → ℝ} (hδd : ∀ i, 0 ≤ δd i)
    (hγd : ∀ i, Real.cos (δd i) < 1) (hδ' : ∀ i, δd i ≤ δ' i)
    (hw : ∀ i, 2 * δ' i ≤ w i) (hwπ : ∀ i, w i + 2 * δ' i ≤ Real.pi)
    {δ₀ ε ta tb tc : ℝ} (hε0 : 0 ≤ ε)
    (hε : (flatTailD L Jp ν₀ Np wp (fun i => Real.cos (δd i)) tc
        + flatTailD L Jp ν₁ Np wp (fun i => Real.cos (δd i)) tc) / 2
      + (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2 ≤ ε)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hδ₀ : |hg.deriv_periodic.lift ψ.2| * (flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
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
      ≤ Real.cos (c₁ s i - (c s i + 2 * Real.pi * (x₀ i).val / L)))
    (hsmall : 2 * |hg.deriv_periodic.lift ψ.2| * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta < rep ψ.1)
    (h₂ : rep ψ.1 + (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta) ≤ 1 / 6)
    (h₃ : 1 / 3 < rep ψ.1
      + 2 * (-2 * hg.deriv_periodic.lift ψ.2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
        / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd))
      - (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta))
    (h₄ : rep ψ.1
      + 2 * (-2 * hg.deriv_periodic.lift ψ.2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
        / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd))
      + (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta) ≤ 5 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincFlow e₁ e₂ (deviceHamD (L := L) α β Jp ν₀ ν₁)
            (deviceHamD (L := L) α β Jd μ₀ μ₁) G₁
            (gateOp (deviceSiteD (ι := ι) (S := S) (L := L))
              (shiftedDeviceSiteD (S := S) x₀)
              (fun k k' => ¬ torusNear L w k k') (levelSwap ((ι → ZMod L) × S)))
            hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay
                (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jp) h he hn
                  hp0 (lt_of_lt_of_le hp0 hp01) lop hNp hNpL 0))
                (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                  h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0))), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd) * ta|
            ≤ 2 * Real.pi * (6 * |hg.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
  have h1 : 0 < μ₁ := lt_of_lt_of_le h0 h01
  have hp1 : 0 < ν₁ := lt_of_lt_of_le hp0 hp01
  obtain ⟨-, hA0, -⟩ := flatCoherenceD_zero_eq (L := L) h he hn (J := Jd) h0 h1 lod hNd hNdL
  have hπ : ∀ i, δ' i ≤ Real.pi := fun i => by linarith [hδd i, hδ' i, hw i, hwπ i]
  have hδ'0 : ∀ i, 0 ≤ δ' i := fun i => (hδd i).trans (hδ' i)
  have hE0 : 0 ≤ |hg.deriv_periodic.lift ψ.2| * (flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
      * (4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * wsum)) := by
    have hws : 0 ≤ wsum := by
      obtain ⟨m, hm⟩ : (boxWindowD lod Nd).Nonempty :=
        Finset.card_pos.1 (by exact_mod_cast card_boxWindowD_pos lod hNd)
      exact (Finset.sum_nonneg fun i _ => abs_nonneg _).trans (hwsum m hm)
    have h3 : 0 ≤ 4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    exact mul_nonneg (abs_nonneg _) (mul_nonneg hA0.le (mul_nonneg h3 hws))
  have hδ₀0 : 0 ≤ δ₀ := (mul_nonneg hE0 (by positivity)).trans hδ₀
  have hA' : 0 < -2 * hg.deriv_periodic.lift ψ.2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
      / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd) :=
    div_pos (mul_pos (by linarith) hA0) hR
  refine torus_two_box_gate_reading e₁ e₂ (deviceSiteD (ι := ι) (S := S) (L := L))
    (shiftedDeviceSiteD (S := S) x₀)
    (deviceHamD_isHermitian (L := L) h Jp ν₀ ν₁)
    (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) hG₁ (levelSwap_isHermitian _)
    (fun i j hij => by
      have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
      simp [levelSwap, h1])
    (fun s' q => abs_arenaObs_siteSel_mul_levelSwap_le
      (fun p : (ι → ZMod L) × S => p.1 + x₀) s' q)
    hf hg hc hcg _ _ hθ hψ hδ'0 hw hwπ
    (x := c₁) (y := fun s i => c s i + 2 * Real.pi * (x₀ i).val / L)
    (εp := (flatTailD L Jp ν₀ Np wp (fun i => Real.cos (δd i)) tc
        + flatTailD L Jp ν₁ Np wp (fun i => Real.cos (δd i)) tc) / 2)
    (εc := (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2)
    hR hA' hδ₀0 hε0 hε hta hab hbc
    (fun t ht0 hta' => ?_) (fun s hs0 hs => ?_) (fun s hs0 hs => ?_) hapart hnear hsmall
    h₁ h₂ h₃ h₄
  · -- the swing
    refine (flatDevice_swing (L := L) h he hn h0 h01 lod hNd hNdL kd hwsum hR.ne' _ ht0).trans
      ((mul_le_mul_of_nonneg_left ?_ hE0).trans hδ₀)
    exact pow_le_pow_left₀ ht0 hta' 2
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

end Meeting

end CSD.RecordLayer
