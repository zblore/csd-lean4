/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusDeviceSwing

/-!
# A moving clock on the torus reads a messenger's arrival as a count

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, sixteenth brick: statement S2 of
[`specs/unified-m7-feasibility.md`](../../specs/unified-m7-feasibility.md) §5 (a moving
observer's count), obligations UO-17 and UO-29. `torus_moving_gate_reading` (UD-325) for the
flat device of UD-326 and UD-327. No new assumption beyond UA-12 and UA-18.

The messenger and the device both start as packets about the origin of their own carrier. To
put the device elsewhere its sites are relabelled: the index `((k, c), l)` of the device is
read as the site `k + x₀` of the torus. The lattice Dirac Hamiltonian does not depend on the
place, so this is the device started at `x₀`; the gate compares the messenger's site with the
relabelled one.

* `shiftedDeviceSiteD`, `siteSel_shiftedDeviceSiteD`, `image_sub_torusArcBox`,
  `sum_arenaObs_siteSel_shiftedDeviceSiteD` — the occupancy of a box about `c + (2π/L) x₀` by
  the relabelled device is the occupancy of the box about `c` by the device;
* ★★★ `torus_moving_clock_reading` — **a moving clock's count.** A flat messenger packet and
  the flat device at `x₀`, the last pointer coupled to the gate "not near" times the level
  swap. If both levels of the device stay within `δ' − δ_d` of the centre `c s` up to `t_c`,
  the messenger's predicted angle is more than `w + 2δ'` from `c s + (2π/L) x₀` on some axis
  up to `t_a` and within `w − 2δ'` on every axis on `[t_b, t_c]`, then at every flow time of
  `[t_b, t_c]` the pointer has a tick count `N` with
  `|2π N − R t_a| ≤ 2π (6|z| (t_b − t_a) + 7/2)`, where `R` is the splitting of the device's
  two levels at the centre of its window of momenta.

## Exact scope

* **No values.** The conditions on the angles, the smallness conditions and the four bands
  are hypotheses; no lattice, momenta and times are exhibited that meet them, so the theorem
  is not yet shown to apply to any run. The alignment `A₀` of the two levels enters the bands
  through `A = −2z A₀/R`, and no value or bound of it is given.
* **The rate is the splitting `R = E¹(k_d) − E⁰(k_d)` in flow time.** With
  `count_mul_rest_tick_sub_le` the count times a rest tick is `λ t_a` for `R = λ R₀`; that
  `λ` is `√(1 − |u|²)` for `R₀ = μ₁ − μ₀` is UD-238's within its errors and is not restated.
* **The device is placed by relabelling its sites**, which uses that the Hamiltonian is the
  same at every place; the device's vector is not translated.
* **The reading is of `t_a`**, the last flow time at which the boxes are apart, not of the
  meeting. One messenger, one clock, one pointer; the fibres where both profiles vanish; a
  product ray; flow times (UA-7). UO-17 and UO-29 are not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-12, UA-18, UO-17, UO-29, UD-238, UD-325, UD-326,
UD-327); `RecordLayer/UnifiedTorusMovingGate.lean` (`torus_moving_gate_reading`,
`count_mul_rest_tick_sub_le`); `RecordLayer/UnifiedTorusDevice.lean`
(`one_sub_sum_arenaObs_torusArcBox_flatDevice_le`); `RecordLayer/UnifiedTorusDeviceSwing.lean`
(`flatDevice_swing`, `flatAlignD`); `RecordLayer/UnifiedRingShift.lean` (`mem_ringArc_sub`, the
ring's form of the placing); `RecordLayer/UnifiedGatedReading.lean`
(`abs_arenaObs_siteSel_mul_levelSwap_le`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

section Shift

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L]

/-- The site of an index of the device placed at `x₀`. -/
def shiftedDeviceSiteD (x₀ : ι → ZMod L) (x : ((ι → ZMod L) × S) × Fin 2) : ι → ZMod L :=
  x.1.1 + x₀

omit [DecidableEq ι] [Fintype S] [NeZero L] in
/-- The projector on a site of the placed device is the projector on the site less `x₀`. -/
theorem siteSel_shiftedDeviceSiteD (x₀ k : ι → ZMod L) :
    siteSel (shiftedDeviceSiteD (S := S) x₀) k
      = siteSel (deviceSiteD (ι := ι) (S := S) (L := L)) (k - x₀) := by
  unfold siteSel
  congr 1
  funext x
  by_cases hx : x.1.1 + x₀ = k <;>
    simp [shiftedDeviceSiteD, deviceSiteD, eq_sub_iff_add_eq, hx]

/-- The box about translated angles, translated back, is the box about the angles. -/
theorem image_sub_torusArcBox (c δ : ι → ℝ) (x₀ : ι → ZMod L) :
    (torusArcBox L (fun i => c i + 2 * Real.pi * (x₀ i).val / L) δ).image (fun k => k - x₀)
      = torusArcBox L c δ := by
  ext k
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k', hk', rfl⟩
    exact mem_torusArcBox.2 fun i => mem_ringArc_sub.2 (mem_torusArcBox.1 hk' i)
  · intro hk
    refine ⟨k + x₀, mem_torusArcBox.2 fun i => mem_ringArc_sub.1 ?_, add_sub_cancel_right k x₀⟩
    have h := mem_torusArcBox.1 hk i
    rwa [Pi.add_apply, add_sub_cancel_right]

/-- The placed device's occupancy of the box about `c + (2π/L) x₀` is the device's occupancy
of the box about `c`. -/
theorem sum_arenaObs_siteSel_shiftedDeviceSiteD (c δ : ι → ℝ) (x₀ : ι → ZMod L)
    (p : GenArena (((ι → ZMod L) × S) × Fin 2)) :
    ∑ k ∈ torusArcBox L (fun i => c i + 2 * Real.pi * (x₀ i).val / L) δ,
        arenaObs (siteSel (shiftedDeviceSiteD (S := S) x₀) k) p
      = ∑ k ∈ torusArcBox L c δ,
          arenaObs (siteSel (deviceSiteD (ι := ι) (S := S) (L := L)) k) p := by
  rw [← image_sub_torusArcBox c δ x₀,
    Finset.sum_image fun a _ b _ hab => sub_left_injective hab]
  exact Finset.sum_congr rfl fun k _ => by rw [siteSel_shiftedDeviceSiteD]

end Shift

section Reading

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} {a b : ℕ}
  (e₁ : (ι → ZMod L) × S ≃ Fin (a + 1)) (e₂ : ((ι → ZMod L) × S) × Fin 2 ≃ Fin (b + 1))
  {f g : ℝ → ℝ}
  {G₁ : Matrix (((ι → ZMod L) × S) × (((ι → ZMod L) × S) × Fin 2))
    (((ι → ZMod L) × S) × (((ι → ZMod L) × S) × Fin 2)) ℂ}

/-- ★★★ **A moving clock's count.** A flat messenger packet of the lattice Dirac field with
`μ > 0`, started at the origin, and the flat device of UD-326 with rest energies
`0 < μ₀ ≤ μ₁`, placed at `x₀`, on a fibre where both profiles vanish and the last pointer's
profile has the derivative `z < 0`, the last pointer coupled to the gate "not within `w i` on
every axis" times the level swap. Suppose that up to `t_c` both levels' predicted angles are
within `δ' i − δ_d i` of `c s i` on every axis; that the messenger's predicted angle is more
than `w i + 2δ' i` from `c s i + (2π/L) x₀ i` on some axis at every flow time up to `t_a`, and
within `w i − 2δ' i` of it on every axis on `[t_b, t_c]`. Then at every flow time of
`[t_b, t_c]` the pointer has a tick count `N` with
`|2π N − R t_a| ≤ 2π (6|z| (t_b − t_a) + 7/2)`, `R = E¹(k_d) − E⁰(k_d)`. -/
theorem torus_moving_clock_reading (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) {Jd μ₀ μ₁ : ℝ}
    (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁) (hG₁ : G₁.IsHermitian)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g)
    -- the messenger
    (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ)
    {wk : ι → ℝ} (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j)
    (hp : (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
      (unitAmpD L J μ (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    -- the device
    (lod : ι → ℤ) {Nd : ι → ℕ} (hNd : ∀ j, 0 < Nd j) (hNdL : ∀ j, Nd j < L) (kd : ι → ℝ)
    {wd : ι → ℝ} (hwd0 : ∀ j, 0 ≤ wd j)
    (hwd : ∀ m ∈ boxWindowD lod Nd, ∀ j, |angleZD L m j - kd j| ≤ wd j) {wsum : ℝ}
    (hwsum : ∀ m ∈ boxWindowD lod Nd, ∑ i, |angleZD L m i - kd i| ≤ wsum)
    (x₀ : ι → ZMod L) (hR : 0 < latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
    -- the fibre
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hz : hg.deriv_periodic.lift ψ.2 < 0)
    -- the boxes
    {w δ' δd : ι → ℝ} {c : ℝ → ι → ℝ} (hδd : ∀ i, 0 ≤ δd i)
    (hγd : ∀ i, Real.cos (δd i) < 1) (hδ' : ∀ i, δd i ≤ δ' i)
    (hγ : ∀ i, Real.cos (δ' i) < 1) (hw : ∀ i, 2 * δ' i ≤ w i)
    (hwπ : ∀ i, w i + 2 * δ' i ≤ Real.pi)
    {δ₀ ε ta tb tc : ℝ} (hε0 : 0 ≤ ε)
    (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ' i)) tc
      + (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2 ≤ ε)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hδ₀ : |hg.deriv_periodic.lift ψ.2| * (flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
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
          - (c s i + 2 * Real.pi * (x₀ i).val / L)))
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
          (fun t => coincFlow e₁ e₂ (latticeDiracHam (L := L) α β J μ)
            (deviceHamD (L := L) α β Jd μ₀ μ₁) G₁
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
              (shiftedDeviceSiteD (S := S) x₀)
              (fun k k' => ¬ torusNear L w k k') (levelSwap ((ι → ZMod L) × S)))
            hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ hp)
                (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                  h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0))), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd) * ta|
            ≤ 2 * Real.pi * (6 * |hg.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
  have h1 : 0 < μ₁ := lt_of_lt_of_le h0 h01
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
  refine torus_moving_gate_reading e₁ e₂ (shiftedDeviceSiteD (S := S) x₀) h he hn hμ
    (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) hG₁ (levelSwap_isHermitian _)
    (fun i j hij => by
      have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
      simp [levelSwap, h1])
    (fun s' q => abs_arenaObs_siteSel_mul_levelSwap_le
      (fun p : (ι → ZMod L) × S => p.1 + x₀) s' q)
    hf hg hc hcg lo hN hNL k₀ hwk0 hwk hp _ hθ hψ hδ'0 hγ hw hwπ
    (y := fun s i => c s i + 2 * Real.pi * (x₀ i).val / L) hR hA' hδ₀0 hε0 hε hta hab hbc
    (fun t ht0 hta' => ?_) (fun s hs0 hs => ?_) hapart hnear hsmall h₁ h₂ h₃ h₄
  · -- the swing
    refine (flatDevice_swing (L := L) h he hn h0 h01 lod hNd hNdL kd hwsum hR.ne' _ ht0).trans
      ((mul_le_mul_of_nonneg_left ?_ hE0).trans hδ₀)
    exact pow_le_pow_left₀ ht0 hta' 2
  · -- the place
    rw [sum_arenaObs_siteSel_shiftedDeviceSiteD]
    have hb := one_sub_sum_arenaObs_torusArcBox_flatDevice_le (L := L) h he hn h0 h1 lod hNd
      hNdL kd hwd0 hwd hδd hγd hδ' hπ hs0 (hlev0 s hs0 hs) (hlev1 s hs0 hs)
    have m0 := flatTailD_mono (L := L) (J := Jd) h0 Nd hwd0 hγd hs
    have m1 := flatTailD_mono (L := L) (J := Jd) h1 Nd hwd0 hγd hs
    linarith

end Reading

end CSD.RecordLayer

end
