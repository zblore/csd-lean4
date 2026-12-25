/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ResponseLawDrift
public import CsdLean4.RecordLayer.UnifiedSquareRoute

/-!
# A run with values for a mixed law: the clock counts the flow time

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 4 and 5, owed item
(g); obligation UO-18's rate-law comparison. No new assumption.

`coincLawFlow_gated_drift` (UD-429) says a pointer coupled through any law of positive mean
counts the flow time. Here it is applied to the route's carriers and then to a law that is
neither odd nor even, with values.

* ★★★ `torus_drift_clock_reading` — `coincLawFlow_gated_drift` for the flat messenger and the
  flat device of UD-328: `torus_square_clock_reading` (UD-365) for any law of positive mean;
* `mixedLaw` (`x² + x/100`), `contDiff_mixedLaw`, `mixedLaw_zero`, `mixedLaw_not_even_not_odd`,
  `mixedLaw_lipschitz` (constant `401/100` on `[−2, 2]`);
* ★★ `mixedLaw_drift` — its accumulation along a swing is `(a²/2) t` within
  `a²/(4R) + a/(50R)`: the square law's drift, the linear part adding a bounded swing;
* `mixedRun`, ★★★ `torus_mixed_clock_instance` — **the moving clock of UD-329 read through the
  mixed law: the count times the pointer's turn `25 Q/24` is within `11 m Q + 4 Q` of the flow
  time `1280 m Q`, `m = 3, 4`, and exceeds the proper time `1024 m Q` of the clock's
  displacement by at least `245 m Q − 4 Q`.**

## Exact scope

* **One mixed law, with a small odd part.** The coefficient `1/100` is what the run's start
  margin allows with UD-365's profile and start: the linear part's swing `z a/(50R)` must fit,
  with the drift's own, under a twelfth of a turn. A mixed law with a larger odd part is
  covered by UD-429 symbolically and has no run with values here.
* **The count's bound is `11 m Q + 4 Q`, against `6 m Q + 4 Q` for the square law** (UD-365),
  because the general theorem bounds the pointer's speed by `2 K z`.
* **No rejection by the five-clock check.** UD-365's rejection has a margin of `24 Q`; with the
  wider bound it is not re-derived. The statement here is the comparison with the proper time.
* **The observer's tick is the pointer's turn at the alignment `1`**, as UD-365.
* One run, one clock, one messenger; the reading is of `t_a`; flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-12, UO-18, UD-328, UD-329, UD-365, UD-429,
UD-440); `RecordLayer/ResponseLawDrift.lean` (`coincLawFlow_gated_drift`);
`RecordLayer/UnifiedSquareLaw.lean` (`torus_square_clock_reading`,
`abs_integral_sin_sq_sub_le`); `RecordLayer/UnifiedSquareRoute.lean`
(`torus_square_clock_instance`, `sqTick`, `sqRun`); `RecordLayer/FlowTimeSeparation.lean`
(`flowTime_reading_sub_properTime_ge`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The route's carriers, for any law of positive mean -/

section Clock

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} {a b : ℕ}
  (e₁ : (ι → ZMod L) × S ≃ Fin (a + 1)) (e₂ : ((ι → ZMod L) × S) × Fin 2 ≃ Fin (b + 1))
  {f g : ℝ → ℝ}
  {G₁ : Matrix (((ι → ZMod L) × S) × (((ι → ZMod L) × S) × Fin 2))
    (((ι → ZMod L) × S) × (((ι → ZMod L) × S) × Fin 2)) ℂ}

/-- ★★★ **A moving clock read through any law of positive mean counts the flow time.** The
messenger, the device, the place, the gate and the boxes of `torus_moving_clock_reading`, with
the last pointer coupled to the gate times the level swap through a `C^∞` law `Φ` with
`Φ 0 = 0`, Lipschitz with constant `K` on `[−2, 2]`, the last pointer's profile having the
derivative `z > 0`. With `A₀` the alignment of the device's levels and `R` their splitting,
suppose the law's accumulation along `−2A₀ sin(R u)` is within `Mb` of `m t`, `m > 0`, and `η`
is at least `2 t_a A₀ · 4J² (μ₁ − μ₀)/μ₀² · w`. If the start is in the ready arc by more than
`z (K (2ε + η) t_a + Mb)`, then at every flow time of `[t_b, t_c]` the pointer has a tick count
`N` with `|2π N − 2π (z m) t_a| ≤ 2π (6 K z (t_b − t_a) + 7/2)`. -/
theorem torus_drift_clock_reading (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) {Jd μ₀ μ₁ : ℝ}
    (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁) (hG₁ : G₁.IsHermitian)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦ0 : Φ 0 = 0) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ x y, |x| ≤ 2 → |y| ≤ 2 → |Φ x - Φ y| ≤ K * |x - y|)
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
    (x₀ : ι → ZMod L)
    -- the fibre
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hz : 0 < hg.deriv_periodic.lift ψ.2)
    -- the boxes
    {w δ' δd : ι → ℝ} {c : ℝ → ι → ℝ} (hδd : ∀ i, 0 ≤ δd i)
    (hγd : ∀ i, Real.cos (δd i) < 1) (hδ' : ∀ i, δd i ≤ δ' i)
    (hγ : ∀ i, Real.cos (δ' i) < 1) (hw : ∀ i, 2 * δ' i ≤ w i)
    (hwπ : ∀ i, w i + 2 * δ' i ≤ Real.pi)
    {η ε ta tb tc m Mb : ℝ} (hm : 0 < m) (hMb : 0 ≤ Mb)
    (hdrift : ∀ t, |(∫ u in (0 : ℝ)..t, Φ (-(2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
      * Real.sin ((latticeED Jd μ₁ kd - latticeED Jd μ₀ kd) * u)))) - m * t| ≤ Mb)
    (hε0 : 0 ≤ ε)
    (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ' i)) tc
      + (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2 ≤ ε)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hη : 2 * ta * (flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
      * (4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * wsum)) ≤ η)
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
    (hsmall : 2 * K * hg.deriv_periodic.lift ψ.2 * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : hg.deriv_periodic.lift ψ.2 * (K * (2 * ε + η) * ta + Mb) < rep ψ.1)
    (h₂ : rep ψ.1 + hg.deriv_periodic.lift ψ.2 * (K * (2 * ε + η) * ta + Mb) ≤ 1 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincLawFlow e₁ e₂ (latticeDiracHam (L := L) α β J μ)
            (deviceHamD (L := L) α β Jd μ₀ μ₁) G₁
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
              (shiftedDeviceSiteD (S := S) x₀)
              (fun k k' => ¬ torusNear L w k k') (levelSwap ((ι → ZMod L) × S)))
            hΦ hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ hp)
                (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                  h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0))), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - 2 * Real.pi * (hg.deriv_periodic.lift ψ.2 * m) * ta|
            ≤ 2 * Real.pi * (6 * K * hg.deriv_periodic.lift ψ.2 * (tb - ta) + 7 / 2) := by
  have h1 : 0 < μ₁ := lt_of_lt_of_le h0 h01
  obtain ⟨-, hA0, -⟩ := flatCoherenceD_zero_eq (L := L) h he hn (J := Jd) h0 h1 lod hNd hNdL
  obtain ⟨-, hA1⟩ := flatAlignD_mem (L := L) h he hn (J := Jd) h0 h01 lod hNd hNdL
  have hδ'0 : ∀ i, 0 ≤ δ' i := fun i => (hδd i).trans (hδ' i)
  have hπ : ∀ i, δ' i ≤ Real.pi := fun i => by linarith [hδ'0 i, hw i, hwπ i]
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hδ'0 i, hw i]
  have hwπ' : ∀ i, w i ≤ Real.pi := fun i => by linarith [hδ'0 i, hwπ i]
  have hγ1 : ∀ i, (fun i => Real.cos (δ' i)) i < 1 := hγ
  have hE0 : 0 ≤ flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
      * (4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * wsum) := by
    have hws : 0 ≤ wsum := by
      obtain ⟨m, hm⟩ : (boxWindowD lod Nd).Nonempty :=
        Finset.card_pos.1 (by exact_mod_cast card_boxWindowD_pos lod hNd)
      exact (Finset.sum_nonneg fun i _ => abs_nonneg _).trans (hwsum m hm)
    have h3 : 0 ≤ 4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    exact mul_nonneg hA0.le (mul_nonneg h3 hws)
  have hη0 : 0 ≤ η := (mul_nonneg (by positivity) hE0).trans hη
  have hmess : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s) δ',
          arenaObs (siteSel (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) k)
            (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
              (Projectivization.mk ℂ _ hp))
        ≤ flatTailD L J μ Nw wk (fun i => Real.cos (δ' i)) tc := fun s hs hstc =>
    (one_sub_sum_arenaObs_torusArcBox_flatPacket_le h he hn hμ lo hN hNL k₀ hwk0 hwk hγ hp
      hs).trans (flatTailD_mono hμ Nw hwk0 hγ1 hstc)
  have hbox : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (fun i => c s i + 2 * Real.pi * (x₀ i).val / L) δ',
          arenaObs (siteSel (shiftedDeviceSiteD (S := S) x₀) k)
            (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) s)
              (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0)))
        ≤ (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
          + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2 := by
    intro s hs0 hs
    rw [sum_arenaObs_siteSel_shiftedDeviceSiteD]
    have hb := one_sub_sum_arenaObs_torusArcBox_flatDevice_le (L := L) h he hn h0 h1 lod hNd
      hNdL kd hwd0 hwd hδd hγd hδ' hπ hs0 (hlev0 s hs0 hs) (hlev1 s hs0 hs)
    have m0 := flatTailD_mono (L := L) (J := Jd) h0 Nd hwd0 hγd hs
    have m1 := flatTailD_mono (L := L) (J := Jd) h1 Nd hwd0 hγd hs
    linarith
  refine coincLawFlow_gated_drift e₁ e₂ (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
    (shiftedDeviceSiteD (S := S) x₀) (fun k k' => ¬ torusNear L w k k')
    (latticeDiracHam_isHermitian (L := L) h J μ) (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁)
    hG₁ (fun s' q => abs_arenaObs_siteSel_mul_levelSwap_le
      (fun p : (ι → ZMod L) × S => p.1 + x₀) s' q)
    hΦ hΦ0 hK0 hK hf hg hc hcg (Projectivization.mk ℂ _ hp) _ hθ hψ hz
    (R := latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
    (am := 2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) (by linarith) (by linarith) hm hMb hdrift
    hη0 hε0
    hta hab hbc (fun u hu0 hua => ?_) (fun s hs0 hs => ?_) (fun s hbs hs => ?_) hsmall h₁ h₂
  · rw [arenaObs_levelSwap_flatDevice (L := L) (J := Jd) h he hn h0 h1 lod hNd hNdL u]
    have hb := abs_arenaObs_levelSwap_flatDevice_sub_le (L := L) (J := Jd) h he hn h0 h01 lod
      hNd hNdL kd hwsum u
    rw [abs_of_nonneg hu0] at hb
    have hmono : u * (flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
          * (4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * wsum))
        ≤ ta * (flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
          * (4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * wsum)) :=
      mul_le_mul_of_nonneg_right hua hE0
    rw [abs_le] at hb ⊢
    constructor <;> linarith [hb.1, hb.2]
  · obtain ⟨i, hi⟩ := hapart s hs0 hs
    have k1 := torusGate_le (S := S) (shiftedDeviceSiteD (S := S) x₀)
      (x := fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s)
      (y := fun i => c s i + 2 * Real.pi * (x₀ i).val / L) (hδ'0 i) (hw0 i) (hwπ i) hi
      (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
        (Projectivization.mk ℂ _ hp))
      (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) s)
        (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
          h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0)))
    rw [← coincProj_not_not (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
      (shiftedDeviceSiteD (S := S) x₀) (torusNear L w)] at k1
    linarith [hmess s hs0 (hs.trans (hab.trans hbc)), hbox s hs0 (hs.trans (hab.trans hbc))]
  · have hs0 : 0 ≤ s := (hta.trans hab).trans hbs
    have k1 := torusGate_not_le (S := S) (shiftedDeviceSiteD (S := S) x₀)
      (x := fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s)
      (y := fun i => c s i + 2 * Real.pi * (x₀ i).val / L) hδ'0 hw hwπ' (hnear s hbs hs)
      (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
        (Projectivization.mk ℂ _ hp))
      (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) s)
        (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
          h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0)))
    linarith [hmess s hs0 hs, hbox s hs0 hs]

end Clock

/-! ### A mixed law -/

/-- **A mixed law**: the square of the reading plus a hundredth of it. -/
def mixedLaw (x : ℝ) : ℝ := x ^ 2 + x / 100

theorem contDiff_mixedLaw : ContDiff ℝ ∞ mixedLaw :=
  (contDiff_id.pow 2).add (contDiff_id.div_const 100)

theorem mixedLaw_zero : mixedLaw 0 = 0 := by
  simp [mixedLaw]

/-- The mixed law is neither even nor odd: `Φ (−1) = 99/100` and `Φ 1 = 101/100`. -/
theorem mixedLaw_not_even_not_odd :
    mixedLaw (-1) ≠ mixedLaw 1 ∧ mixedLaw (-1) ≠ -mixedLaw 1 := by
  constructor <;> norm_num [mixedLaw]

/-- The mixed law is Lipschitz with constant `401/100` on `[−2, 2]`. -/
theorem mixedLaw_lipschitz (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    |mixedLaw x - mixedLaw y| ≤ 401 / 100 * |x - y| := by
  have e : mixedLaw x - mixedLaw y = (x + y + 1 / 100) * (x - y) := by
    unfold mixedLaw
    ring
  have h1 : |x + y + 1 / 100| ≤ 401 / 100 := by
    have a := abs_le.1 hx
    have b := abs_le.1 hy
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- ★★ **The mixed law's accumulation along a swing is the square law's drift**, within
`a²/(4R) + a/(50 R)` of `(a²/2) t`: the linear part swings and adds no drift. -/
theorem mixedLaw_drift {a : ℝ} (ha : 0 ≤ a) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    |(∫ u in (0 : ℝ)..t, mixedLaw (-(a * Real.sin (R * u)))) - a ^ 2 / 2 * t|
      ≤ a ^ 2 / (4 * R) + a / (50 * R) := by
  have hsq := abs_integral_sin_sq_sub_le a hR t
  have hc1 : Continuous fun u : ℝ => squareLaw (-(a * Real.sin (R * u))) :=
    contDiff_squareLaw.continuous.comp
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
  have hc2 : Continuous fun u : ℝ => -(a / 100) * Real.sin (R * u) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have e1 : (fun u : ℝ => mixedLaw (-(a * Real.sin (R * u))))
      = fun u : ℝ => squareLaw (-(a * Real.sin (R * u))) + -(a / 100) * Real.sin (R * u) := by
    funext u
    unfold mixedLaw squareLaw
    ring
  have e2 : ∫ u in (0 : ℝ)..t, -(a / 100) * Real.sin (R * u)
      = -(a / 100) * (R⁻¹ * (1 - Real.cos (R * t))) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.sin x) hR.ne', integral_sin]
    simp
  have hcos : |1 - Real.cos (R * t)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.neg_one_le_cos (R * t), Real.cos_le_one (R * t)]
  have h2 : |-(a / 100) * (R⁻¹ * (1 - Real.cos (R * t)))| ≤ a / (50 * R) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ a / 100), abs_mul,
      abs_of_pos (inv_pos.2 hR)]
    calc a / 100 * (R⁻¹ * |1 - Real.cos (R * t)|) ≤ a / 100 * (R⁻¹ * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos (inv_pos.2 hR).le)
            (by positivity)
      _ = a / (50 * R) := by
          field_simp
          ring
  rw [e1, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), e2]
  have a1 := abs_le.1 hsq
  have a2 := abs_le.1 h2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-! ### The run, with values -/

section Instance

variable {L : ℕ} [NeZero L] {a b : ℕ}
  (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
  (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))

/-- **The run of one clock read through the mixed law**: UD-329's run from the start
`2048 m Q`, the last pointer coupled to the gate times the level swap through `mixedLaw`, with
the profile and the start of `sqRun`. -/
def mixedRun {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) (m : ℕ) (t : ℝ) :
    EchoSigma (a * (b + 1) + b) :=
  coincLawFlow e₁ e₂
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
    (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
      (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (idSite L Q m))
      (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
      (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
    contDiff_mixedLaw
    trainF_periodic (scaledTrainF_periodic (-(12 / (25 * (Q : ℝ))))) contDiff_trainF
    (contDiff_scaledTrainF (-(12 / (25 * (Q : ℝ))))) t
    ((idxArenaEquiv (prodIdx e₁ e₂)
      (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
        (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

set_option maxHeartbeats 1600000 in
/-- ★★★ **A moving clock read through the mixed law counts the flow time, with values.** The
run of UD-329 from the start `2048 m Q`, `m = 3, 4`, the pointer coupled through
`mixedLaw x = x² + x/100`: the messenger reaches the clock at the flow time `1280 m Q`, and at
any reading time within `1280 m Q/20000` of it the pointer has a tick count `N` whose product
with its turn `25 Q/24` is within `11 m Q + 4 Q` of the flow time `1280 m Q`. The clock moves
at `3/5` of the lattice's speed, so the proper time of its displacement is `1024 m Q`: the
reading exceeds it by at least `245 m Q − 4 Q`. -/
theorem torus_mixed_clock_instance {Q m : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (hm3 : 3 ≤ m) (hm4 : m ≤ 4) {t : ℝ}
    (ht1 : 1280 * (m : ℝ) * Q - 1280 * m * Q / 20000 ≤ t)
    (ht2 : t ≤ 1280 * (m : ℝ) * Q + 1280 * m * Q / 20000) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (mixedRun e₁ e₂ hQ hL m) t N
      ∧ |(N : ℝ) * sqTick Q - 1280 * m * Q| ≤ 11 * m * Q + 4 * Q
      ∧ 245 * (m : ℝ) * Q - 4 * Q ≤ (N : ℝ) * sqTick Q - 4 / 5 * (1280 * m * Q) := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have hQn : 0 < Q := by exact_mod_cast hQ0
  have hLr : (L : ℝ) = 65536 * Q := by rw [hL, Nat.cast_mul]; norm_num
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hmr3 : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hmr4 : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
  have hmQ3 : 3 * (Q : ℝ) ≤ m * Q := mul_le_mul_of_nonneg_right hmr3 hQ0.le
  have hmQ4 : (m : ℝ) * Q ≤ 4 * Q := mul_le_mul_of_nonneg_right hmr4 hQ0.le
  have hπm3 : Real.pi * 3 ≤ Real.pi * m := mul_le_mul_of_nonneg_left hmr3 hπ0.le
  have hπm4 : Real.pi * m ≤ Real.pi * 4 := mul_le_mul_of_nonneg_left hmr4 hπ0.le
  obtain ⟨hμlo, hμhi⟩ := movMu_bounds
  have hμ := movMu_pos
  -- the profile
  have hΔQ : 16 / (Q : ℝ) * Q = 16 := by field_simp
  have hg0 : (0 : ℝ) < 12 / (25 * (Q : ℝ)) := by positivity
  have hgΔ : 12 / (25 * (Q : ℝ)) = 16 / (Q : ℝ) * (3 / 100) := by
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  -- the lattice spacing in angle
  have hx0 : 0 < 2 * Real.pi / (L : ℝ) := by rw [hLr]; positivity
  have hxQ : 2 * Real.pi / (L : ℝ) * Q = Real.pi / 32768 := by
    rw [hLr]
    field_simp
    ring
  -- the speeds
  have hvm := abs_le.1 abs_groupVelD_mess_sub_le
  have hvu := abs_le.1 abs_groupVelD_mov_sub_le
  -- cosines
  have hγ : Real.cos (Real.pi / 60000) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / 60000)
      (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : 0 < (Real.pi / 60000) ^ 2 / 4 := by positivity
    linarith
  have hγd : Real.cos (Real.pi / 120000) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / 120000)
      (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : 0 < (Real.pi / 120000) ^ 2 / 4 := by positivity
    linarith
  -- the windows
  have hwk := abs_angleZD_window_le (L := L) (fastLo Q 0) (fastMom 0) (fun l => by
    simp only [fastMom, fastLo]
    rw [hLr]
    push_cast
    field_simp
    ring) (10 ^ 16)
  have hwd := abs_angleZD_window_le (L := L) (fastLo Q 0) (fastMom 0) (fun l => by
    simp only [fastMom, fastLo]
    rw [hLr]
    push_cast
    field_simp
    ring) (10 ^ 20)
  -- the site of the clock
  have hsite0 : (idSite L Q m 0).val = 2048 * m * Q := by
    have h1 : idSite L Q m 0 = ((2048 * m * Q : ℕ) : ZMod L) := by simp [idSite]
    have h2 : 2048 * m * Q ≤ 2048 * 4 * Q := Nat.mul_le_mul_right Q (by omega)
    rw [h1]
    exact ZMod.val_natCast_of_lt (by omega)
  have harg0 : 2 * Real.pi * ((idSite L Q m 0).val : ℝ) / L = Real.pi * m / 16 := by
    rw [hsite0, hLr]
    push_cast
    field_simp
    ring
  -- the times
  have hta0 : (0 : ℝ) ≤ 1280 * m * Q - 1280 * m * Q / 1500 := by nlinarith
  have htc7 : 1280 * (m : ℝ) * Q + 1280 * m * Q / 20000 ≤ 7000 * Q := by nlinarith
  -- the relative angle on the first axis
  have hrel : ∀ s : ℝ, 2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0 * s
      - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) 0 * s
        + 2 * Real.pi * ((idSite L Q m 0).val : ℝ) / L)
      = (groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0)
        * (2 * Real.pi / L * s) - Real.pi * m / 16 := fun s => by
    rw [harg0]
    ring
  have hxs' : ∀ s : ℝ, 2 * Real.pi / (L : ℝ) * s = Real.pi / 32768 * (s / Q) := fun s => by
    rw [← hxQ]
    field_simp
  -- the clock's levels
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hΔs : 16 / (Q : ℝ) ≤ 16 / 10 ^ 40 := div_le_div_of_nonneg_left (by norm_num)
    (by positivity) hQr
  have hΔ : 16 / (Q : ℝ) ≤ movMu / 10 ^ 9 := by
    have : (16 : ℝ) / 10 ^ 40 ≤ 1 / 1000 / 10 ^ 9 := by norm_num
    have h2 : (1 : ℝ) / 1000 / 10 ^ 9 ≤ movMu / 10 ^ 9 :=
      div_le_div_of_nonneg_right hμlo (by positivity)
    linarith
  obtain ⟨hRlo, hRhi⟩ := movRate_mem hΔ0 hΔ
  have hR : 0 < latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
      - latticeED 2 movMu (fastMom 0) := by linarith
  have hxs : 2 * Real.pi / (L : ℝ) ≤ 1 / 10 ^ 44 := by
    rw [le_div_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_left hQr hx0.le
    linarith
  -- the alignment
  obtain ⟨hAlo, hAhi⟩ := flatAlignD_mem (L := L) cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) hμ (by linarith : movMu ≤ movMu + 16 / (Q : ℝ))
    (fastLo Q 0) (Nw := fun _ : Fin 3 => 10 ^ 20) (fun _ => by positivity) (fun _ => by
      have : 10 ^ 20 < 10 ^ 40 := by norm_num
      omega)
  have hA9 : 1 - 1 / 10 ^ 9 ≤ flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) := by
    refine le_trans ?_ hAlo
    rw [add_sub_cancel_left]
    have h3 : 16 / (Q : ℝ) / movMu ≤ 1 / 10 ^ 9 := by
      rw [div_le_iff₀ hμ]
      linarith
    have h4 : 0 ≤ 16 / (Q : ℝ) / movMu := by positivity
    nlinarith
  have hA0' : 0 ≤ flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) := le_trans (by norm_num) hA9
  -- the start's margin
  have hT1 : 12 / (25 * (Q : ℝ)) * ((2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2
      / (4 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)))) ≤ 3 / 80 := by
    have h4 : (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 ≤ 4 :=
      le_trans (pow_le_pow_left₀ (by linarith) (by linarith : 2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) ≤ 2) 2) (by norm_num)
    have h5 : (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2
        / (4 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)))
        ≤ 4 / (4
          * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) :=
      div_le_div_of_nonneg_right h4 (by positivity)
    have h6 : 12 / (25 * (Q : ℝ)) * (4 / (4
          * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)))) ≤ 3 / 80 := by
      rw [hgΔ, show 16 / (Q : ℝ) * (3 / 100) * (4 / (4
          * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))))
        = 16 / (Q : ℝ) * (3 / 100)
          / (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) by
          field_simp, div_le_iff₀ hR]
      linarith
    exact (mul_le_mul_of_nonneg_left h5 hg0.le).trans h6
  have hT3 : 12 / (25 * (Q : ℝ)) * (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
        / (50 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)))) ≤ 3 / 2000 := by
    rw [hgΔ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hAhi hΔ0.le, hRlo]
  have hT2 : 12 / (25 * (Q : ℝ)) * (401 / 100 * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (1280 * m * Q - 1280 * m * Q / 1500))
      = 16 / (Q : ℝ) * Q * (3 / 100 * (401 / 100) * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (1280 * 1499 / 1500)) * m := by
    rw [hgΔ]
    ring
  have hmarg : 12 / (25 * (Q : ℝ)) * (401 / 100 * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (1280 * m * Q - 1280 * m * Q / 1500)
        + ((2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^
        2 / (4 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) + 2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
        / (50 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))))) ≤ 8 / 100 := by
    rw [show ∀ x y w : ℝ, 12 / (25 * (Q : ℝ)) * (x + (y + w))
        = 12 / (25 * (Q : ℝ)) * x + (12 / (25 * (Q : ℝ)) * y + 12 / (25 * (Q : ℝ)) * w) from
      fun x y w => by ring, hT2, hΔQ]
    linarith
  have hmpos : (0 : ℝ) < (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 / 2 := by
    have : (0 : ℝ) < flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) := lt_of_lt_of_le (by norm_num) hA9
    positivity
  have hMb0 : (0 : ℝ) ≤ (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^
        2 / (4 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) + 2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
        / (50 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) := by
    have h1 : (0 : ℝ) ≤ (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^
        2 / (4 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) := by positivity
    have h2 : (0 : ℝ) ≤ 2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
        / (50 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) := by positivity
    linarith
  obtain ⟨N, hN, hb⟩ := torus_drift_clock_reading e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := fastMu) fastMu_pos (Jd := 2) (μ₀ := movMu)
    (μ₁ := movMu + 16 / (Q : ℝ)) hμ (by linarith [show (0 : ℝ) ≤ 16 / (Q : ℝ) by positivity])
    (G₁ := 0) Matrix.isHermitian_zero
    trainF_periodic (scaledTrainF_periodic (-(12 / (25 * (Q : ℝ))))) contDiff_trainF
    (contDiff_scaledTrainF (-(12 / (25 * (Q : ℝ)))))
    contDiff_mixedLaw mixedLaw_zero (K := 401 / 100) (by norm_num) mixedLaw_lipschitz
    (fastLo Q 0) (Nw := fun _ => 10 ^ 16) (fun _ => by positivity)
    (fun _ => by
      have : 10 ^ 16 < 10 ^ 40 := by norm_num
      omega)
    (fastMom 0) (wk := fun _ => ((10 ^ 16 : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (fastPacket_ne_zero hQ hL 0)
    (fastLo Q 0) (Nd := fun _ => 10 ^ 20) (fun _ => by positivity)
    (fun _ => by
      have : 10 ^ 20 < 10 ^ 40 := by norm_num
      omega)
    (fastMom 0) (wd := fun _ => ((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwd
    (wsum := 3 * (((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L)))
    (fun m hm => by
      rw [Fin.sum_univ_three]
      linarith [hwd m hm 0, hwd m hm 1, hwd m hm 2])
    (idSite L Q m)
    (θ := arrivalFibre) (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero, neg_neg]; exact hg0)
    (w := fun _ => Real.pi / 20000) (δ' := fun _ => Real.pi / 60000)
    (δd := fun _ => Real.pi / 120000)
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => by linarith) (fun _ => hγ)
    (fun _ => by linarith) (fun _ => by linarith)
    (η := 1 / 10 ^ 9) (ε := 2 / 10 ^ 6) (ta := 1280 * m * Q - 1280 * m * Q / 1500)
    (tb := 1280 * m * Q - 1280 * m * Q / 20000) (tc := 1280 * m * Q + 1280 * m * Q / 20000)
    (m := (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 / 2) (Mb := (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^
        2 / (4 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) + 2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
        / (50 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))))
    hmpos hMb0 (fun t => mixedLaw_drift (by linarith) hR t)
    (by norm_num)
    (by
      have a1 := flatTailD_fast_le hL hQ htc7
      have a2 := flatTailD_mov_le hL hQ (μ := movMu) hμlo htc7
      have a3 := flatTailD_mov_le hL hQ (μ := movMu + 16 / (Q : ℝ))
        (by linarith [show (0 : ℝ) ≤ 16 / (Q : ℝ) by positivity]) htc7
      linarith)
    hta0 (by nlinarith) (by nlinarith)
    (by
      rw [add_sub_cancel_left]
      have hc20 : ((10 ^ 20 : ℕ) : ℝ) = 10 ^ 20 := by norm_num
      have hμ2 : 1 ≤ 10 ^ 6 * movMu ^ 2 := by nlinarith
      have h1 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / movMu ^ 2 ≤ 16 * (16 / (Q : ℝ)) * 10 ^ 6 := by
        rw [div_le_iff₀ (pow_pos hμ 2)]
        calc 4 * 2 ^ 2 * (16 / (Q : ℝ)) = 16 * (16 / (Q : ℝ)) * 1 := by ring
          _ ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * movMu ^ 2) :=
              mul_le_mul_of_nonneg_left hμ2 (by positivity)
          _ = 16 * (16 / (Q : ℝ)) * 10 ^ 6 * movMu ^ 2 := by ring
      have h2 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / movMu ^ 2
            * (3 * (((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L)))
          ≤ 16 * (16 / (Q : ℝ)) * 10 ^ 6 * (3 * (10 ^ 20 * (1 / 10 ^ 44))) :=
        mul_le_mul h1 (by rw [hc20]; linarith) (by positivity) (by positivity)
      have h3 := mul_le_mul hAhi h2 (by positivity) zero_le_one
      have h4 : 2 * (1280 * (m : ℝ) * Q - 1280 * m * Q / 1500) ≤ 2 * (5120 * Q) := by
        linarith
      have h5 := mul_le_mul h4 h3 (mul_nonneg hA0' (by positivity)) (by positivity)
      refine h5.trans ?_
      have h6 : 2 * (5120 * (Q : ℝ)) * (1 * (16 * (16 / (Q : ℝ)) * 10 ^ 6
            * (3 * (10 ^ 20 * (1 / 10 ^ 44)))))
          = 16 / (Q : ℝ) * Q * (2 * 5120 * (16 * 10 ^ 6 * (3 * (10 ^ 20 * (1 / 10 ^ 44))))) := by
        ring
      rw [h6, hΔQ]
      norm_num)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => by
      have hd := abs_groupVelD_levels_sub_le hμ
        (by linarith [show (0 : ℝ) ≤ 16 / (Q : ℝ) by positivity] :
          movMu ≤ movMu + 16 / (Q : ℝ)) 2 (fastMom 0) i
      rw [abs_two, add_sub_cancel_left] at hd
      have hΔs : 16 / (Q : ℝ) ≤ 16 / 10 ^ 40 := div_le_div_of_nonneg_left (by norm_num)
        (by positivity) hQr
      have hd' : |groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i
          - groupVelD 2 movMu (fastMom 0) i| ≤ 1 / 10 ^ 30 := by
        refine hd.trans ?_
        rw [div_le_iff₀ hμ]
        have : (16 : ℝ) / 10 ^ 40 ≤ 1 / 10 ^ 30 * (1 / 1000) := by norm_num
        nlinarith
      have hxs1 : 2 * Real.pi / (L : ℝ) * s ≤ 1 := by
        rw [hxs' s]
        have : s / (Q : ℝ) ≤ 7000 := by
          rw [div_le_iff₀ hQ0]
          linarith
        nlinarith
      have hxs0 : 0 ≤ 2 * Real.pi / (L : ℝ) * s := mul_nonneg hx0.le hs0
      show Real.cos (Real.pi / 60000 - Real.pi / 120000)
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i * s
          - 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)
      rw [← Real.cos_abs (2 * Real.pi / L * groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i * s
          - 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
      rw [show 2 * Real.pi / L * groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i * s
            - 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s
          = 2 * Real.pi / L * s * (groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i
            - groupVelD 2 movMu (fastMom 0) i) by ring, abs_mul, abs_of_nonneg hxs0]
      have h9 := mul_le_mul hxs1 hd' (abs_nonneg _) zero_le_one
      have h10 : (1 : ℝ) * (1 / 10 ^ 30) ≤ Real.pi / 60000 - Real.pi / 120000 := by
        have : (1 : ℝ) * (1 / 10 ^ 30) ≤ 3 / 120000 := by norm_num
        linarith
      linarith)
    (fun s hs0 hs => ⟨0, by
      have hr0 : 0 ≤ s / (Q : ℝ) := div_nonneg hs0 hQ0.le
      have hr1 : s / (Q : ℝ) ≤ 1280 * m * 1499 / 1500 := by
        rw [div_le_iff₀ hQ0]
        linarith
      have hb0 : 0 ≤ Real.pi / 32768 * (s / (Q : ℝ)) := by positivity
      have hb1 : Real.pi / 32768 * (s / (Q : ℝ))
          ≤ Real.pi / 32768 * (1280 * m * 1499 / 1500) :=
        mul_le_mul_of_nonneg_left hr1 (by positivity)
      have hv0 : 0 ≤ groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0 := by
        linarith [hvm.1, hvu.2]
      have hv1 : groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0
          ≤ 8 / 5 + 151 / 10 ^ 7 := by linarith [hvm.2, hvu.1]
      have hp0 := mul_nonneg hv0 hb0
      have hp1 := mul_le_mul hv1 hb1 hb0 (by norm_num)
      have hp2 : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (1280 * m * 1499 / 1500))
          ≤ Real.pi * m / 16 - Real.pi / 11000 := by
        have e : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (1280 * m * 1499 / 1500))
            = (8 / 5 + 151 / 10 ^ 7) * (1280 * 1499 / 1500) / 32768 * (Real.pi * m) := by ring
        rw [e]
        linarith
      show Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0 * s
          - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) 0 * s
            + 2 * Real.pi * ((idSite L Q m 0).val : ℝ) / L))
        < Real.cos (Real.pi / 20000 + 2 * (Real.pi / 60000))
      rw [hrel s, hxs' s, ← Real.cos_abs
        ((groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0)
          * (Real.pi / 32768 * (s / (Q : ℝ))) - Real.pi * m / 16),
        abs_of_nonpos (by linarith)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)⟩)
    (fun s hbs hs i => by
      by_cases hi : i = 0
      · subst hi
        have hr0 : 1280 * m * (1 - 1 / 20000) ≤ s / (Q : ℝ) := by
          rw [le_div_iff₀ hQ0]
          linarith
        have hr1 : s / (Q : ℝ) ≤ 1280 * m * (1 + 1 / 20000) := by
          rw [div_le_iff₀ hQ0]
          linarith
        have hb0 : Real.pi / 32768 * (1280 * m * (1 - 1 / 20000))
            ≤ Real.pi / 32768 * (s / (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hr0 (by positivity)
        have hb1 : Real.pi / 32768 * (s / (Q : ℝ))
            ≤ Real.pi / 32768 * (1280 * m * (1 + 1 / 20000)) :=
          mul_le_mul_of_nonneg_left hr1 (by positivity)
        have hbpos : 0 ≤ Real.pi / 32768 * (s / (Q : ℝ)) :=
          le_trans (by positivity) hb0
        have hv0 : 8 / 5 - 151 / 10 ^ 7
            ≤ groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0 := by
          linarith [hvm.1, hvu.2]
        have hv1 : groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0
            ≤ 8 / 5 + 151 / 10 ^ 7 := by linarith [hvm.2, hvu.1]
        have hp0 := mul_le_mul hv0 hb0 (by positivity) (by linarith)
        have hp1 := mul_le_mul hv1 hb1 hbpos (by norm_num)
        have hq0 : Real.pi * m / 16 - Real.pi / 60000
            ≤ (8 / 5 - 151 / 10 ^ 7) * (Real.pi / 32768 * (1280 * m * (1 - 1 / 20000))) := by
          have e : (8 / 5 - 151 / 10 ^ 7) * (Real.pi / 32768 * (1280 * m * (1 - 1 / 20000)))
              = (8 / 5 - 151 / 10 ^ 7) * (1280 * (1 - 1 / 20000)) / 32768
                * (Real.pi * m) := by ring
          rw [e]
          linarith
        have hq1 : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (1280 * m * (1 + 1 / 20000)))
            ≤ Real.pi * m / 16 + Real.pi / 60000 := by
          have e : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (1280 * m * (1 + 1 / 20000)))
              = (8 / 5 + 151 / 10 ^ 7) * (1280 * (1 + 1 / 20000)) / 32768
                * (Real.pi * m) := by ring
          rw [e]
          linarith
        show Real.cos (Real.pi / 20000 - 2 * (Real.pi / 60000))
          ≤ Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0 * s
            - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) 0 * s
              + 2 * Real.pi * ((idSite L Q m 0).val : ℝ) / L))
        rw [hrel s, hxs' s, ← Real.cos_abs
          ((groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0)
            * (Real.pi / 32768 * (s / (Q : ℝ))) - Real.pi * m / 16)]
        refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
        rw [abs_le]
        constructor <;> linarith
      · have hval : (idSite L Q m i).val = 0 := by simp [idSite, hi]
        show Real.cos (Real.pi / 20000 - 2 * (Real.pi / 60000))
          ≤ Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) i * s
            - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s
              + 2 * Real.pi * ((idSite L Q m i).val : ℝ) / L))
        rw [groupVelD_fastMom_zero_of_ne _ _ hi, groupVelD_fastMom_zero_of_ne _ _ hi, hval]
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero, sub_self,
          Real.cos_zero]
        exact Real.cos_le_one _)
    (by
      rw [scaledTrainF_deriv_lift_zero, neg_neg]
      have e : 2 * (401 / 100) * (12 / (25 * (Q : ℝ))) * (2 / 10 ^ 6)
            * (1280 * m * Q + 1280 * m * Q / 20000 - (1280 * m * Q - 1280 * m * Q / 20000))
          = 16 / (Q : ℝ) * Q * (2 * (401 / 100) * (3 / 100) * (2 / 10 ^ 6) * (1280 / 10000))
            * m := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, neg_neg,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [hmarg])
    (by
      rw [scaledTrainF_deriv_lift_zero, neg_neg,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [hmarg])
    t ht1 ht2
  refine ⟨N, hN, ?_⟩
  rw [scaledTrainF_deriv_lift_zero, neg_neg] at hb
  have e : (N : ℝ) * (2 * Real.pi) - 2 * Real.pi * (12 / (25 * (Q : ℝ))
        * ((2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 / 2))
        * (1280 * m * Q - 1280 * m * Q / 1500)
      = 2 * Real.pi * ((N : ℝ) - 12 / (25 * (Q : ℝ))
        * (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 / 2
        * (1280 * m * Q - 1280 * m * Q / 1500)) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hb
  have hb' := abs_le.1 (le_of_mul_le_mul_left hb (by positivity : (0 : ℝ) < 2 * Real.pi))
  have e2 : (N : ℝ) * sqTick Q - 1280 * m * Q
      = ((N : ℝ) - 12 / (25 * (Q : ℝ))
        * (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 / 2
        * (1280 * m * Q - 1280 * m * Q / 1500)) * (25 * Q / 24)
        - (1 - flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) ^ 2)
          * (1280 * m * Q - 1280 * m * Q / 1500) - 1280 * (m * Q) / 1500 := by
    unfold sqTick
    field_simp
    ring
  have e3 : (6 * (401 / 100) * (12 / (25 * (Q : ℝ)))
        * (1280 * m * Q - 1280 * m * Q / 20000 - (1280 * m * Q - 1280 * m * Q / 1500)) + 7 / 2)
        * (25 * Q / 24)
      = 3 * (401 / 100) * 1280 * (37 / 60000) * (m * Q) + 175 / 48 * Q := by
    field_simp
    ring
  have hp : (0 : ℝ) ≤ 25 * Q / 24 := by positivity
  have l1 := mul_le_mul_of_nonneg_right hb'.1 hp
  have l2 := mul_le_mul_of_nonneg_right hb'.2 hp
  rw [neg_mul, e3] at l1
  rw [e3] at l2
  have hA2 : 1 - 2 / 10 ^ 9 ≤ flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) ^ 2 :=
    le_trans (by norm_num : (1 : ℝ) - 2 / 10 ^ 9 ≤ (1 - 1 / 10 ^ 9) ^ 2)
      (pow_le_pow_left₀ (by norm_num) hA9 2)
  have hA3 : flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) ^ 2 ≤ 1 := pow_le_one₀ hA0' hAhi
  have hta4 : (1280 * m * Q - 1280 * m * Q / 1500) ≤ 5120 * (Q : ℝ) := by linarith
  have k1 : 0 ≤ (1 - flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) ^ 2)
      * (1280 * m * Q - 1280 * m * Q / 1500) := mul_nonneg (by linarith) hta0
  have k2 : (1 - flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) ^ 2)
      * (1280 * m * Q - 1280 * m * Q / 1500) ≤ 2 / 10 ^ 9 * (5120 * Q) :=
    mul_le_mul (by linarith) hta4 hta0 (by norm_num)
  have fin : ∀ X W mQ : ℝ,
      -(3 * (401 / 100) * 1280 * (37 / 60000) * mQ + 175 / 48 * Q) ≤ X →
      X ≤ 3 * (401 / 100) * 1280 * (37 / 60000) * mQ + 175 / 48 * Q → 0 ≤ W →
      W ≤ 2 / 10 ^ 9 * (5120 * Q) → 3 * (Q : ℝ) ≤ mQ → mQ ≤ 4 * Q →
      |X - W - 1280 * mQ / 1500| ≤ 11 * mQ + 4 * Q := fun X W mQ a1 a2 a3 a4 a5 a6 => by
    rw [abs_le]
    constructor <;> linarith
  have hfin : |(N : ℝ) * sqTick Q - 1280 * m * Q| ≤ 11 * m * Q + 4 * Q := by
    rw [e2, show 11 * (m : ℝ) * Q = 11 * (m * Q) by ring]
    exact fin _ _ _ l1 l2 k1 k2 hmQ3 hmQ4
  refine ⟨hfin, ?_⟩
  have c := abs_le.1 hfin
  linarith [c.1]

end Instance

end CSD.RecordLayer

end
