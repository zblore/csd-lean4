/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.EvenZeroMeanCount
public import CsdLean4.RecordLayer.ZeroMeanClock
public import CsdLean4.RecordLayer.FamilyDeviceClassCount

/-!
# The even law of zero mean on the lattice: a run with values

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 4, 5 and 8, owed item
(d) of block (27); obligation UO-18's rate-law comparison. No new assumption.

`coincLawFlow_even_zeroMean_ticks` (UD-453) needs the error against the swing,
`δ/B = 12 K (2ε + η) R T / a²`, well below `1`, and with the packets of UD-329 it is about
`5.5`: no run with values was given. The ratio is proportional to the run's length. The
family's runs have any meeting time `τ Q k`, and for `τ ≤ 200` (against `5120`) the ratio is
at most `0.22`. Here is that run.

* ★★★ `torus_even_zeroMean_clock_count` — on the torus, any messenger and two-level clock in
  boxes: the gated pointer coupled through `zmLaw` at the clock's amplitude has the exact
  count `n` at every `T` with `(n + 1/4) π ≤ R T < (n + 1) π`, while the gate is open;
* ★★★ `torus_family_even_zeroMean_count` — **a clock of the family at the rate `4/5`, met by
  the family's messenger `j` at `τ Q k` with `τ ≤ 200`, its pointer of profile `−8/Q` started
  at `27/100` of a turn and coupled through `zmLaw` at the clock's amplitude: at every flow
  time `T` up to `τ Q k (1 − 1/(D k))` with `(n + 1/4) π ≤ R T < (n + 1) π`, the pointer's
  tick count is `n`.** One tick in every half period of the levels, no more: the count is
  the levels' phase `R T` over `π`, within one.

## Exact scope

* **The clock is read while the messenger is in flight**, at the flow time `T` before the
  meeting; what the count is after the gate has closed is not proved. So this is a count of
  the levels' phase, hence of `(4/5) T` (the proper time, the rate being `4/5` of the rest
  splitting `16/Q` to `10⁻⁶/k`), read at a supplied flow time; it is not a reading of the
  meeting's time as the linear coupling's clock gives.
* **The law depends on the clock**: `zmLaw` is taken at the amplitude `2 A₀` of this clock's
  alignment, between `1.98` and `2`. It has zero mean at that amplitude only.
* **The run is at least `25` times shorter than UD-329's** (`τ ≤ 200`); the packets and
  their tails are the family's, unchanged. Lighter tails for the long run are not built.
* For `n π ≤ R T < (n + 1/4) π` the count is not decided. The profile `−8/Q`, the start
  `27/100` and `D` are supplied. On the fibre where the pointers' profiles vanish, from a
  product ray; flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-12, UO-18, UD-329, UD-426, UD-438, UD-445,
UD-453, UD-454, UD-467, UD-471); `RecordLayer/EvenZeroMeanCount.lean`
(`coincLawFlow_even_zeroMean_count`, `isTickCount_even_zeroMean`);
`RecordLayer/EvenZeroMeanTicks.lean` (`zmLaw_lipschitz`); `RecordLayer/ZeroMeanClock.lean`
(`torus_oddPlus_clock_reading`); `RecordLayer/FamilyDeviceClassCount.lean`
(`torus_family_device_class_count_long`); `RecordLayer/ZeroMeanLaw.lean` (`zmLaw`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Clock

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} {a b : ℕ}
  (e₁ : (ι → ZMod L) × S ≃ Fin (a + 1)) (e₂ : ((ι → ZMod L) × S) × Fin 2 ≃ Fin (b + 1))
  {f g : ℝ → ℝ}
  {G₁ : Matrix (((ι → ZMod L) × S) × (((ι → ZMod L) × S) × Fin 2))
    (((ι → ZMod L) × S) × (((ι → ZMod L) × S) × Fin 2)) ℂ}

/-- ★★★ **A clock on the torus read through the even law of zero mean: the exact count while
the gate is open.** The carriers, the gate and the boxes of `torus_oddPlus_clock_reading`, the
last pointer coupled through `zmLaw` at the clock's own amplitude `2 A₀`, Lipschitz with
constant `K` on `[−2, 2]`. With `R` the levels' splitting, `z` the derivative of the last
pointer's profile, `B = (z/R) (2A₀)²/12` and `δ = |z| K (2ε + η) T`, `T ≤ t_a`: under the six
conditions of `isTickCount_even_zeroMean` on the start, for `(n + 1/4) π ≤ R T < (n + 1) π`
the pointer's tick count at `T` is `n`. -/
theorem torus_even_zeroMean_clock_count (h : IsCliffordFamily α β) {e₀ : S → ℂ}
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
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, |x| ≤ 2 → |y| ≤ 2 →
      |zmLaw (2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) x
        - zmLaw (2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) y| ≤ K * |x - y|)
    -- the fibre
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    -- the boxes
    {w δ' δd : ι → ℝ} {c : ℝ → ι → ℝ} (hδd : ∀ i, 0 ≤ δd i)
    (hγd : ∀ i, Real.cos (δd i) < 1) (hδ' : ∀ i, δd i ≤ δ' i)
    (hγ : ∀ i, Real.cos (δ' i) < 1) (hw : ∀ i, 2 * δ' i ≤ w i)
    (hwπ : ∀ i, w i + 2 * δ' i ≤ Real.pi)
    {η ε ta T : ℝ} (hε0 : 0 ≤ ε)
    (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ' i)) ta
      + (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) ta
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) ta) / 2 ≤ ε)
    (hta : 0 ≤ ta) (hTa : T ≤ ta)
    (hη : 2 * ta * (flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
      * (4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * wsum)) ≤ η)
    (hlev0 : ∀ s, 0 ≤ s → s ≤ ta → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jd μ₀ kd i * s - c s i))
    (hlev1 : ∀ s, 0 ≤ s → s ≤ ta → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jd μ₁ kd i * s - c s i))
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s
          - (c s i + 2 * Real.pi * (x₀ i).val / L))
        < Real.cos (w i + 2 * δ' i))
    (h₁ : |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * T
      < rep ψ.1 - hg.deriv_periodic.lift ψ.2 / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
        * ((2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) ^ 2 / 12))
    (h₂ : rep ψ.1 - hg.deriv_periodic.lift ψ.2 / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
        * ((2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) ^ 2 / 12)
      + |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * T ≤ 1 / 6)
    (h₃ : 1 / 3 < rep ψ.1 + hg.deriv_periodic.lift ψ.2 / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
        * ((2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) ^ 2 / 12)
      - |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * T)
    (h₄ : rep ψ.1 + hg.deriv_periodic.lift ψ.2 / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
        * ((2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) ^ 2 / 12)
      + |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * T ≤ 5 / 6)
    (h₅ : 1 / 6 < rep ψ.1 - |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * T)
    (h₆ : rep ψ.1 + |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * T ≤ 1 / 3) {n : ℕ}
    (hcn : ((n : ℝ) + 1 / 4) * Real.pi ≤ (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd) * T)
    (hcn' : (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd) * T < ((n : ℝ) + 1) * Real.pi) :
    IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun t => coincLawFlow e₁ e₂ (latticeDiracHam (L := L) α β J μ)
          (deviceHamD (L := L) α β Jd μ₀ μ₁) G₁
          (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
            (shiftedDeviceSiteD (S := S) x₀)
            (fun k k' => ¬ torusNear L w k k') (levelSwap ((ι → ZMod L) × S)))
          (contDiff_zmLaw (2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd)) hf hg hc hcg t
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ hp)
              (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0))), θ), ψ)) T n := by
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
  have hmess : ∀ s, 0 ≤ s → s ≤ ta →
      1 - ∑ k ∈ torusArcBox L (fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s) δ',
          arenaObs (siteSel (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) k)
            (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
              (Projectivization.mk ℂ _ hp))
        ≤ flatTailD L J μ Nw wk (fun i => Real.cos (δ' i)) ta := fun s hs hstc =>
    (one_sub_sum_arenaObs_torusArcBox_flatPacket_le h he hn hμ lo hN hNL k₀ hwk0 hwk hγ hp
      hs).trans (flatTailD_mono hμ Nw hwk0 hγ1 hstc)
  have hbox : ∀ s, 0 ≤ s → s ≤ ta →
      1 - ∑ k ∈ torusArcBox L (fun i => c s i + 2 * Real.pi * (x₀ i).val / L) δ',
          arenaObs (siteSel (shiftedDeviceSiteD (S := S) x₀) k)
            (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) s)
              (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0)))
        ≤ (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) ta
          + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) ta) / 2 := by
    intro s hs0 hs
    rw [sum_arenaObs_siteSel_shiftedDeviceSiteD]
    have hb := one_sub_sum_arenaObs_torusArcBox_flatDevice_le (L := L) h he hn h0 h1 lod hNd
      hNdL kd hwd0 hwd hδd hγd hδ' hπ hs0 (hlev0 s hs0 hs) (hlev1 s hs0 hs)
    have m0 := flatTailD_mono (L := L) (J := Jd) h0 Nd hwd0 hγd hs
    have m1 := flatTailD_mono (L := L) (J := Jd) h1 Nd hwd0 hγd hs
    linarith
  refine coincLawFlow_even_zeroMean_count e₁ e₂
    (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
    (shiftedDeviceSiteD (S := S) x₀) (fun k k' => ¬ torusNear L w k k')
    (latticeDiracHam_isHermitian (L := L) h J μ) (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁)
    hG₁ (fun s' q => abs_arenaObs_siteSel_mul_levelSwap_le
      (fun p : (ι → ZMod L) × S => p.1 + x₀) s' q)
    (am := (2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd)) (by linarith) (by linarith) hK0 hK
    hf hg hc hcg (Projectivization.mk ℂ _ hp) _ hθ hψ hR hη0 hε0
    (fun u hu0 hua => ?_) (fun s hs0 hs => ?_) h₁ h₂ h₃ h₄ h₅ h₆ hcn hcn'
  · rw [arenaObs_levelSwap_flatDevice (L := L) (J := Jd) h he hn h0 h1 lod hNd hNdL u]
    have hb := abs_arenaObs_levelSwap_flatDevice_sub_le (L := L) (J := Jd) h he hn h0 h01 lod
      hNd hNdL kd hwsum u
    rw [abs_of_nonneg hu0] at hb
    have hmono : u * (flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
          * (4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * wsum))
        ≤ ta * (flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
          * (4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * wsum)) :=
      mul_le_mul_of_nonneg_right (hua.trans hTa) hE0
    rw [abs_le] at hb ⊢
    constructor <;> linarith [hb.1, hb.2]
  · obtain ⟨i, hi⟩ := hapart s hs0 (hs.trans hTa)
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
    linarith [hmess s hs0 (hs.trans hTa), hbox s hs0 (hs.trans hTa)]

end Clock

/-! ### The family, with values -/

section Count

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 8000000 in
/-- ★★★ **A clock of the family read through the even law of zero mean, with values.** The
lattice `L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`; the family's messenger `j` and a clock at the rate
`4/5` started at `Q k · cv`, meeting at `τ Q k`, `τ ≤ 200`; the gated pointer of profile
`−8/Q` started at `27/100` of a turn, coupled through `zmLaw` at the clock's amplitude. At
every flow time `T` up to `τ Q k (1 − 1/(D k))` with `(n + 1/4) π ≤ R T < (n + 1) π`, `R` the
levels' splitting, the pointer's tick count is `n`. -/
theorem torus_family_even_zeroMean_count {Q k τ D : ℕ} (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {μd r : ℝ} (hμ : 0 < μd) (hμlo : 1 / (1000 * (k : ℝ)) ≤ μd) {kd : Fin 3 → ℝ}
    (lod : Fin 3 → ℤ) (hkd : ∀ l, kd l = 2 * Real.pi * ((lod l : ℤ) : ℝ) / L)
    (hrl : 4 / 5 ≤ r) (hru : r ≤ 4 / 5)
    (hrate : r * (16 / (Q : ℝ)) ≤ latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd
      ∧ latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd
        ≤ (r + 1 / (10 ^ 6 * k)) * (16 / (Q : ℝ)))
    (rv : Fin 3 → ℝ)
    (hrv : ∀ i, |groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 μd kd i - rv i|
      ≤ 151 / (10 ^ 7 * k))
    (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ2 : τ ≤ 200) (hcv : ∀ l, rv l * τ = (cv l : ℝ))
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) {T' : ℝ}
    (hT' : T' ≤ (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (D * k)) {n : ℕ}
    (hn : ((n : ℝ) + 1 / 4) * Real.pi ≤ (latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd)
        * T')
    (hn' : (latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd) * T' < ((n : ℝ) + 1) *
        Real.pi) :
    IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 μd (μd + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          (contDiff_zmLaw (2 * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)))
          trainF_periodic (scaledTrainF_periodic (-(8 / (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (-(8 / (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famDevice_ne_zero hk hQ hL hμ lod))), arrivalFibre),
            ((((27 / 100 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) T' n := by
  have hτ : τ ≤ 6144 := hτ2.trans (by norm_num)
  obtain ⟨W, hDW, hW⟩ : ∃ W : ℕ, D ≤ W ∧ 1000 ≤ W :=
    ⟨max D 1000, le_max_left _ _, le_max_right _ _⟩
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
  have hτr5 : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hτr : (τ : ℝ) ≤ 6144 := hτr5
  have hτ0r : (0 : ℝ) < τ := by exact_mod_cast hτ0
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hDk : (0 : ℝ) < D * k := by positivity
  have hWr : (1000 : ℝ) ≤ W := by exact_mod_cast hW
  have hDWr : (D : ℝ) ≤ W := by exact_mod_cast hDW
  have hWk : (1000 : ℝ) ≤ W * k := by nlinarith
  set T : ℝ := (τ : ℝ) * Q * k with hT
  have hT0 : 0 < T := by positivity
  have hTW0 : (0 : ℝ) ≤ T / (W * k) := by positivity
  -- the rest splitting and the profile
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hΔQ : 16 / (Q : ℝ) * Q = 16 := by field_simp
  have hΔμ : 16 / (Q : ℝ) ≤ 1 / (10 ^ 12 * (k : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hQ0 (by positivity)]
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith
  have hΔ : 16 / (Q : ℝ) ≤ μd / (10 ^ 9 * k) := by
    have h1 : 1 / (10 ^ 12 * (k : ℝ) ^ 2) = 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) := by
      field_simp
      ring
    have h2 : 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) ≤ μd / (10 ^ 9 * k) :=
      div_le_div_of_nonneg_right hμlo (by positivity)
    linarith
  have hΔμ9 : 16 / (Q : ℝ) / μd ≤ 1 / 10 ^ 9 := by
    rw [div_le_iff₀ hμ]
    have : μd / (10 ^ 9 * k) ≤ μd / 10 ^ 9 :=
      div_le_div_of_nonneg_left hμ.le (by norm_num) (by nlinarith)
    have e : 1 / 10 ^ 9 * μd = μd / 10 ^ 9 := by ring
    linarith
  have hg0 : (0 : ℝ) < 16 / (10 * (Q : ℝ)) := by positivity
  have hgΔ : 16 / (10 * (Q : ℝ)) = 16 / (Q : ℝ) / 10 := by
    field_simp
  obtain ⟨hRlo, hRhi⟩ := hrate
  have hrΔl := mul_le_mul_of_nonneg_right hrl hΔ0.le
  have hrΔu := mul_le_mul_of_nonneg_right hru hΔ0.le
  have hR : 0 < latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
      - latticeED 2 (μd) (kd) := by linarith
  have hd6 : 1 / (10 ^ 6 * (k : ℝ)) ≤ 1 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hR81 : latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
      - latticeED 2 (μd) (kd) ≤ 81 / 100 * (16 / (Q : ℝ)) := by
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
  have hwd := abs_angleZD_window_le (L := L) (lod) (kd)
    hkd (famDevN k)
  -- the alignment
  obtain ⟨hAlo, hAhi⟩ := flatAlignD_mem (L := L) cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) hμ
    (by linarith : μd ≤ μd + 16 / (Q : ℝ))
    (lod) (Nw := fun _ : Fin 3 => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
  have hA99 : 99 / 100 ≤ flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k) := by
    refine le_trans ?_ hAlo
    rw [add_sub_cancel_left]
    have h4 : 0 ≤ 16 / (Q : ℝ) / μd := by positivity
    nlinarith
  -- the relative velocity and the site
  have hcosval : ∀ (θ : ℝ) (i : Fin 3),
      Real.cos (θ - 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
        = Real.cos (θ - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L) :=
    fun θ i => cos_sub_intCast_val _ θ
  have hrel : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
        - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
      = (groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (μd) (kd) i
            - rv i) * (Real.pi / 32768 * (s / (Q * k)))
        + rv i * (Real.pi / 32768 * (s / (Q * k) - τ)) := fun s i => by
    have e1a : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = Real.pi / 32768 * (cv i : ℝ) := by
      rw [hLr]
      push_cast
      field_simp
      ring
    have e1 : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = rv i * (Real.pi / 32768 * τ) := by
      rw [e1a, ← hcv i]
      ring
    rw [e1]
    linear_combination (groupVelD 2 (famMu k) (famMom k j) i
      - groupVelD 2 (μd) (kd) i) * hxs' s
  have hsplit : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - (2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
          + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
      = 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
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
  have hA0' : 0 ≤ flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k) :=
    le_trans (by norm_num) hA99
  have hta7 : T - T / (D * k) ≤ 7000 * Q * k := by
    have h1 : 0 ≤ T / (D * k) := by positivity
    have h2 : 0 ≤ T / (W * k) := by positivity
    linarith
  have hT'T : T' ≤ T := by
    have h1 : 0 ≤ T / (D * k) := by positivity
    linarith
  have hA2 : 9801 / 10000 ≤ (flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)) ^ 2 := by nlinarith [hA99]
  have hA2' : (flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)) ^ 2 ≤ 1 := by
          nlinarith [hAhi, hA0']
  have hA392 : (392 : ℝ) / 100 ≤ (2 * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)) ^ 2 := by nlinarith [hA2]
  have hz0 : (0 : ℝ) < 8 / (Q : ℝ) := by positivity
  have e8 : 8 / (Q : ℝ) = 16 / (Q : ℝ) / 2 := by ring
  have hτ200 : (τ : ℝ) ≤ 200 := by exact_mod_cast hτ2
  have hδe : 8 / (Q : ℝ) * 7 * (2 * (2 / (10 ^ 6 * k)) + 1 / (10 ^ 9 * k)) * T' ≤ 449 / 10000 := by
    have e : 8 / (Q : ℝ) * 7 * (2 * (2 / (10 ^ 6 * k)) + 1 / (10 ^ 9 * k)) * T
        = 56 * (4 / 10 ^ 6 + 1 / 10 ^ 9) * τ := by
      rw [hT]
      field_simp
      ring
    have h1 : 8 / (Q : ℝ) * 7 * (2 * (2 / (10 ^ 6 * k)) + 1 / (10 ^ 9 * k)) * T'
        ≤ 8 / (Q : ℝ) * 7 * (2 * (2 / (10 ^ 6 * k)) + 1 / (10 ^ 9 * k)) * T :=
      mul_le_mul_of_nonneg_left hT'T (by positivity)
    linarith
  have hq1 : 6249 / 10000 ≤ 8 / (Q : ℝ) / (latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
        - latticeED 2 (μd) (kd)) := by
    rw [le_div_iff₀ hR, e8]
    have := mul_le_mul_of_nonneg_right hd6 hΔ0.le
    linarith
  have hq2 : 8 / (Q : ℝ) / (latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
        - latticeED 2 (μd) (kd)) ≤ 5 / 8 := by
    rw [div_le_iff₀ hR, e8]
    linarith
  have hq0 : 0 ≤ 8 / (Q : ℝ) / (latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
        - latticeED 2 (μd) (kd)) := le_trans (by norm_num) hq1
  have eB : (2 * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)) ^ 2 / 12
      = (flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)) ^ 2 / 3 := by ring
  have hBlo : 2041 / 10000 ≤ 8 / (Q : ℝ) / (latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
        - latticeED 2 (μd) (kd))
      * ((2 * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)) ^ 2 / 12) := by
    rw [eB]
    have m := mul_le_mul hq1 (show (9801 / 10000 : ℝ) / 3 ≤ (flatAlignD (fun i : Fin 3 => pauli
        0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)) ^ 2 / 3 by linarith)
      (by norm_num) hq0
    linarith
  have hBhi : 8 / (Q : ℝ) / (latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
        - latticeED 2 (μd) (kd))
      * ((2 * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)) ^ 2 / 12) ≤ 2084 /
          10000 := by
    rw [eB]
    have m := mul_le_mul hq2 (show (flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)) ^ 2 / 3 ≤ (1 : ℝ) / 3
          by linarith)
      (by positivity) (by norm_num)
    linarith
  exact torus_even_zeroMean_clock_count e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := famMu k) (famMu_pos hk) (Jd := 2)
    (μ₀ := μd) (μ₁ := μd + 16 / (Q : ℝ)) hμ (by linarith) (G₁ := 0)
    Matrix.isHermitian_zero
    trainF_periodic (scaledTrainF_periodic (-(8 / (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (-(8 / (Q : ℝ))))
    (fastLo Q j) (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL)
    (famMom k j) (wk := fun _ => ((famN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (famPacket_ne_zero hk hQ hL j)
    (lod) (Nd := fun _ => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
    (kd) (wd := fun _ => ((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwd
    (wsum := 3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
    (fun m hm => by
      rw [Fin.sum_univ_three]
      linarith [hwd m hm 0, hwd m hm 1, hwd m hm 2])
    (famMovSite L Q k cv) hR
    (K := 7) (by norm_num) (zmLaw_lipschitz hA392)
    (θ := arrivalFibre)
    (ψ := ((((27 / 100 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (w := fun _ => Real.pi / (20000 * k)) (δ' := fun _ => Real.pi / (60000 * k))
    (δd := fun _ => Real.pi / (120000 * k))
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => hδ'd) (fun _ => hγ)
    (fun _ => hw2) (fun _ => hwπ)
    (η := 1 / (10 ^ 9 * k)) (ε := 2 / (10 ^ 6 * k))
    (ta := T - T / (D * k)) (T := T')
    (by positivity)
    (by
      have a1 := flatTailD_fam_le hk hQ hL hta0 hta7
      have a2 := flatTailD_famDev_le hk hQ hL (μ := μd) hμlo hta0 hta7
      have a3 := flatTailD_famDev_le hk hQ hL (μ := μd + 16 / (Q : ℝ))
        (by linarith) hta0 hta7
      have e : (2 : ℝ) / (10 ^ 6 * k) = 1 / (10 ^ 6 * k) + 1 / (10 ^ 6 * k) := by ring
      rw [e]
      linarith)
    hta0 hT'
    (by
      rw [add_sub_cancel_left]
      have hμ2 : 1 ≤ 10 ^ 6 * (k : ℝ) ^ 2 * μd ^ 2 := by
        have h1 : 1 ≤ 1000 * (k : ℝ) * μd := by
          have := mul_le_mul_of_nonneg_left hμlo (by positivity : (0 : ℝ) ≤ 1000 * k)
          have e : 1000 * (k : ℝ) * (1 / (1000 * k)) = 1 := by field_simp
          linarith
        nlinarith
      have h1 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / μd ^ 2
          ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2) := by
        rw [div_le_iff₀ (pow_pos hμ 2)]
        calc 4 * 2 ^ 2 * (16 / (Q : ℝ)) = 16 * (16 / (Q : ℝ)) * 1 := by ring
          _ ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2 * μd ^ 2) :=
              mul_le_mul_of_nonneg_left hμ2 (by positivity)
          _ = 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2) * μd ^ 2 := by ring
      have hn : ((famDevN k : ℕ) : ℝ) = 10 ^ 20 * (k : ℝ) ^ 3 := by
        unfold famDevN
        push_cast
        ring
      have h2 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / μd ^ 2
            * (3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
          ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2)
            * (3 * (10 ^ 20 * (k : ℝ) ^ 3 * (2 * Real.pi / L))) := by
        rw [hn]
        exact mul_le_mul h1 le_rfl (by positivity) (by positivity)
      have h3 := mul_le_mul hAhi h2 (by positivity) zero_le_one
      have h4 : 2 * (T - T / (D * k)) ≤ 2 * T := by linarith
      have h5 := mul_le_mul h4 h3 (mul_nonneg hA0' (by positivity)) (by positivity)
      refine h5.trans ?_
      have h6 : 2 * T * (1 * (16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2)
            * (3 * (10 ^ 20 * (k : ℝ) ^ 3 * (2 * Real.pi / L)))))
          = 2 * 16 * 16 * 10 ^ 6 * 3 * 10 ^ 20 * (τ : ℝ) * (2 * Real.pi / L * (k : ℝ) ^ 6) := by
        rw [hT]
        field_simp
      rw [h6, le_div_iff₀ (by positivity)]
      have h7 : 2 * Real.pi / L * (k : ℝ) ^ 6 * k ≤ 1 / 10 ^ 44 := by
        have : (k : ℝ) ^ 7 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hk1 (by norm_num)
        have e : 2 * Real.pi / L * (k : ℝ) ^ 6 * k = 2 * Real.pi / L * (k : ℝ) ^ 7 := by ring
        rw [e]
        nlinarith
      have h70 : 0 ≤ 2 * Real.pi / L * (k : ℝ) ^ 6 * k := by positivity
      have h9 := mul_le_mul hτr5 h7 h70 (by norm_num)
      nlinarith)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => by
      have hd := abs_groupVelD_levels_sub_le hμ
        (by linarith : μd ≤ μd + 16 / (Q : ℝ)) 2 (kd) i
      rw [abs_two, add_sub_cancel_left] at hd
      have hd' : |groupVelD 2 (μd + 16 / (Q : ℝ)) (kd) i
          - groupVelD 2 (μd) (kd) i| ≤ 4 / (10 ^ 9 * k) := by
        refine hd.trans ?_
        rw [div_le_iff₀ hμ]
        have : 4 / (10 ^ 9 * k) * μd = 4 * (μd / (10 ^ 9 * k)) := by ring
        linarith
      have hxs1 : 2 * Real.pi / (L : ℝ) * s ≤ 1 := by
        rw [hxs' s]
        have : s / ((Q : ℝ) * k) ≤ 7000 := by
          rw [div_le_iff₀ hQk]
          linarith
        nlinarith
      have hxs0 : 0 ≤ 2 * Real.pi / (L : ℝ) * s := mul_nonneg hx0.le hs0
      show Real.cos (Real.pi / (60000 * k) - Real.pi / (120000 * k))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (μd + 16 / (Q : ℝ)) (kd) i * s
          - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s)
      rw [← Real.cos_abs (2 * Real.pi / L * groupVelD 2 (μd + 16 / (Q : ℝ))
          (kd) i * s - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by
        have : 0 ≤ Real.pi / (120000 * k) := by positivity
        have : Real.pi / (60000 * k) ≤ Real.pi / 60000 :=
          div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
        linarith) ?_
      rw [show 2 * Real.pi / L * groupVelD 2 (μd + 16 / (Q : ℝ)) (kd) i * s
            - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
          = 2 * Real.pi / L * s * (groupVelD 2 (μd + 16 / (Q : ℝ)) (kd) i
            - groupVelD 2 (μd) (kd) i) by ring, abs_mul, abs_of_nonneg hxs0]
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
      obtain ⟨h1, h2⟩ := fam_apart_bound hk1 (hrv i₀) (hcv i₀) hτ0r hτr
        hci hD1r hap hy0 hy
      show Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i₀ * s
          - (2 * Real.pi / L * groupVelD 2 (μd) (kd) i₀ * s
            + 2 * Real.pi * ((famMovSite L Q k cv i₀).val : ℝ) / L))
        < Real.cos (Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)))
      rw [hsplit, hcosval, hrel s i₀, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (famMom k j) i₀ - groupVelD 2 (μd) (kd) i₀
            - rv i₀) * (Real.pi / 32768 * (s / (Q * k)))
          + rv i₀ * (Real.pi / 32768 * (s / (Q * k) - τ)))]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) h2 h1⟩)
    (by
      rw [scaledTrainF_deriv_lift_zero, neg_neg, abs_of_pos hz0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, neg_neg, abs_of_pos hz0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, neg_neg, abs_of_pos hz0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, neg_neg, abs_of_pos hz0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, neg_neg, abs_of_pos hz0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, neg_neg, abs_of_pos hz0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith)
    hn hn'

end Count

end CSD.RecordLayer

end
