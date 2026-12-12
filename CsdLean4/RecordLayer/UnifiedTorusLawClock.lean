/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedLawGate
public import CsdLean4.RecordLayer.UnifiedTorusMovingClock

/-!
# A moving clock on the torus read through an odd law: the count

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, fifty-second brick: UD-362's gated
count for the route's carriers (a flat messenger packet of the lattice Dirac field and the
flat device, UD-325 and UD-328), for the rate-law comparison of obligation UO-18. No new
assumption.

* ★★ `torus_moving_gate_law_reading` — `torus_moving_gate_reading` (UD-325) for
  `coincLawFlow`: the messenger's and the second carrier's boxes give the weights, and the
  second carrier's own reading `−2⟨Y⟩` is within `η` of `−a sin(R u)` up to `t_a`;
* ★★★ `torus_moving_clock_law_reading` — **a moving clock's count through an odd Lipschitz
  law**: the second carrier is the flat device placed at `x₀`, `Y` the level swap. Its own
  reading is `2 A₀ sin(R u)` within `2 t_a A₀ · 4J² (μ₁ − μ₀)/μ₀² · w`, `R` the splitting of
  its levels at the centre of its window and `A₀` their alignment. At every flow time of
  `[t_b, t_c]` the pointer has a tick count `N` with
  `|2π N − R t_a| ≤ 2π (6 K |z| (t_b − t_a) + 7/2)`.

## Exact scope

* **No values here** (`RecordLayer/UnifiedTorusLawClockInstance.lean` has one run). The
  conditions on the angles, the smallness conditions and the six conditions of the thresholds
  on the profile `(−z/R) P` at the amplitude `2 A₀` are hypotheses.
* **The rate is the splitting `R = E¹(k_d) − E⁰(k_d)` in flow time**, as for the linear law
  (UD-328): the law enters through its profile and its Lipschitz constant only.
* **Odd, Lipschitz, `C^∞` laws, nonnegative on `[0, ∞)`.**
* **One messenger, one clock, one pointer; the fibres where both profiles vanish; a product
  ray; flow times.** The reading is of `t_a`. UO-18 is not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-12, UA-18, UO-18, UD-325, UD-328, UD-362);
`RecordLayer/UnifiedLawGate.lean` (`coincLawFlow`, `coincLawFlow_gated_reading`);
`RecordLayer/UnifiedTorusMovingGate.lean` (`torus_moving_gate_reading`);
`RecordLayer/UnifiedTorusMovingClock.lean` (`torus_moving_clock_reading`,
`shiftedDeviceSiteD`); `RecordLayer/UnifiedTorusDeviceSwing.lean`
(`arenaObs_levelSwap_flatDevice`, `abs_arenaObs_levelSwap_flatDevice_sub_le`, `flatAlignD`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

section Gate

variable {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} {a b : ℕ}
  (e₁ : (ι → ZMod L) × S ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f g : ℝ → ℝ}
  (τ : κ → ι → ZMod L) {C₀ : Matrix κ κ ℂ}
  {G₁ : Matrix (((ι → ZMod L) × S) × κ) (((ι → ZMod L) × S) × κ) ℂ} {Y : Matrix κ κ ℂ}
  {Φ : ℝ → ℝ}

/-- ★★ **The reading through an odd law for a second carrier in a moving box.** As
`torus_moving_gate_reading`, for `coincLawFlow` with a `C^∞` odd law, Lipschitz with constant
`K` and nonnegative on `[0, am]`: the second carrier's own reading `−2⟨Y⟩` is within `η` of
`−am sin(R u)` up to `t_a`. -/
theorem torus_moving_gate_law_reading (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦo : ∀ x, Φ (-x) = -Φ x) {K : ℝ}
    (hK : ∀ x y, |Φ x - Φ y| ≤ K * |x - y|) {am : ℝ} (ham : 0 ≤ am)
    (hΦp : ∀ x, 0 ≤ x → x ≤ am → 0 ≤ Φ x)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j)
    (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ) {wk : ι → ℝ} (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j)
    (hp : (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
      (unitAmpD L J μ (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    (q : GenArena κ) {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hz : hg.deriv_periodic.lift ψ.2 ≤ 0)
    {w δ : ι → ℝ} {y : ℝ → ι → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hγ : ∀ i, Real.cos (δ i) < 1)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi)
    {R c₁ d₁ η ε εc ta tb tc : ℝ} (hR : 0 < R) (hd : -1 < d₁) (hdc : d₁ ≤ c₁)
    (hc1 : c₁ ≤ 1) (hη : 0 ≤ η) (hε0 : 0 ≤ ε)
    (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ i)) tc + εc ≤ ε) (hta : 0 ≤ ta)
    (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hclock : ∀ u, 0 ≤ u → u ≤ ta →
      |-2 * arenaObs Y (arenaKick (idxFreeU hC u) q) - -(am * Real.sin (R * u))| ≤ η)
    (hbox : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (y s) δ, arenaObs (siteSel τ k) (arenaKick (idxFreeU hC s) q) ≤ εc)
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s - y s i) < Real.cos (w i + 2 * δ i))
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i,
      Real.cos (w i - 2 * δ i) ≤ Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s - y s i))
    (hsmall : 2 * K * |hg.deriv_periodic.lift ψ.2| * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta < rep ψ.1)
    (h₂ : rep ψ.1 + |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta ≤ 1 / 6)
    (h₃ : 1 / 6 < rep ψ.1 + -hg.deriv_periodic.lift ψ.2 / R * lawProfile Φ am c₁
      - |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta)
    (h₄ : rep ψ.1 + -hg.deriv_periodic.lift ψ.2 / R * lawProfile Φ am c₁
      + |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta ≤ 1 / 3)
    (h₅ : 1 / 3 < rep ψ.1 + -hg.deriv_periodic.lift ψ.2 / R * lawProfile Φ am d₁
      - |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta)
    (h₆ : rep ψ.1 + -hg.deriv_periodic.lift ψ.2 / R * lawProfile Φ am (-1)
      + |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta ≤ 5 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincLawFlow e₁ e₂ (latticeDiracHam (L := L) α β J μ) C₀ G₁
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
              (fun k k' => ¬ torusNear L w k k') Y) hΦ hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ hp) q), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - R * ta|
            ≤ 2 * Real.pi
              * (6 * K * |hg.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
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
  obtain ⟨-, Nb, -, -, -, -, -, hwin⟩ := coincLawFlow_gated_reading e₁ e₂
    (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ (fun k k' => ¬ torusNear L w k k')
    (latticeDiracHam_isHermitian (L := L) h J μ) hC hG₁ hY hΦ hΦo hK ham hΦp hf hg hc hcg
    (Projectivization.mk ℂ _ hp) q hθ hψ hz (ε := ε) hR hd hdc hc1 hη hε0 hta hab hbc hclock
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
    hsmall h₁ h₂ h₃ h₄ h₅ h₆
  intro t hbt htc
  obtain ⟨N, hN', -, -, hbound⟩ := hwin t hbt htc
  exact ⟨N, hN', hbound⟩

end Gate

section Clock

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} {a b : ℕ}
  (e₁ : (ι → ZMod L) × S ≃ Fin (a + 1)) (e₂ : ((ι → ZMod L) × S) × Fin 2 ≃ Fin (b + 1))
  {f g : ℝ → ℝ}
  {G₁ : Matrix (((ι → ZMod L) × S) × (((ι → ZMod L) × S) × Fin 2))
    (((ι → ZMod L) × S) × (((ι → ZMod L) × S) × Fin 2)) ℂ} {Φ : ℝ → ℝ}

/-- ★★★ **A moving clock's count through an odd Lipschitz law.** The carriers, the gate and
the boxes of `torus_moving_clock_reading`, with the last pointer coupled to the gate times the
level swap through a `C^∞` odd law `Φ`, Lipschitz with constant `K` and nonnegative on
`[0, ∞)`, the last pointer's profile having the derivative `z ≤ 0`. With `A₀` the alignment of
the device's levels, `R = E¹(k_d) − E⁰(k_d)` their splitting, and `η` at least
`2 t_a A₀ · 4J² (μ₁ − μ₀)/μ₀² · w`: under the six conditions of the thresholds on the profile
`(−z/R) P` at the amplitude `2 A₀`, with the error `|z| K (2ε + η) t_a`, at every flow time of
`[t_b, t_c]` the pointer has a tick count `N` with
`|2π N − R t_a| ≤ 2π (6 K |z| (t_b − t_a) + 7/2)`. -/
theorem torus_moving_clock_law_reading (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) {Jd μ₀ μ₁ : ℝ}
    (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁) (hG₁ : G₁.IsHermitian)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦo : ∀ x, Φ (-x) = -Φ x) {K : ℝ}
    (hK : ∀ x y, |Φ x - Φ y| ≤ K * |x - y|) (hΦp : ∀ x, 0 ≤ x → 0 ≤ Φ x)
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
    (hz : hg.deriv_periodic.lift ψ.2 ≤ 0)
    -- the boxes
    {w δ' δd : ι → ℝ} {c : ℝ → ι → ℝ} (hδd : ∀ i, 0 ≤ δd i)
    (hγd : ∀ i, Real.cos (δd i) < 1) (hδ' : ∀ i, δd i ≤ δ' i)
    (hγ : ∀ i, Real.cos (δ' i) < 1) (hw : ∀ i, 2 * δ' i ≤ w i)
    (hwπ : ∀ i, w i + 2 * δ' i ≤ Real.pi)
    {c₁ d₁ η ε ta tb tc : ℝ} (hd : -1 < d₁) (hdc : d₁ ≤ c₁) (hc1 : c₁ ≤ 1) (hε0 : 0 ≤ ε)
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
    (hsmall : 2 * K * |hg.deriv_periodic.lift ψ.2| * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta < rep ψ.1)
    (h₂ : rep ψ.1 + |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta ≤ 1 / 6)
    (h₃ : 1 / 6 < rep ψ.1 + -hg.deriv_periodic.lift ψ.2
        / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
        * lawProfile Φ (2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) c₁
      - |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta)
    (h₄ : rep ψ.1 + -hg.deriv_periodic.lift ψ.2
        / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
        * lawProfile Φ (2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) c₁
      + |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta ≤ 1 / 3)
    (h₅ : 1 / 3 < rep ψ.1 + -hg.deriv_periodic.lift ψ.2
        / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
        * lawProfile Φ (2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) d₁
      - |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta)
    (h₆ : rep ψ.1 + -hg.deriv_periodic.lift ψ.2
        / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
        * lawProfile Φ (2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) (-1)
      + |hg.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta ≤ 5 / 6) :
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
        ∧ |(N : ℝ) * (2 * Real.pi) - (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd) * ta|
            ≤ 2 * Real.pi
              * (6 * K * |hg.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
  have h1 : 0 < μ₁ := lt_of_lt_of_le h0 h01
  obtain ⟨-, hA0, -⟩ := flatCoherenceD_zero_eq (L := L) h he hn (J := Jd) h0 h1 lod hNd hNdL
  have hπ : ∀ i, δ' i ≤ Real.pi := fun i => by linarith [hδd i, hδ' i, hw i, hwπ i]
  have hδ'0 : ∀ i, 0 ≤ δ' i := fun i => (hδd i).trans (hδ' i)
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
  refine torus_moving_gate_law_reading e₁ e₂ (shiftedDeviceSiteD (S := S) x₀) h he hn hμ
    (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) hG₁
    (fun s' q => abs_arenaObs_siteSel_mul_levelSwap_le
      (fun p : (ι → ZMod L) × S => p.1 + x₀) s' q)
    hΦ hΦo hK (am := 2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) (by linarith)
    (fun x hx _ => hΦp x hx) hf hg hc hcg lo hN hNL k₀ hwk0 hwk hp _ hθ hψ hz hδ'0 hγ hw hwπ
    (y := fun s i => c s i + 2 * Real.pi * (x₀ i).val / L) hR hd hdc hc1 hη0 hε0 hε hta hab
    hbc (fun u hu0 hua => ?_) (fun s hs0 hs => ?_) hapart hnear hsmall h₁ h₂ h₃ h₄ h₅ h₆
  · -- the device's own reading
    rw [arenaObs_levelSwap_flatDevice (L := L) (J := Jd) h he hn h0 h1 lod hNd hNdL u]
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
  · -- the place
    rw [sum_arenaObs_siteSel_shiftedDeviceSiteD]
    have hb := one_sub_sum_arenaObs_torusArcBox_flatDevice_le (L := L) h he hn h0 h1 lod hNd
      hNdL kd hwd0 hwd hδd hγd hδ' hπ hs0 (hlev0 s hs0 hs) (hlev1 s hs0 hs)
    have m0 := flatTailD_mono (L := L) (J := Jd) h0 Nd hwd0 hγd hs
    have m1 := flatTailD_mono (L := L) (J := Jd) h1 Nd hwd0 hγd hs
    linarith

end Clock

end CSD.RecordLayer

end
