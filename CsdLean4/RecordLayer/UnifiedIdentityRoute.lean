/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedIdentityReadout
public import CsdLean4.RecordLayer.UnifiedTorusMovingChart
public import CsdLean4.RecordLayer.UnifiedTorusFamilyEther

/-!
# The route with its clocks read on the identity, with values: the counts are rejected

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, forty-seventh brick: values for the
couplings comparison of obligation UO-18 (UD-357, the author's decision of 2026-12-10). No new
assumption.

The run is UD-329's with one change: the last pointer is coupled to the gate times the
**identity** in place of the gate times the clock's level swap (UA-12). The lattice of UD-321:
three axes, `L = 65536 Q` sites per axis, `Q ≥ 10⁴⁰`, hop `J = 2`. The messenger is UD-321's
first (speed `4` within `148/10⁷`), started at the origin. The clock is UD-329's flat two-level
device (speed `12/5` within `3/10⁷`), started `2048 m Q` sites ahead on the first axis: for
`m = 3` the start `6144 Q` of UD-333's first clock, met at the flow time `3840 Q`; for `m = 4`
the start `8192 Q` of UD-329's clock, met at `5120 Q`. These are the moving group's clocks `0`
and `4` (`movPlaces Q`), `2560 Q` apart in its frame. The pointer is UD-329's: profile
`(16/(10 Q)) trainF`, start `(1/12, 0)`, gate "not within `π/20000`".

* ★★ `torus_identity_clock_reading` — the general count: a Dirac messenger, the flat device at
  `x₀`, the pointer on the gate times the identity. Its count on `[t_b, t_c]` is `κ t_a` within
  the gate's bound, `κ = −2z`. The device's levels enter through its place only;
* `idSite`, `idTick`, `idRun` — the start `2048 m Q`, the flow time `10 Q/32` of one turn of
  the pointer, the run;
* ★★★ `torus_identity_clock_instance` — for `m = 3, 4`, at every reading time within
  `1280 m Q/20000` of the meeting time `1280 m Q` the pointer has a tick count `N` with
  `|N · 10 Q/32 − 1280 m Q| ≤ 15 Q`: the count reads the **flow time** of the meeting, not
  `4/5` of it (UD-329: `4096 Q` at `5120 Q`);
* ★★★ `torus_identity_route_rejected` — the two runs have counts `N_A` at `3840 Q` and `N_B` at
  `5120 Q`, and for any readings of the moving group whose values at the clocks `0` and `4` are
  the route's own `movReading Q (N · 10 Q/32) c₀` (UD-334, `c₀ = 6, 8`), no point of the
  group's chart fits them within `400 Q`.

## Exact scope

* **One change from the run that passes.** Lattice, messenger, clock carrier, start sites,
  gate, pointer profile and the reading formula `movReading` (the factor `4` and the offsets
  `(3/4) c₀ · 1024 Q`, both supplied) are those of UD-329, UD-333 and UD-334, whose level-swap
  counts fit a chart. Only the coupled operator differs.
* **The tick is the pointer's own turn `10 Q/32`** in flow time, since no level is read; a
  resting clock read the same way has the same tick.
* **The readings are not literally `IsEtherArrival`'s** (UD-348), which places the clocks
  uncontracted (`19200 Q`, `25600 Q`). Here the starts are the contracted ones the route uses
  and the readings are near `10752 Q` and `14336 Q`: their spread `3584 Q` exceeds the
  separation `2560 Q`, which is what the five-clock check rejects.
* **Two runs, one for each clock on the axis**; the other three clocks are not run, and the
  check needs only these two. One configuration, not a family; flow times (UA-7); the fibres
  where both profiles vanish; product rays.
* **UO-18 is not met**: this completes the couplings comparison for the identity coupling in
  one configuration. Other couplings and the rate-law comparison are not begun.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-7, UA-12, UO-18, UD-329, UD-333, UD-334, UD-348,
UD-357); `RecordLayer/UnifiedIdentityReadout.lean` (`coincFlow_gated_identity`);
`RecordLayer/UnifiedTorusMovingClock.lean` (`torus_moving_clock_reading`,
`shiftedDeviceSiteD`); `RecordLayer/UnifiedTorusMovingClockInstance.lean`
(`torus_moving_clock_instance`); `RecordLayer/UnifiedTorusMovingChart.lean` (`movReading`,
`torus_moving_group_chart`); `RecordLayer/UnifiedTorusFamilyEther.lean`
(`not_fitsFive_of_spread`); `RecordLayer/SchrodingerAxisInstance.lean`
(`torus_schr_route_rejected`, the dispersion comparison's counterpart).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The general count -/

section Reading

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} {a b : ℕ}
  (e₁ : (ι → ZMod L) × S ≃ Fin (a + 1)) (e₂ : ((ι → ZMod L) × S) × Fin 2 ≃ Fin (b + 1))
  {f g : ℝ → ℝ}
  {G₁ : Matrix (((ι → ZMod L) × S) × (((ι → ZMod L) × S) × Fin 2))
    (((ι → ZMod L) × S) × (((ι → ZMod L) × S) × Fin 2)) ℂ}

/-- ★★ **A moving device read on the identity counts the flow time.** The messenger, the
device, the place and the gate of `torus_moving_clock_reading`, with the last pointer coupled
to the gate times the identity. Under the same conditions on the boxes, at every flow time of
`[t_b, t_c]` the pointer has a tick count `N` with
`|2π N − 2π κ t_a| ≤ 2π (6|z| (t_b − t_a) + 7/2)`, `κ = −2z`. -/
theorem torus_identity_clock_reading (h : IsCliffordFamily α β) {e₀ : S → ℂ}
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
    (hwd : ∀ m ∈ boxWindowD lod Nd, ∀ j, |angleZD L m j - kd j| ≤ wd j)
    (x₀ : ι → ZMod L)
    -- the fibre
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hz : hg.deriv_periodic.lift ψ.2 < 0)
    -- the boxes
    {w δ' δd : ι → ℝ} {c : ℝ → ι → ℝ} (hδd : ∀ i, 0 ≤ δd i)
    (hγd : ∀ i, Real.cos (δd i) < 1) (hδ' : ∀ i, δd i ≤ δ' i)
    (hγ : ∀ i, Real.cos (δ' i) < 1) (hw : ∀ i, 2 * δ' i ≤ w i)
    (hwπ : ∀ i, w i + 2 * δ' i ≤ Real.pi)
    {ε ta tb tc : ℝ} (hε0 : 0 ≤ ε)
    (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ' i)) tc
      + (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2 ≤ ε)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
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
    (h₁ : 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta < rep ψ.1)
    (h₂ : rep ψ.1 + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta ≤ 1 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincFlow e₁ e₂ (latticeDiracHam (L := L) α β J μ)
            (deviceHamD (L := L) α β Jd μ₀ μ₁) G₁
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
              (shiftedDeviceSiteD (S := S) x₀)
              (fun k k' => ¬ torusNear L w k k')
              (1 : Matrix (((ι → ZMod L) × S) × Fin 2) (((ι → ZMod L) × S) × Fin 2) ℂ))
            hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ hp)
                (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                  h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0))), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - 2 * Real.pi * (-2 * hg.deriv_periodic.lift ψ.2) * ta|
            ≤ 2 * Real.pi * (6 * |hg.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
  have h1 : 0 < μ₁ := lt_of_lt_of_le h0 h01
  have hδ'0 : ∀ i, 0 ≤ δ' i := fun i => (hδd i).trans (hδ' i)
  have hπ : ∀ i, δ' i ≤ Real.pi := fun i => by linarith [hδ'0 i, hw i, hwπ i]
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hδ'0 i, hw i]
  have hwπ' : ∀ i, w i ≤ Real.pi := fun i => by linarith [hδ'0 i, hwπ i]
  have hγ1 : ∀ i, (fun i => Real.cos (δ' i)) i < 1 := hγ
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
  refine coincFlow_gated_identity e₁ e₂ (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
    (shiftedDeviceSiteD (S := S) x₀) (fun k k' => ¬ torusNear L w k k')
    (latticeDiracHam_isHermitian (L := L) h J μ) (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁)
    hG₁ hf hg hc hcg (Projectivization.mk ℂ _ hp) _ hθ hψ hz hε0 hta hab hbc
    (fun s hs0 hs => ?_) (fun s hbs hs => ?_) hsmall h₁ h₂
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

end Reading

/-! ### The instance -/

section Instance

variable {L : ℕ} [NeZero L] {a b : ℕ}
  (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
  (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))

/-- The place of the clock at the start: `2048 m Q` sites along the first axis (`m = 3`:
UD-333's first clock; `m = 4`: UD-329's). -/
def idSite (L Q m : ℕ) : Fin 3 → ZMod L :=
  fun l => ((2048 * m * Q * (if l = 0 then 1 else 0) : ℕ) : ZMod L)

/-- The flow time of one turn of the instance's pointer on the identity: `10 Q/32`. -/
def idTick (Q : ℕ) : ℝ := 10 * (Q : ℝ) / 32

/-- **The run of one clock of the instance**: UD-329's run from the start `2048 m Q`, the last
pointer on the gate times the identity. -/
def idRun {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) (m : ℕ) (t : ℝ) :
    EchoSigma (a * (b + 1) + b) :=
  coincFlow e₁ e₂
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
    (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
      (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (idSite L Q m))
      (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
      (1 : Matrix (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2)
        (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2) ℂ))
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) t
    ((idxArenaEquiv (prodIdx e₁ e₂)
      (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
        (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

set_option maxHeartbeats 1600000 in
/-- ★★★ **A moving clock read on the identity counts the flow time.** The run of UD-329 from
the start `2048 m Q`, `m = 3, 4`, with the pointer on the gate times the identity: the
messenger reaches the clock at the flow time `1280 m Q`, and at any reading time within
`1280 m Q/20000` of it the pointer has a tick count `N` whose product with its turn `10 Q/32`
is within `15 Q` of `1280 m Q`. -/
theorem torus_identity_clock_instance {Q m : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (hm3 : 3 ≤ m) (hm4 : m ≤ 4) {t : ℝ}
    (ht1 : 1280 * (m : ℝ) * Q - 1280 * m * Q / 20000 ≤ t)
    (ht2 : t ≤ 1280 * (m : ℝ) * Q + 1280 * m * Q / 20000) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (idRun e₁ e₂ hQ hL m) t N
      ∧ |(N : ℝ) * idTick Q - 1280 * m * Q| ≤ 15 * Q := by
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
  have hg0 : (0 : ℝ) < 16 / (10 * (Q : ℝ)) := by positivity
  have hgΔ : 16 / (10 * (Q : ℝ)) = 16 / (Q : ℝ) / 10 := by
    field_simp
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
  obtain ⟨N, hN, hb⟩ := torus_identity_clock_reading e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := fastMu) fastMu_pos (Jd := 2) (μ₀ := movMu)
    (μ₁ := movMu + 16 / (Q : ℝ)) hμ (by linarith [show (0 : ℝ) ≤ 16 / (Q : ℝ) by positivity])
    (G₁ := 0) Matrix.isHermitian_zero
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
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
    (idSite L Q m)
    (θ := arrivalFibre) (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (w := fun _ => Real.pi / 20000) (δ' := fun _ => Real.pi / 60000)
    (δd := fun _ => Real.pi / 120000)
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => by linarith) (fun _ => hγ)
    (fun _ => by linarith) (fun _ => by linarith)
    (ε := 2 / 10 ^ 6) (ta := 1280 * m * Q - 1280 * m * Q / 1500)
    (tb := 1280 * m * Q - 1280 * m * Q / 20000) (tc := 1280 * m * Q + 1280 * m * Q / 20000)
    (by norm_num)
    (by
      have a1 := flatTailD_fast_le hL hQ htc7
      have a2 := flatTailD_mov_le hL hQ (μ := movMu) hμlo htc7
      have a3 := flatTailD_mov_le hL hQ (μ := movMu + 16 / (Q : ℝ))
        (by linarith [show (0 : ℝ) ≤ 16 / (Q : ℝ) by positivity]) htc7
      linarith)
    hta0 (by nlinarith) (by nlinarith)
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
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6)
            * (1280 * m * Q + 1280 * m * Q / 20000 - (1280 * m * Q - 1280 * m * Q / 20000))
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (1280 / 10000)) * m := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6) * (1280 * m * Q - 1280 * m * Q / 1500)
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (1280 * 1499 / 1500)) * m := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6) * (1280 * m * Q - 1280 * m * Q / 1500)
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (1280 * 1499 / 1500)) * m := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      linarith)
    t ht1 ht2
  refine ⟨N, hN, ?_⟩
  rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0] at hb
  have e : (N : ℝ) * (2 * Real.pi) - 2 * Real.pi * (-2 * -(16 / (10 * (Q : ℝ))))
        * (1280 * m * Q - 1280 * m * Q / 1500)
      = 2 * Real.pi * ((N : ℝ) - (-2 * -(16 / (10 * (Q : ℝ))))
        * (1280 * m * Q - 1280 * m * Q / 1500)) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hb
  have hb' := abs_le.1 (le_of_mul_le_mul_left hb (by positivity : (0 : ℝ) < 2 * Real.pi))
  have e2 : (N : ℝ) * idTick Q - 1280 * m * Q
      = ((N : ℝ) - (-2 * -(16 / (10 * (Q : ℝ)))) * (1280 * m * Q - 1280 * m * Q / 1500))
        * (10 * Q / 32) - 1280 * m * Q / 1500 := by
    unfold idTick
    field_simp
    ring
  have e3 : (6 * (16 / (10 * (Q : ℝ)))
        * (1280 * m * Q - 1280 * m * Q / 20000 - (1280 * m * Q - 1280 * m * Q / 1500)) + 7 / 2)
        * (10 * Q / 32)
      = 3 * 1280 * (37 / 60000) * (m * Q) + 35 / 32 * Q := by
    field_simp
    ring
  have hp : (0 : ℝ) ≤ 10 * Q / 32 := by positivity
  have l1 := mul_le_mul_of_nonneg_right hb'.1 hp
  have l2 := mul_le_mul_of_nonneg_right hb'.2 hp
  rw [neg_mul, e3] at l1
  rw [e3] at l2
  rw [e2, abs_le]
  constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The route rejects the counts of clocks read on the identity.** On UD-321's lattice,
the two runs of `idRun` for the moving group's clocks on the axis (started `6144 Q` and
`8192 Q` sites ahead: the places `0` and `4` of `movPlaces Q`) have tick counts `N_A` at the
flow time `3840 Q` and `N_B` at `5120 Q`; and for any readings of the group whose values at
those two clocks are the route's `movReading` of the counts times the pointer's turn `10 Q/32`,
no point of the group's chart fits them within `400 Q`. -/
theorem torus_identity_route_rejected {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q) :
    ∃ NA NB : ℕ,
      IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (idRun e₁ e₂ hQ hL 3) (3840 * Q) NA
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (idRun e₁ e₂ hQ hL 4) (5120 * Q) NB
      ∧ ∀ (σ : Fin 5 → ℝ) (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
          σ 0 = movReading Q ((NA : ℝ) * idTick Q) 6 →
          σ 4 = movReading Q ((NB : ℝ) * idTick Q) 8 →
          ¬ FitsFive (movPlaces (Q : ℝ)) σ (400 * Q) T y := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  obtain ⟨NA, hNA, hA⟩ := torus_identity_clock_instance e₁ e₂ (m := 3) hL hQ le_rfl
    (by norm_num) (t := 3840 * Q) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨NB, hNB, hB⟩ := torus_identity_clock_instance e₁ e₂ (m := 4) hL hQ (by norm_num)
    le_rfl (t := 5120 * Q) (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨NA, NB, hNA, hNB, fun σ T y h0 h4 => ?_⟩
  push_cast at hA hB
  have aA := abs_le.1 hA
  have aB := abs_le.1 hB
  refine not_fitsFive_of_spread (i := 0) (j := 4) ?_
  rw [norm_movPlaces_four_sub_zero hQ0.le, h0, h4]
  unfold movReading
  linarith [aA.1, aA.2, aB.1, aB.2]

end Instance

end CSD.RecordLayer

end
