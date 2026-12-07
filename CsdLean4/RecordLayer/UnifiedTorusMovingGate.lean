/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusGate

/-!
# The gate on the torus for a clock that moves

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, thirteenth brick: statement S2 of
[`specs/unified-m7-feasibility.md`](../../specs/unified-m7-feasibility.md) §5 (a moving
observer's count), obligations UO-17 and UO-29; the record side of `RecordLayer/ReceptionChart.lean`
(UD-323). No new assumption beyond UA-18.

`torus_gate_reading` (UD-313) reads a messenger's arrival at a second carrier that stays in
one box of the torus. A clock of a moving group does not stay. Here the second carrier's box
has a centre `y s` that depends on the flow time, and the conditions "apart" and "near"
compare the messenger's predicted angles with that centre at the same flow time. The proof is
that of `torus_gate_reading`, whose weights (`torusGate_le`, `torusGate_not_le`) hold for any
two centres; both theorems are kept because the fixed box is the form the resting clocks use.

* ★★★ `torus_moving_gate_reading` — **the reading for a second carrier in a moving box.**
  If the second carrier keeps all but `ε_c` of its weight in the box about `y s` at every
  flow time `s ≤ t_c`, the messenger's predicted angle is more than `w i + 2δ i` from `y s i`
  on some axis up to `t_a` and within `w i − 2δ i` on every axis on `[t_b, t_c]`, the pointer
  has at every flow time of `[t_b, t_c]` a tick count `N` with
  `|2π N − R t_a| ≤ 2π (6|z| (t_b − t_a) + 7/2)`;
* ★★★ `torus_moving_aimed_reading` — **a messenger and a moving clock that meet.** The
  second carrier's box moves at the angular rates `cu i` and is at the messenger's predicted
  angles at the flow time `T`. The conditions are then inequalities on the times, with the
  relative rates `(2π/L) v_i − cu i` in place of the messenger's;
* ★★ `count_mul_rest_tick_sub_le` — **the count against the dilated time.** If the swing's
  rate is `R = λ R₀`, the count times the rest tick `2π/R₀` is within the bound over `R₀` of
  `λ t_a`.

## Exact scope

* **The moving clock is not exhibited.** That the second carrier keeps its weight in a box
  moving at the rates `cu` (`hbox`), and that its reading of `Y` swings at the rate `R`
  (`hclock`), are hypotheses on any carrier with a site map to the torus. A two-level packet
  of the lattice Dirac field that meets them, with `R` the splitting at its momentum
  (UD-235, UD-238), is owed. Until then no dilated count is a theorem about a flow of an
  exhibited clock.
* **`R = λ R₀` is a hypothesis of the last statement**, and `λ` is any number there. That
  `λ` is `√(1 − |u|²)` for the clock's velocity `u` is UD-238's, within its errors.
* **The reading is of `t_a`**, the last flow time at which the boxes are apart on one axis,
  not of the meeting time `T`; the relative rate is the messenger's less the clock's, in
  the lattice's frame.
* **One messenger, one clock, one pointer; the fibres where both profiles vanish; a product
  ray; the window closes**, as in UD-313. All times are flow times (UA-7). UO-17 and UO-29
  are not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-18, UO-17, UO-29, UD-235, UD-238, UD-313, UD-323);
`specs/unified-m7-feasibility.md` (§5 S2, §6 item 2); `RecordLayer/UnifiedTorusGate.lean`
(`torus_gate_reading`, `torusGate_le`, `torusGate_not_le`, `cos_le_cos_aimed`,
`cos_aimed_lt_cos`); `RecordLayer/UnifiedGatedReading.lean` (`coincFlow_gated_reading`);
`RecordLayer/ReceptionChart.lean` (`reception_chart_boostD`);
`CV/DiracClockDilationD.lean` (`levelClockRateD_dilation`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-- ★★ **The count against the dilated time.** A count `N` within `B` of `R t_a` in angle,
with `R = λ R₀`: the count times the rest tick `2π/R₀` is within `B/R₀` of `λ t_a`. -/
theorem count_mul_rest_tick_sub_le {N R R₀ lam ta B : ℝ} (hR₀ : 0 < R₀) (hR : R = lam * R₀)
    (h : |N * (2 * Real.pi) - R * ta| ≤ B) :
    |N * (2 * Real.pi / R₀) - lam * ta| ≤ B / R₀ := by
  have e : N * (2 * Real.pi / R₀) - lam * ta = (N * (2 * Real.pi) - R * ta) / R₀ := by
    rw [hR]
    field_simp
  rw [e, abs_div, abs_of_pos hR₀]
  exact div_le_div_of_nonneg_right h hR₀.le

section Reading

variable {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} {a b : ℕ}
  (e₁ : (ι → ZMod L) × S ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f g : ℝ → ℝ}
  (τ : κ → ι → ZMod L) {C₀ : Matrix κ κ ℂ}
  {G₁ : Matrix (((ι → ZMod L) × S) × κ) (((ι → ZMod L) × S) × κ) ℂ} {Y : Matrix κ κ ℂ}

/-- ★★★ **The reading for a second carrier in a moving box.** As `torus_gate_reading`, with
the centre `y s` of the second carrier's box a function of the flow time: the second carrier
keeps all but `ε_c` of its weight in the box about `y s` at every `s ≤ t_c`, and the
messenger's predicted angle is compared with `y s` at the same flow time. -/
theorem torus_moving_gate_reading (h : IsCliffordFamily α β) {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀)
    (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian) (hYh : Y.IsHermitian) (hYs : ∀ i j, τ i ≠ τ j → Y i j = 0)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j)
    (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ) {wk : ι → ℝ} (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j)
    (hp : (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
      (unitAmpD L J μ (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    (q : GenArena κ) {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    {w δ : ι → ℝ} {y : ℝ → ι → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hγ : ∀ i, Real.cos (δ i) < 1)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi)
    {R A δ₀ ε εc ta tb tc : ℝ} (hR : 0 < R) (hA' : 0 < A) (hδ₀ : 0 ≤ δ₀) (hε0 : 0 ≤ ε)
    (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ i)) tc + εc ≤ ε) (hta : 0 ≤ ta)
    (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hclock : ∀ t, 0 ≤ t → t ≤ ta →
      |-2 * hg.deriv_periodic.lift ψ.2
            * (∫ s in (0 : ℝ)..t, arenaObs Y (arenaKick (idxFreeU hC s) q))
          - A * (1 - Real.cos (R * t))| ≤ δ₀)
    (hbox : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (y s) δ, arenaObs (siteSel τ k) (arenaKick (idxFreeU hC s) q) ≤ εc)
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s - y s i) < Real.cos (w i + 2 * δ i))
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i,
      Real.cos (w i - 2 * δ i) ≤ Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s - y s i))
    (hsmall : 2 * |hg.deriv_periodic.lift ψ.2| * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta < rep ψ.1)
    (h₂ : rep ψ.1 + (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta) ≤ 1 / 6)
    (h₃ : 1 / 3 < rep ψ.1 + 2 * A - (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta))
    (h₄ : rep ψ.1 + 2 * A + (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta) ≤ 5 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincFlow e₁ e₂ (latticeDiracHam (L := L) α β J μ) C₀ G₁
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
              (fun k k' => ¬ torusNear L w k k') Y) hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ hp) q), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - R * ta|
            ≤ 2 * Real.pi * (6 * |hg.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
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
  obtain ⟨-, Nb, -, -, -, -, -, hwin⟩ := coincFlow_gated_reading e₁ e₂
    (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ (fun k k' => ¬ torusNear L w k k')
    (latticeDiracHam_isHermitian (L := L) h J μ) hC hG₁ hYh hYs hY hf hg hc hcg
    (Projectivization.mk ℂ _ hp) q hθ hψ (ε := ε) hR hA' hδ₀ hε0 hta hab hbc hclock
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
    hsmall h₁ h₂ h₃ h₄
  intro t hbt htc
  obtain ⟨N, hN', -, -, hbound⟩ := hwin t hbt htc
  exact ⟨N, hN', hbound⟩

/-- ★★★ **A messenger and a moving clock that meet.** As `torus_aimed_reading`, with the
second carrier's box moving at the angular rates `cu i` and at the messenger's predicted
angles at the flow time `T`: its centre at `s` is `(2π/L) v_i T + cu i (s − T)`. The
conditions on the times are those of `torus_aimed_reading` with the relative rates
`(2π/L) v_i − cu i`. -/
theorem torus_moving_aimed_reading (h : IsCliffordFamily α β) {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀)
    (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian) (hYh : Y.IsHermitian) (hYs : ∀ i j, τ i ≠ τ j → Y i j = 0)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j)
    (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ) {wk : ι → ℝ} (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j)
    (hp : (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
      (unitAmpD L J μ (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    (q : GenArena κ) {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    {w δ cu : ι → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hγ : ∀ i, Real.cos (δ i) < 1)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi)
    {R A δ₀ ε εc ta tb tc T : ℝ} (hR : 0 < R) (hA' : 0 < A) (hδ₀ : 0 ≤ δ₀) (hε0 : 0 ≤ ε)
    (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ i)) tc + εc ≤ ε) (hta : 0 ≤ ta)
    (hab : ta ≤ tb) (hbT : tb ≤ T) (hTc : T ≤ tc)
    (hclock : ∀ t, 0 ≤ t → t ≤ ta →
      |-2 * hg.deriv_periodic.lift ψ.2
            * (∫ s in (0 : ℝ)..t, arenaObs Y (arenaKick (idxFreeU hC s) q))
          - A * (1 - Real.cos (R * t))| ≤ δ₀)
    (hbox : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L
          (fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * T + cu i * (s - T)) δ,
          arenaObs (siteSel τ k) (arenaKick (idxFreeU hC s) q) ≤ εc)
    {i₀ : ι}
    (hfar : w i₀ + 2 * δ i₀ < |2 * Real.pi / L * groupVelD J μ k₀ i₀ - cu i₀| * (T - ta))
    (hwrap : |2 * Real.pi / L * groupVelD J μ k₀ i₀ - cu i₀| * T
      < 2 * Real.pi - (w i₀ + 2 * δ i₀))
    (hin : ∀ i, |2 * Real.pi / L * groupVelD J μ k₀ i - cu i| * (T - tb) ≤ w i - 2 * δ i)
    (hout : ∀ i, |2 * Real.pi / L * groupVelD J μ k₀ i - cu i| * (tc - T) ≤ w i - 2 * δ i)
    (hsmall : 2 * |hg.deriv_periodic.lift ψ.2| * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta < rep ψ.1)
    (h₂ : rep ψ.1 + (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta) ≤ 1 / 6)
    (h₃ : 1 / 3 < rep ψ.1 + 2 * A - (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta))
    (h₄ : rep ψ.1 + 2 * A + (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta) ≤ 5 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincFlow e₁ e₂ (latticeDiracHam (L := L) α β J μ) C₀ G₁
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
              (fun k k' => ¬ torusNear L w k k') Y) hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ hp) q), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - R * ta|
            ≤ 2 * Real.pi * (6 * |hg.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hδ i, hw i]
  have key : ∀ (s : ℝ) (i : ι), 2 * Real.pi / L * groupVelD J μ k₀ i * s
      - (2 * Real.pi / L * groupVelD J μ k₀ i * T + cu i * (s - T))
      = (2 * Real.pi / L * groupVelD J μ k₀ i - cu i) * s
        - (2 * Real.pi / L * groupVelD J μ k₀ i - cu i) * T := fun s i => by ring
  refine torus_moving_gate_reading e₁ e₂ τ h he hn hμ hC hG₁ hYh hYs hY hf hg hc hcg lo hN hNL
    k₀ hwk0 hwk hp q hθ hψ hδ hγ hw hwπ
    (y := fun s i => 2 * Real.pi / L * groupVelD J μ k₀ i * T + cu i * (s - T))
    hR hA' hδ₀ hε0 hε hta hab (hbT.trans hTc) hclock hbox
    (fun s hs0 hs => ⟨i₀, ?_⟩) (fun s hbs hs i => ?_) hsmall h₁ h₂ h₃ h₄
  · have hc0 : 0 ≤ |2 * Real.pi / L * groupVelD J μ k₀ i₀ - cu i₀| := abs_nonneg _
    have hsT : s ≤ T := hs.trans (hab.trans hbT)
    have habs : |s - T| = T - s := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have m1 : |2 * Real.pi / L * groupVelD J μ k₀ i₀ - cu i₀| * (T - ta)
        ≤ |2 * Real.pi / L * groupVelD J μ k₀ i₀ - cu i₀| * (T - s) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    have m2 : |2 * Real.pi / L * groupVelD J μ k₀ i₀ - cu i₀| * (T - s)
        ≤ |2 * Real.pi / L * groupVelD J μ k₀ i₀ - cu i₀| * T :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    rw [key s i₀]
    exact cos_aimed_lt_cos (by linarith [hδ i₀, hw0 i₀]) (by rw [habs]; linarith)
      (by rw [habs]; linarith)
  · have hc0 : 0 ≤ |2 * Real.pi / L * groupVelD J μ k₀ i - cu i| := abs_nonneg _
    rw [key s i]
    refine cos_le_cos_aimed (by linarith [hδ i, hwπ i]) ?_
    rcases le_total s T with hsT | hsT
    · rw [abs_sub_comm s T, abs_of_nonneg (show (0 : ℝ) ≤ T - s by linarith)]
      exact (mul_le_mul_of_nonneg_left (show T - s ≤ T - tb by linarith) hc0).trans (hin i)
    · rw [abs_of_nonneg (show (0 : ℝ) ≤ s - T by linarith)]
      exact (mul_le_mul_of_nonneg_left (show s - T ≤ tc - T by linarith) hc0).trans (hout i)

end Reading

end CSD.RecordLayer

end
