/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TwoClockRun

/-!
# Three events of a causally generated network, read by two clocks of the same flow

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8 ("Operational reconstruction of
coordinates"): a run whose events are records of encounters, with their controls. Criteria 1, 5
and 7 of §9.6 together, and the half of criterion 2 that concerns what an event is. Assumptions
UA-20 and UA-22 (c); no new assumption.

`RecordLayer/TwoClockRun.lean` reads two clocks at flow times that are supplied. Here the flow
times are **events of the flow**: the first displays of the pointers `A`, `B` and `D` of the
network of `RecordLayer/CausalRecordNetworkRun.lean`, whose causal dependences and controls are
proved there (`causal_network_dependence`, `absentStart_facts`). The arena is that network with
two more pointer tori, the clocks, under one energy; the clocks do not act on the network on
the fibres where their profiles vanish.

* `RecordNet.energy5`, `RecordNet.clockedFlow`, ★★★ `RecordNet.clockedFlow_apply` — the network
  runs as without the clocks, and each clock advances at its rate;
* `RecordNet.clockedDynamics`, `RecordNet.clockedReadout` (six pointers; the tower's symplectic
  volume is preserved);
* ★★ `RecordNet.clocked_disp_iff`, ★★ `RecordNet.clocked_firstDisplay` — the network's events
  are the same with the clocks present;
* ★★ `RecordNet.clocked_counts` — the two clocks' recorded counts at a flow time;
* `evA`, `evB`, `evD`, `ev_bounds`;
* ★★★ `clocked_network_run` — **with clocks of rates `R ≥ 16/5` and `ρ R`: the first displays
  of `A`, `B`, `D` are at `evA ≤ 5/4`, `evB ≥ 5/2`, `evD ≥ evB + 1/4`; at those three flow
  times the two clocks have six counts that are recorded facts of the one run; the second
  clock's count at `D`, predicted from the counts at `A` and `B`, is within
  `(2 + 2ρ)(2 + 2|evD − evA| / |evB − evA|)` of its recorded count, for every `R`; and with the
  carrier absent none of the network's pointers ever displays.** As `R` grows the counts grow
  as `R` and the bound does not, so the relative error tends to `0`.

## Exact scope

* **The two clocks are at one place and do not move relative to one another.** What is tested
  is the ratio of their rates and the shift. No velocity and no distance enters. A run with
  three events read by two observers in relative motion is not in the corpus: the wall run has
  motion and one event; its second relay (UD-310 to UD-312) has its conditions on the flow
  times as hypotheses, with no values shown to meet them, and the moving clock's second
  readings are not treated.
* **A clock's count "at the event" is the recorded fact "counted `n` at the flow time of the
  event's first display".** No carrier launched by the event brings it to the clock, and no
  pointer holds it afterwards. That half of criterion 2 of §9.6 is not met.
* **On the fibres where the six profiles vanish.**
* **The family is in the clocks' rate `R`**, with the events fixed.

References: `specs/BACKLOG.md` #447 (RS8, RS7); `specs/unified-record-spacetime-plan.md` (UO-27,
UO-30, UO-31, §9.6, UD-393, UD-310 to UD-312); `RecordLayer/CausalRecordNetwork.lean`
(`RecordNet`, `RecordNet.readout`); `RecordLayer/CausalRecordNetworkRun.lean` (`runNet`,
`fullStart`, `fullStart_firstDisplay_gaps`, `absent_pointers`,
`causal_network_dependence`); `RecordLayer/TwoClockRun.lean` (`scalarObs`,
`abs_card_tickIndices_sub_le`); `RecordLayer/RecordCoordinateReconstruction.lean`
(`abs_predictCount_sub_le_scaled`); `RecordLayer/RecordCausalOrder.lean`
(`TickReadout.firstDisplay`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer CSD.LF4 Projectivization MeasureTheory Set
open scoped Manifold ContDiff Matrix LinearAlgebra.Projectivization Topology

namespace CSD.RecordLayer

namespace RecordNet

variable {N : ℕ} (P : RecordNet N)

/-! ### The network with two clocks -/

/-- The network with a first clock of rate `kA`. -/
def energy4 (kA : ℝ) : Tower N 4 → ℝ :=
  stepEnergy P.energy3 (carrierEnergy (scalarObs N (-(kA / 2))) 3) P.hg

theorem contMDiff_energy4 (kA : ℝ) : ContMDiff 𝓘(ℝ, TModel N 4) 𝓘(ℝ, ℝ) ∞ (P.energy4 kA) :=
  contMDiff_stepEnergy P.contMDiff_energy3 (contMDiff_carrierEnergy _ 3) P.hg P.hcg

/-- **The energy of the network with two clocks**, of rates `kA` and `kB`. -/
def energy5 (kA kB : ℝ) : Tower N 5 → ℝ :=
  stepEnergy (P.energy4 kA) (carrierEnergy (scalarObs N (-(kB / 2))) 4) P.hg

theorem contMDiff_energy5 (kA kB : ℝ) :
    ContMDiff 𝓘(ℝ, TModel N 5) 𝓘(ℝ, ℝ) ∞ (P.energy5 kA kB) :=
  contMDiff_stepEnergy (P.contMDiff_energy4 kA) (contMDiff_carrierEnergy _ 4) P.hg P.hcg

/-- **The flow of the network with two clocks.** -/
def clockedFlow (kA kB t : ℝ) : Tower N 5 → Tower N 5 :=
  (towerForm_isSymplectic N 5).hamiltonianFlow (P.contMDiff_energy5 kA kB) t

theorem carrierEnergy_scalarObs (k : ℝ) (n : ℕ) (z : Tower N n) :
    carrierEnergy (scalarObs N (-(k / 2))) n z = k := by
  rw [carrierEnergy, schrodingerHamiltonian_scalarObs]
  ring

set_option maxHeartbeats 1600000 in
/-- ★★★ **The run of the network with two clocks**, on the fibres where the clocks' profiles
vanish: the network runs as without the clocks, and each clock advances at its rate. -/
theorem clockedFlow_apply (kA kB : ℝ) (z : Tower N 3) {c₁ c₂ : KTorus}
    (h₁ : P.hg.lift c₁.2 = 0) (h₂ : P.hg.lift c₂.2 = 0) (t : ℝ) :
    P.clockedFlow kA kB t ((((z, c₁) : Tower N 3 × KTorus), c₂) : Tower N 4 × KTorus)
      = ((((P.flow t z, pshift (P.hg.deriv_periodic.lift c₁.2 * (kA * t)) c₁) :
            Tower N 3 × KTorus),
          pshift (P.hg.deriv_periodic.lift c₂.2 * (kB * t)) c₂) : Tower N 4 × KTorus) := by
  have e4 : ∀ u : ℝ, (towerForm_isSymplectic N 4).hamiltonianFlow (P.contMDiff_energy4 kA) u
      ((z, c₁) : Tower N 3 × KTorus)
      = ((P.flow u z, pshift (P.hg.deriv_periodic.lift c₁.2 * (kA * u)) c₁) :
          Tower N 3 × KTorus) := fun u => by
    refine (hamiltonianFlow_stepEnergy_of_lift_eq_zero (towerForm_isSymplectic N 3)
      P.contMDiff_energy3 (contMDiff_carrierEnergy _ 3) P.hg P.hcg u z h₁).trans ?_
    have hint : (∫ v in (0 : ℝ)..u, carrierEnergy (scalarObs N (-(kA / 2))) 3
        ((towerForm_isSymplectic N 3).hamiltonianFlow P.contMDiff_energy3 v z)) = kA * u := by
      simp only [carrierEnergy_scalarObs]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    exact step_pair_eq rfl hint
  refine (hamiltonianFlow_stepEnergy_of_lift_eq_zero (towerForm_isSymplectic N 4)
    (P.contMDiff_energy4 kA) (contMDiff_carrierEnergy _ 4) P.hg P.hcg t
    ((z, c₁) : Tower N 3 × KTorus) h₂).trans ?_
  have hint : (∫ v in (0 : ℝ)..t, carrierEnergy (scalarObs N (-(kB / 2))) 4
      ((towerForm_isSymplectic N 4).hamiltonianFlow (P.contMDiff_energy4 kA) v
        ((z, c₁) : Tower N 3 × KTorus))) = kB * t := by
    simp only [carrierEnergy_scalarObs]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  exact step_pair_eq (e4 t) hint

/-- **The arena with two clocks as a `ConstraintDynamics`.** -/
def clockedDynamics (kA kB : ℝ) : ConstraintDynamics (Tower N 5) where
  muL := ⟨towerVolume N 5, inferInstance⟩
  flow := P.clockedFlow kA kB
  measurable_flow t :=
    ((towerForm_isSymplectic N 5).continuous_hamiltonianFlow (P.contMDiff_energy5 kA kB)
      t).measurable
  flow_zero x :=
    integralFlow_zero ((towerForm_isSymplectic N 5).contMDiff_hamiltonianVectorField_tangent
      (P.contMDiff_energy5 kA kB)) x
  flow_add s t x :=
    integralFlow_add ((towerForm_isSymplectic N 5).contMDiff_hamiltonianVectorField_tangent
      (P.contMDiff_energy5 kA kB)) s t x
  flow_preserves t := measurePreserving_tower_hamiltonianFlow (P.contMDiff_energy5 kA kB) t

/-- **The tick readout of the six pointers**: `0` to `3` are the network's, `4` and `5` the two
clocks. -/
def clockedReadout (kA kB : ℝ) : TickReadout (P.clockedDynamics kA kB) (Fin 6) where
  rest j := {z | towerPointers N 5 z j ∈ readyArc 2}
  disp j := {z | towerPointers N 5 z j ∈ displayArc}
  continuous_flow :=
    continuous_integralFlow ((towerForm_isSymplectic N 5).contMDiff_hamiltonianVectorField_tangent
      (P.contMDiff_energy5 kA kB))
  rest_sigmaClosed j := isSigmaClosed_readyArc.preimage (continuous_towerPointers N 5 j)
  disp_sigmaClosed j := isSigmaClosed_displayArc.preimage (continuous_towerPointers N 5 j)
  disjoint _ := readyArc_disjoint_displayArc.preimage _

theorem towerPointers_clocked_net (z : Tower N 3) (c₁ c₂ : KTorus) (k : Fin 4) :
    towerPointers N 5 ((((z, c₁) : Tower N 3 × KTorus), c₂) : Tower N 4 × KTorus)
        k.castSucc.castSucc = towerPointers N 3 z k :=
  (towerPointers_castSucc 4 _ k.castSucc).trans (towerPointers_castSucc 3 _ k)

theorem towerPointers_clocked_four (z : Tower N 3) (c₁ c₂ : KTorus) :
    towerPointers N 5 ((((z, c₁) : Tower N 3 × KTorus), c₂) : Tower N 4 × KTorus)
        (Fin.last 4).castSucc = c₁ :=
  (towerPointers_castSucc 4 _ (Fin.last 4)).trans (towerPointers_last 3 _)

theorem towerPointers_clocked_five (z : Tower N 3) (c₁ c₂ : KTorus) :
    towerPointers N 5 ((((z, c₁) : Tower N 3 × KTorus), c₂) : Tower N 4 × KTorus)
        (Fin.last 5) = c₂ :=
  towerPointers_last 4 _

/-- ★★ **The network's events are the same with the clocks present**: a network pointer displays
at a flow time in the arena with clocks exactly when it does in the network alone. -/
theorem clocked_disp_iff (kA kB : ℝ) (z : Tower N 3) {c₁ c₂ : KTorus}
    (h₁ : P.hg.lift c₁.2 = 0) (h₂ : P.hg.lift c₂.2 = 0) (k : Fin 4) (u : ℝ) :
    (P.clockedDynamics kA kB).flow u ((((z, c₁) : Tower N 3 × KTorus), c₂) : Tower N 4 × KTorus)
        ∈ (P.clockedReadout kA kB).disp k.castSucc.castSucc
      ↔ P.dynamics.flow u z ∈ P.readout.disp k := by
  show towerPointers N 5 (P.clockedFlow kA kB u
      ((((z, c₁) : Tower N 3 × KTorus), c₂) : Tower N 4 × KTorus)) k.castSucc.castSucc
        ∈ displayArc ↔ towerPointers N 3 (P.flow u z) k ∈ displayArc
  rw [P.clockedFlow_apply kA kB z h₁ h₂ u, towerPointers_clocked_net]

/-- ★★ So the first display of each network pointer is the same number. -/
theorem clocked_firstDisplay (kA kB : ℝ) (z : Tower N 3) {c₁ c₂ : KTorus}
    (h₁ : P.hg.lift c₁.2 = 0) (h₂ : P.hg.lift c₂.2 = 0) (k : Fin 4) :
    (P.clockedReadout kA kB).firstDisplay k.castSucc.castSucc
        ((((z, c₁) : Tower N 3 × KTorus), c₂) : Tower N 4 × KTorus)
      = P.readout.firstDisplay k z := by
  unfold TickReadout.firstDisplay
  exact congrArg sInf (Set.ext fun u =>
    and_congr_right fun _ => P.clocked_disp_iff kA kB z h₁ h₂ k u)

/-- ★★ **The two clocks' recorded counts** at a flow time `T ≥ 0`, for clocks started at the
moving angle `1/12` on a fibre where the profile vanishes with slope `1`: within `1` of
`kA T` and of `kB T`. -/
theorem clocked_counts {kA kB : ℝ} (hA : 0 ≤ kA) (hB : 0 ≤ kB) (z : Tower N 3) {c₁ c₂ : KTorus}
    (h₁ : P.hg.lift c₁.2 = 0) (h₂ : P.hg.lift c₂.2 = 0)
    (d₁ : P.hg.deriv_periodic.lift c₁.2 = 1) (d₂ : P.hg.deriv_periodic.lift c₂.2 = 1)
    (r₁ : rep c₁.1 = 1 / 12) (r₂ : rep c₂.1 = 1 / 12) {T : ℝ} (hT : 0 ≤ T) :
    (∃ n : ℕ, ((((z, c₁) : Tower N 3 × KTorus), c₂) : Tower N 4 × KTorus)
          ∈ (P.clockedReadout kA kB).semantics.event
            (TickReadout.startFact (Fin.last 4).castSucc T n)
        ∧ |(n : ℝ) - kA * T| ≤ 1)
      ∧ ∃ m : ℕ, ((((z, c₁) : Tower N 3 × KTorus), c₂) : Tower N 4 × KTorus)
          ∈ (P.clockedReadout kA kB).semantics.event (TickReadout.startFact (Fin.last 5) T m)
        ∧ |(m : ℝ) - kB * T| ≤ 1 := by
  have mA : Monotone fun t : ℝ => kA * t := fun _ _ h => mul_le_mul_of_nonneg_left h hA
  have mB : Monotone fun t : ℝ => kB * t := fun _ _ h => mul_le_mul_of_nonneg_left h hB
  constructor
  · have hc := isTickCount_pointer
      (π := fun y : Tower N 5 => towerPointers N 5 y (Fin.last 4).castSucc)
      (γ := fun s => (P.clockedDynamics kA kB).flow s
        ((((z, c₁) : Tower N 3 × KTorus), c₂) : Tower N 4 × KTorus)) (q := c₁)
      (D := fun t => kA * t) hT (continuous_const.mul continuous_id).continuousOn
      (mA.monotoneOn _) (mul_zero kA) (fun t _ _ => by
        show towerPointers N 5 (P.clockedFlow kA kB t _) _ = _
        rw [P.clockedFlow_apply kA kB z h₁ h₂ t, towerPointers_clocked_four, d₁, one_mul])
    rw [r₁] at hc
    exact ⟨_, ((P.clockedReadout kA kB).mem_event_startFact _ T _ _).2 hc,
      abs_card_tickIndices_sub_le (mul_nonneg hA hT)⟩
  · have hc := isTickCount_pointer
      (π := fun y : Tower N 5 => towerPointers N 5 y (Fin.last 5))
      (γ := fun s => (P.clockedDynamics kA kB).flow s
        ((((z, c₁) : Tower N 3 × KTorus), c₂) : Tower N 4 × KTorus)) (q := c₂)
      (D := fun t => kB * t) hT (continuous_const.mul continuous_id).continuousOn
      (mB.monotoneOn _) (mul_zero kB) (fun t _ _ => by
        show towerPointers N 5 (P.clockedFlow kA kB t _) _ = _
        rw [P.clockedFlow_apply kA kB z h₁ h₂ t, towerPointers_clocked_five, d₂, one_mul])
    rw [r₂] at hc
    exact ⟨_, ((P.clockedReadout kA kB).mem_event_startFact _ T _ _).2 hc,
      abs_card_tickIndices_sub_le (mul_nonneg hB hT)⟩

end RecordNet

/-! ### The run: three events of the network, read by two clocks -/

/-- The flow time of the first display of `A` in the full run of the network. -/
def evA : ℝ := runNet.readout.firstDisplay 0 fullStart

/-- The flow time of the first display of `B` in the full run of the network. -/
def evB : ℝ := runNet.readout.firstDisplay 1 fullStart

/-- The flow time of the first display of `D` in the full run of the network. -/
def evD : ℝ := runNet.readout.firstDisplay 3 fullStart

/-- The full start of the network with the two clocks at `netTheta`. -/
def clockedFull : Tower 6 5 :=
  ((((fullStart, netTheta) : Tower 6 3 × KTorus), netTheta) : Tower 6 4 × KTorus)

/-- The absent start of the network with the two clocks at `netTheta`. -/
def clockedAbsent : Tower 6 5 :=
  ((((absentStart, netTheta) : Tower 6 3 × KTorus), netTheta) : Tower 6 4 × KTorus)

theorem ev_bounds : 0 ≤ evA ∧ evA ≤ 5 / 4 ∧ 5 / 2 ≤ evB ∧ evB + 1 / 4 ≤ evD := by
  obtain ⟨h1, h2, h3⟩ := fullStart_firstDisplay_gaps
  exact ⟨Real.sInf_nonneg fun _ hu => hu.1, h1, h2, h3⟩

set_option maxHeartbeats 1600000 in
/-- ★★★ **Three recorded events of a causally generated network, read by two clocks of the same
flow, and one transformation tested on the third.** On the arena of the network of
`RecordLayer/CausalRecordNetworkRun.lean` with two clocks of rates `R ≥ 16/5` and `ρ R`:

* the first displays of `A`, `B` and `D` are at the same flow times `evA`, `evB`, `evD` as in
  the network alone, with `evA ≤ 5/4`, `evB ≥ 5/2`, `evD ≥ evB + 1/4`;
* at those three flow times the two clocks have six counts that are recorded facts of the one
  run, and the second clock's count at `D`, predicted from the two clocks' counts at `A` and
  `B`, is within `(2 + 2ρ)(2 + 2 |evD − evA| / |evB − evA|)` of its recorded count, a number
  that does not depend on the clocks' rate `R`;
* with the carrier absent, none of `A`, `B`, `C`, `D` displays at any flow time. -/
theorem clocked_network_run {R ρ : ℝ} (hR : 16 / 5 ≤ R) (hρ : 0 ≤ ρ) :
    ((runNet.clockedReadout R (ρ * R)).firstDisplay (0 : Fin 4).castSucc.castSucc clockedFull
          = evA
        ∧ (runNet.clockedReadout R (ρ * R)).firstDisplay (1 : Fin 4).castSucc.castSucc clockedFull
          = evB
        ∧ (runNet.clockedReadout R (ρ * R)).firstDisplay (3 : Fin 4).castSucc.castSucc clockedFull
          = evD)
      ∧ (∃ n₁ n₂ n₃ m₁ m₂ m₃ : ℕ,
        clockedFull ∈ (runNet.clockedReadout R (ρ * R)).semantics.event
            (TickReadout.startFact (Fin.last 4).castSucc evA n₁)
          ∧ clockedFull ∈ (runNet.clockedReadout R (ρ * R)).semantics.event
            (TickReadout.startFact (Fin.last 4).castSucc evB n₂)
          ∧ clockedFull ∈ (runNet.clockedReadout R (ρ * R)).semantics.event
            (TickReadout.startFact (Fin.last 4).castSucc evD n₃)
          ∧ clockedFull ∈ (runNet.clockedReadout R (ρ * R)).semantics.event
            (TickReadout.startFact (Fin.last 5) evA m₁)
          ∧ clockedFull ∈ (runNet.clockedReadout R (ρ * R)).semantics.event
            (TickReadout.startFact (Fin.last 5) evB m₂)
          ∧ clockedFull ∈ (runNet.clockedReadout R (ρ * R)).semantics.event
            (TickReadout.startFact (Fin.last 5) evD m₃)
          ∧ |predictCount n₁ n₂ m₁ m₂ n₃ - m₃|
            ≤ (2 + 2 * ρ) * (2 + 2 * |evD - evA| / |evB - evA|))
      ∧ ∀ (k : Fin 4) (u : ℝ), 0 ≤ u →
        (runNet.clockedDynamics R (ρ * R)).flow u clockedAbsent
          ∉ (runNet.clockedReadout R (ρ * R)).disp k.castSucc.castSucc := by
  have hl : runNet.hg.lift netTheta.2 = 0 := rampF_lift_zero
  have hd : runNet.hg.deriv_periodic.lift netTheta.2 = 1 := rampF_deriv_lift_zero
  have hr : rep netTheta.1 = 1 / 12 := rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  obtain ⟨hA0, hA1, hB, hD⟩ := ev_bounds
  have hR0 : 0 < R := by linarith
  have hρR : 0 ≤ ρ * R := mul_nonneg hρ hR0.le
  refine ⟨⟨runNet.clocked_firstDisplay R (ρ * R) fullStart hl hl 0,
    runNet.clocked_firstDisplay R (ρ * R) fullStart hl hl 1,
    runNet.clocked_firstDisplay R (ρ * R) fullStart hl hl 3⟩, ?_, fun k u hu hdisp => ?_⟩
  · obtain ⟨⟨n₁, f1, e1⟩, m₁, g1, d1⟩ :=
      runNet.clocked_counts hR0.le hρR fullStart hl hl hd hd hr hr hA0
    obtain ⟨⟨n₂, f2, e2⟩, m₂, g2, d2⟩ :=
      runNet.clocked_counts hR0.le hρR fullStart hl hl hd hd hr hr (T := evB) (by linarith)
    obtain ⟨⟨n₃, f3, e3⟩, m₃, g3, d3⟩ :=
      runNet.clocked_counts hR0.le hρR fullStart hl hl hd hd hr hr (T := evD) (by linarith)
    refine ⟨n₁, n₂, n₃, m₁, m₂, m₃, f1, f2, f3, g1, g2, g3, ?_⟩
    have hgap : 5 / 4 ≤ |evB - evA| := by
      rw [abs_of_pos (by linarith)]
      linarith
    have key := abs_predictCount_sub_le_scaled (a := ρ) (c := 0) (δ := 1) (δ' := 1)
      (w₁ := evA) (w₂ := evB) (w := evD) (N := R) hρ zero_le_one zero_le_one
      (by intro e; rw [e] at hgap; simp at hgap; linarith) (by nlinarith) hR0 e1 e2 e3
      (by rw [add_zero, ← mul_assoc]; exact d1) (by rw [add_zero, ← mul_assoc]; exact d2)
      (by rw [add_zero, ← mul_assoc]; exact d3)
    have e : (2 * 1 + 2 * ρ * 1 : ℝ) = 2 + 2 * ρ := by ring
    rw [e] at key
    exact key
  · have h1 := (runNet.clocked_disp_iff R (ρ * R) absentStart hl hl k u).1 hdisp
    have h2 : towerPointers 6 3 (runNet.flow u absentStart) k ∈ displayArc := h1
    rw [absent_pointers k u hu] at h2
    have h3 := netTheta_shift_not_disp (d := 0) le_rfl (by norm_num)
    exact h3 h2

end CSD.RecordLayer

end
