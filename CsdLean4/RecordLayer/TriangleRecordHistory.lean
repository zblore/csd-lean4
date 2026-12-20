/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockReadingTrianglePlacedClocks
public import CsdLean4.RecordLayer.PhysicalRecordArchitecture

/-!
# The triangle's six counts as a record history of one dynamics

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447 (RS1, remainder: the six-pointer
arena in the record interface; node N1 of `specs/operational-spacetime-architecture.md`). No new
assumption.

`torus_family_triangle_placed_clocks` states six tick counts of the flow line `placedClocksRun`.
Here the six-pointer arena is a `ConstraintDynamics` (the Hamiltonian flow of `sixCoupledEnergy`
with the measure `μ_FS ⊗ vol⁶`), its six pointers are a `TickReadout`, and the six counts are
six recorded facts of one trajectory in the record interface of
`RecordLayer/PhysicalRecordArchitecture.lean`.

* `sixCoupledFlow_zero`, `sixCoupledFlow_add`, `continuous_sixCoupledFlow_prod`,
  `hexaDynamics`, `hexaPointer`, `hexaReadout` — the six-pointer arena as a dynamics with a tick
  readout, for any Hermitian matrices;
* `clocksNearGate_isHermitian`, `placedClocksDynamics`, `placedClocksReadout`,
  `placedClocksStart`, `placedClocksRun_eq_flow` — the three placed clocks: the run is the orbit
  of its start under that dynamics;
* ★★★ `torus_family_triangle_record_history` — **the six counts are a realised record history of
  the start of the run, in the record apparatus of the six pointers, and the three readings
  have the triangle's bounds.**

## Exact scope

* **The same counts and bounds as `torus_family_triangle_placed_clocks`**, now as facts of a
  `RecordSemantics` whose events are sets of initial states defined by the flow. Nothing new is
  estimated.
* **One start.** The start is on the fibre where the six profiles vanish. The compatible region
  of the history is not shown to have non-zero measure, so this is not a preparation.
* **No operational event.** A control start on which a count differs (a clock placed away) is
  not given; that is work package 3 of BACKLOG #447.

References: `specs/BACKLOG.md` #447, #446; `specs/operational-spacetime-architecture.md` (N1);
`RecordLayer/PhysicalRecordArchitecture.lean` (`RecordApparatus`, `TickReadout.toApparatus`);
`RecordLayer/UnifiedRecordHistoryBridge.lean` (`TickReadout`, `pentaDynamics`, `pentaReadout`,
`mem_compatibleSet_startFacts`); `LF4/HexaCoupledFlow.lean` (`sixCoupledFlow`,
`hexaMuL_map_sixCoupledFlow`); `RecordLayer/ClockReadingTrianglePlacedClocks.lean`
(`placedClocksRun`, `torus_family_triangle_placed_clocks`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The six-pointer arena as a dynamics with a tick readout -/

section Hexa

variable {N : ℕ} {A BA BB BC BD BE BF : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
  {f g k l r w : ℝ → ℝ}

theorem isFiniteMeasure_hexaMuL (p₀ : CPN (N + 1)) : IsFiniteMeasure (hexaMuL p₀) := by
  unfold hexaMuL pentaMuL quadMuL triMuL echoMuL
  infer_instance

variable (A BA BB BC BD BE BF) in
/-- The six-pointer flow at the flow time `0` is the identity. -/
theorem sixCoupledFlow_zero (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hk : Function.Periodic k 1) (hl : Function.Periodic l 1) (hr : Function.Periodic r 1)
    (hw : Function.Periodic w 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g)
    (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l) (hcr : ContDiff ℝ ∞ r)
    (hcw : ContDiff ℝ ∞ w) (x : HexaSigma N) :
    sixCoupledFlow A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw 0 x = x :=
  integralFlow_zero ((hexaForm_isSymplectic N).contMDiff_hamiltonianVectorField_tangent
    (contMDiff_sixCoupledEnergy A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw)) x

variable (A BA BB BC BD BE BF) in
/-- The six-pointer flow is a one-parameter group. -/
theorem sixCoupledFlow_add (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hk : Function.Periodic k 1) (hl : Function.Periodic l 1) (hr : Function.Periodic r 1)
    (hw : Function.Periodic w 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g)
    (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l) (hcr : ContDiff ℝ ∞ r)
    (hcw : ContDiff ℝ ∞ w) (s t : ℝ) (x : HexaSigma N) :
    sixCoupledFlow A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw (s + t) x
      = sixCoupledFlow A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw s
          (sixCoupledFlow A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw t x) :=
  integralFlow_add ((hexaForm_isSymplectic N).contMDiff_hamiltonianVectorField_tangent
    (contMDiff_sixCoupledEnergy A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw))
    s t x

variable (A BA BB BC BD BE BF) in
/-- ★ **The six-pointer flow is continuous in the flow time and the state together.** -/
theorem continuous_sixCoupledFlow_prod (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hk : Function.Periodic k 1) (hl : Function.Periodic l 1)
    (hr : Function.Periodic r 1) (hw : Function.Periodic w 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l)
    (hcr : ContDiff ℝ ∞ r) (hcw : ContDiff ℝ ∞ w) :
    Continuous fun p : ℝ × HexaSigma N =>
      sixCoupledFlow A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw p.1 p.2 :=
  continuous_integralFlow ((hexaForm_isSymplectic N).contMDiff_hamiltonianVectorField_tangent
    (contMDiff_sixCoupledEnergy A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw))

set_option synthInstance.maxSize 4096 in
/-- **The six-pointer arena as a `ConstraintDynamics`**: the Hamiltonian flow of
`sixCoupledEnergy` for `hexaForm`, with the measure `μ_FS ⊗ vol⁶`. -/
def hexaDynamics (hA : A.IsHermitian) (hBA : BA.IsHermitian) (hBB : BB.IsHermitian)
    (hBC : BC.IsHermitian) (hBD : BD.IsHermitian) (hBE : BE.IsHermitian)
    (hBF : BF.IsHermitian) (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hk : Function.Periodic k 1) (hl : Function.Periodic l 1) (hr : Function.Periodic r 1)
    (hw : Function.Periodic w 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g)
    (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l) (hcr : ContDiff ℝ ∞ r)
    (hcw : ContDiff ℝ ∞ w) (p₀ : CPN (N + 1)) : ConstraintDynamics (HexaSigma N) where
  muL := ⟨hexaMuL p₀, isFiniteMeasure_hexaMuL p₀⟩
  flow := sixCoupledFlow A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw
  measurable_flow t := ((hexaForm_isSymplectic N).continuous_hamiltonianFlow _ t).measurable
  flow_zero x :=
    sixCoupledFlow_zero A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw x
  flow_add s t x :=
    sixCoupledFlow_add A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw s t x
  flow_preserves t :=
    ⟨((hexaForm_isSymplectic N).continuous_hamiltonianFlow _ t).measurable,
      hexaMuL_map_sixCoupledFlow hA hBA hBB hBC hBD hBE hBF hf hg hk hl hr hw hc hcg hck hcl
        hcr hcw p₀ t⟩

/-- **The six pointers of the arena**, in the order in which they were added. -/
def hexaPointer : Fin 6 → HexaSigma N → KTorus
  | 0, x => x.1.1.1.1.1.2
  | 1, x => x.1.1.1.1.2
  | 2, x => x.1.1.1.2
  | 3, x => x.1.1.2
  | 4, x => x.1.2
  | 5, x => x.2

theorem continuous_hexaPointer : ∀ i : Fin 6, Continuous (hexaPointer (N := N) i)
  | 0 => continuous_snd.comp (continuous_fst.comp (continuous_fst.comp
      (continuous_fst.comp (continuous_fst.comp continuous_fst))))
  | 1 => continuous_snd.comp (continuous_fst.comp (continuous_fst.comp
      (continuous_fst.comp continuous_fst)))
  | 2 => continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
  | 3 => continuous_snd.comp (continuous_fst.comp continuous_fst)
  | 4 => continuous_snd.comp continuous_fst
  | 5 => continuous_snd

set_option synthInstance.maxSize 4096 in
/-- **The tick readout of the six pointers**: pointer `i` rests when its first angle is in
`readyArc 2` and displays when it is in `displayArc`. -/
def hexaReadout (hA : A.IsHermitian) (hBA : BA.IsHermitian) (hBB : BB.IsHermitian)
    (hBC : BC.IsHermitian) (hBD : BD.IsHermitian) (hBE : BE.IsHermitian)
    (hBF : BF.IsHermitian) (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hk : Function.Periodic k 1) (hl : Function.Periodic l 1) (hr : Function.Periodic r 1)
    (hw : Function.Periodic w 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g)
    (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l) (hcr : ContDiff ℝ ∞ r)
    (hcw : ContDiff ℝ ∞ w) (p₀ : CPN (N + 1)) :
    TickReadout (hexaDynamics hA hBA hBB hBC hBD hBE hBF hf hg hk hl hr hw hc hcg hck hcl hcr
      hcw p₀) (Fin 6) where
  rest i := hexaPointer i ⁻¹' readyArc 2
  disp i := hexaPointer i ⁻¹' displayArc
  continuous_flow :=
    continuous_sixCoupledFlow_prod A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw
  rest_sigmaClosed i := isSigmaClosed_readyArc.preimage (continuous_hexaPointer i)
  disp_sigmaClosed i := isSigmaClosed_displayArc.preimage (continuous_hexaPointer i)
  disjoint _ := readyArc_disjoint_displayArc.preimage _

end Hexa

/-! ### The three placed clocks -/

section Run

variable {L : ℕ} [NeZero L]

/-- The gate with no offset is Hermitian. -/
theorem clocksNearGate_isHermitian (k : ℕ) : (clocksNearGate L k).IsHermitian :=
  gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
    have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [deviceSiteD, h])
    simp [levelSwap, h1])

set_option synthInstance.maxSize 4096 in
/-- **The dynamics of the three placed clocks with their six gated pointers.** -/
def placedClocksDynamics (L : ℕ) [NeZero L] (Q k : ℕ) {n : ℕ} (e : ThreeIdx L ≃ Fin (n + 1))
    (p₀ : CPN (n + 1)) : ConstraintDynamics (HexaSigma n) :=
  hexaDynamics
    ((compositeH_three_isHermitian
      (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))
      (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))
      (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
        (famMovMu k + 16 / (Q : ℝ)))).reindex e)
    ((pairObs_isHermitian (μ := ChartIdx L) (pairEquiv31 (ChartIdx L) (ChartIdx L) (ChartIdx L))
      (clocksNearGate_isHermitian k)).reindex e)
    ((pairObs_isHermitian (μ := ChartIdx L) (pairEquiv13 (ChartIdx L) (ChartIdx L) (ChartIdx L))
      (clocksNearGate_isHermitian k)).reindex e)
    ((pairObs_isHermitian (μ := ChartIdx L) (pairEquiv21 (ChartIdx L) (ChartIdx L) (ChartIdx L))
      (clocksNearGate_isHermitian k)).reindex e)
    ((pairObs_isHermitian (μ := ChartIdx L) (pairEquiv12 (ChartIdx L) (ChartIdx L) (ChartIdx L))
      (clocksNearGate_isHermitian k)).reindex e)
    ((pairObs_isHermitian (μ := ChartIdx L) (pairEquiv32 (ChartIdx L) (ChartIdx L) (ChartIdx L))
      (clocksNearGate_isHermitian k)).reindex e)
    ((pairObs_isHermitian (μ := ChartIdx L) (pairEquiv23 (ChartIdx L) (ChartIdx L) (ChartIdx L))
      (clocksNearGate_isHermitian k)).reindex e)
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    p₀

set_option synthInstance.maxSize 4096 in
/-- **The tick readout of its six pointers.** -/
def placedClocksReadout (L : ℕ) [NeZero L] (Q k : ℕ) {n : ℕ} (e : ThreeIdx L ≃ Fin (n + 1))
    (p₀ : CPN (n + 1)) : TickReadout (placedClocksDynamics L Q k e p₀) (Fin 6) :=
  hexaReadout _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p₀

set_option synthInstance.maxSize 4096 in
/-- **The start of the run**: the three placed clocks as one ray, and six pointers at
`(1/12, 0)`. -/
def placedClocksStart {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {n : ℕ} (e : ThreeIdx L ≃ Fin (n + 1)) : HexaSigma n :=
  placedClocksRun hk hQ hL e 0

set_option synthInstance.maxSize 4096 in
/-- ★ **The run is the orbit of its start under the dynamics.** -/
theorem placedClocksRun_eq_flow {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {n : ℕ} (e : ThreeIdx L ≃ Fin (n + 1)) (p₀ : CPN (n + 1))
    (t : ℝ) :
    placedClocksRun hk hQ hL e t
      = (placedClocksDynamics L Q k e p₀).flow t (placedClocksStart hk hQ hL e) := by
  have h := (placedClocksDynamics L Q k e p₀).flow_add t 0
  simp only [add_zero] at h
  unfold placedClocksStart placedClocksRun
  exact h _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The triangle's six counts are a realised record history.** The family `k ≥ 1`,
`L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`, `T = 2560 Q k`, `n` a unit vector, events with
`q − p = (T, T • (3/5) n)` and `s − q = (T, −T • (3/5) n)`. For every base point of the measure
there are six counts such that the six facts "pointer `i` counted `N_i` from the start until
its reading time" are a realised history of the start of the run in the record apparatus of the
six pointers, and the three readings are within `10 Q`, `11 Q`, `14 Q` of the proper times of
the three sides, the resting clock's larger than the sum of the other two by at least
`1024 Q k − 35 Q`. -/
theorem torus_family_triangle_record_history {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {m : ℕ} (e : ThreeIdx L ≃ Fin (m + 1)) (p₀ : CPN (m + 1))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k)) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E}
    (hpq : q - p = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n)))) :
    ∃ NAp NCp NAq NBq NBs NCs : ℕ,
      (placedClocksReadout L Q k e p₀).toApparatus.RealisedHistory
          (placedClocksStart hk hQ hL e)
          [TickReadout.startFact 0 tAp NAp, TickReadout.startFact 1 tCp NCp,
            TickReadout.startFact 2 tAq NAq, TickReadout.startFact 3 tBq NBq,
            TickReadout.startFact 4 tBs NBs, TickReadout.startFact 5 tCs NCs]
      ∧ (|((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (q - p)| ≤ (10 : ℝ) * Q)
      ∧ (|((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - q)| ≤ (11 : ℝ) * Q)
      ∧ (|((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - p)| ≤ (14 : ℝ) * Q)
      ∧ (1024 * (Q : ℝ) * k - 35 * Q
          ≤ ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))) := by
  obtain ⟨NAp, NCp, NAq, NBq, NBs, NCs, h1, h2, h3, h4, h5, h6, b1, b2, b3, b4⟩ :=
    torus_family_triangle_placed_clocks hk hQ hL e hAp hCp hAq hBq hBs hCs hn hpq hqs
  have hrun : placedClocksRun hk hQ hL e
      = fun t => (placedClocksDynamics L Q k e p₀).flow t (placedClocksStart hk hQ hL e) :=
    funext fun t => placedClocksRun_eq_flow hk hQ hL e p₀ t
  rw [hrun] at h1 h2 h3 h4 h5 h6
  refine ⟨NAp, NCp, NAq, NBq, NBs, NCs, ?_, b1, b2, b3, b4⟩
  refine (placedClocksReadout L Q k e p₀).mem_compatibleSet_startFacts
    [(0, tAp, NAp), (1, tCp, NCp), (2, tAq, NAq), (3, tBq, NBq), (4, tBs, NBs), (5, tCs, NCs)]
    _ fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1, h2, h3, h4, h5, h6]

end Run

end CSD.RecordLayer
