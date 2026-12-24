/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.CausalRecordNetworkRun
public import CsdLean4.RecordLayer.RecordCoordinateReconstruction
public import CsdLean4.RecordLayer.CouplingFromWeight

/-!
# Three events read by two clocks of one flow

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8 ("Operational reconstruction of
coordinates"), the first item owed after the first landing: a run whose tick counts satisfy the
hypothesis of the reconstruction for three events and two observers. Criteria 1, 5 and 7 of
§9.6 together, in the case stated under "Exact scope". No new assumption.

The arena is that of `RecordLayer/CausalRecordNetwork.lean` with the release switched off: a
carrier and four pointers, one energy that does not depend on time. Pointer `A` is driven at the
rate `1` and pointer `B` at the rate `ρ`. Each is a clock: its record is the number of its
ticks.

* ★ `abs_card_tickIndices_sub_le` — a clock's count is within `1` of its displacement;
* `scalarObs`, `clockNet`, `clockStart`, `clock_pointers`;
* ★★ `clock_count` — at every flow time `T ≥ 0` each clock has a count that is a recorded fact
  of the run, within `1` of `T` for `A` and of `ρ T` for `B`;
* ★★★ `two_clock_run` — **at any three flow times, six counts that are recorded facts of the one
  run; clock `B`'s count at the third time, predicted from the two clocks' counts at the first
  two, is within `(2 + 2ρ)(1 + |n − n₁| / |n₂ − n₁|)` of its recorded count.** The bound is
  `abs_predictCount_sub_le` with the errors `1` and `1` that the arena gives;
* ★★★ `two_clock_run_scaled` — **along the family of runs with the three times scaled by `K`,
  the error is at most `(2 + 2ρ)(2 + 2|w − w₁| / |w₂ − w₁|)` for every `K`**, so the error over
  the size of the configuration tends to `0`.

## Exact scope

* **The two clocks do not move relative to one another and are at one place.** The transformation
  tested is the ratio `ρ` of their rates and the shift of their counts; the velocity read is
  zero and no distance enters. A run with relative motion is not here.
* **An event is a flow time at which both counts are read.** It is not an encounter, no carrier
  is launched, and there is no control. Criterion 2 of §9.6 is not met.
* **On the fibres where the four profiles vanish**, from every carrier.
* **The rate `ρ` is supplied to the energy** and is what the two observers read back; that is the
  point of the test, and it is the only number of the energy they recover.

References: `specs/BACKLOG.md` #447 (RS8); `specs/unified-record-spacetime-plan.md` (UO-28, UO-30,
UO-31, §9.6); `RecordLayer/CausalRecordNetwork.lean` (`RecordNet`, `RecordNet.flow_start`,
`RecordNet.readout`); `RecordLayer/RecordCoordinateReconstruction.lean`
(`abs_predictCount_sub_le`, `abs_predictCount_sub_le_scaled`);
`RecordLayer/TickCountLaw.lean` (`isTickCount_pointer`, `card_tickIndices`);
`RecordLayer/CouplingFromWeight.lean` (`expectation_of_coupling_affine`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer CSD.LF4 Projectivization MeasureTheory Set
open scoped Manifold ContDiff Matrix LinearAlgebra.Projectivization Topology

namespace CSD.RecordLayer

/-! ### A clock's count is its displacement, within one -/

/-- The number of ticks of a pointer started at `1/12` and advanced by `D ≥ 0` is within `1` of
`D`. -/
theorem abs_card_tickIndices_sub_le {D : ℝ} (hD : 0 ≤ D) :
    |((tickIndices (1 / 6) (1 / 3) (1 / 12) D).card : ℝ) - D| ≤ 1 := by
  rw [card_tickIndices]
  have h0 : ⌈(1 / 12 : ℝ) - 1 / 6⌉ = 0 := by
    rw [Int.ceil_eq_iff]
    constructor <;> norm_num
  rw [h0, sub_zero]
  have hm0 : 0 ≤ ⌈(1 / 12 : ℝ) + D - 1 / 3⌉ := by
    have : ((-1 : ℤ) : ℝ) < (1 / 12 : ℝ) + D - 1 / 3 := by
      push_cast
      linarith
    have h1 := Int.lt_ceil.2 this
    omega
  have hcast : ((⌈(1 / 12 : ℝ) + D - 1 / 3⌉.toNat : ℕ) : ℝ) = (⌈(1 / 12 : ℝ) + D - 1 / 3⌉ : ℝ) := by
    have := Int.toNat_of_nonneg hm0
    exact_mod_cast this
  rw [hcast]
  have h1 := Int.le_ceil ((1 / 12 : ℝ) + D - 1 / 3)
  have h2 := Int.ceil_lt_add_one ((1 / 12 : ℝ) + D - 1 / 3)
  rw [abs_le]
  constructor <;> linarith

/-! ### Two clocks on one arena -/

/-- A scalar observable: `k` times the identity. -/
def scalarObs (N : ℕ) (k : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  ((k : ℝ) : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    + ((0 : ℝ) : ℂ) • (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)

theorem scalarObs_isHermitian (N : ℕ) (k : ℝ) : (scalarObs N k).IsHermitian := by
  unfold scalarObs
  simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]

theorem schrodingerHamiltonian_scalarObs (N : ℕ) (k : ℝ) (x : CPN (N + 1)) :
    schrodingerHamiltonian (scalarObs N k) x = -2 * k := by
  unfold schrodingerHamiltonian scalarObs
  rw [expectation_of_coupling_affine]
  ring

/-- **Two clocks**: the network of `RecordLayer/CausalRecordNetwork.lean` with no release.
Pointer `A` is driven at the rate `1` and pointer `B` at the rate `ρ`. -/
def clockNet (N : ℕ) (ρ : ℝ) : RecordNet N where
  B₀ := scalarObs N (-(1 / 2))
  C₀ := 0
  GB := scalarObs N (-(ρ / 2))
  GC := 0
  f := rampF
  g := rampF
  b := runB
  w := runW
  c := 0
  hf := rampF_periodic
  hcf := contDiff_rampF
  hg := rampF_periodic
  hcg := contDiff_rampF
  hb := arcWindow_periodic _ _ _
  hcb := contDiff_arcWindow _ _ _
  hw := arcWindow_periodic _ _ _
  hcw := contDiff_arcWindow _ _ _
  hB₀ := scalarObs_isHermitian N _
  hC₀ := Matrix.isHermitian_zero
  hCB := by simp
  b_supp := fun _ hθ => arcWindow_lift_eq_zero (by norm_num) (by norm_num) (by norm_num) hθ
  w_supp := fun _ hθ => arcWindow_lift_eq_zero (by norm_num) (by norm_num) (by norm_num) hθ

/-- The start: any carrier, the four pointers at `netTheta`. -/
def clockStart {N : ℕ} (x : CPN (N + 1)) : Tower N 3 :=
  netStart x netTheta netTheta netTheta netTheta

/-- The two clocks' pointers along the run: `A` has advanced by `t` and `B` by `ρ t`. -/
theorem clock_pointers {N : ℕ} (ρ : ℝ) (x : CPN (N + 1)) (t : ℝ) :
    towerPointers N 3 ((clockNet N ρ).flow t (clockStart x)) 0 = pshift t netTheta
      ∧ towerPointers N 3 ((clockNet N ρ).flow t (clockStart x)) 1 = pshift (ρ * t) netTheta := by
  have hx : schrodingerHamiltonian (clockNet N ρ).C₀ x = 0 := by
    show -2 * expectation (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) x = 0
    rw [(expectation_eq_zero_iff Matrix.isHermitian_zero).2 rfl x, mul_zero]
  have h := (clockNet N ρ).flow_start (x := x) (1 / 12) (φ := ((0 : ℝ) : AddCircle (1 : ℝ)))
    (θB := netTheta) (θC := netTheta) (θD := netTheta) rampF_lift_zero rampF_lift_zero
    rampF_lift_zero rampF_lift_zero hx t
  have hζ : (clockNet N ρ).hg.deriv_periodic.lift netTheta.2 = 1 := rampF_deriv_lift_zero
  rw [hζ] at h
  have hA : (clockNet N ρ).angle x (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) t = 1 / 12 + t := by
    show 1 / 12 + rampF_periodic.deriv_periodic.lift ((0 : ℝ) : AddCircle (1 : ℝ))
      * (t * schrodingerHamiltonian (scalarObs N (-(1 / 2))) x) = _
    rw [rampF_deriv_lift_zero, schrodingerHamiltonian_scalarObs]
    ring
  have hB : (clockNet N ρ).shift (scalarObs N (-(ρ / 2))) 1 x (1 / 12)
      ((0 : ℝ) : AddCircle (1 : ℝ)) t = ρ * t := by
    rw [(clockNet N ρ).shift_eq, one_mul]
    simp only [schrodingerHamiltonian_scalarObs]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  show towerPointers N 3 ((clockNet N ρ).flow t (netStart x netTheta netTheta netTheta netTheta)) 0
      = _
    ∧ towerPointers N 3 ((clockNet N ρ).flow t (netStart x netTheta netTheta netTheta netTheta)) 1
      = _
  rw [show (clockNet N ρ).flow t (netStart x netTheta netTheta netTheta netTheta) = _ from h,
    RecordNet.towerPointers_netStart_zero, RecordNet.towerPointers_netStart_one, hA]
  refine ⟨?_, by rw [show (clockNet N ρ).GB = scalarObs N (-(ρ / 2)) from rfl, hB]⟩
  show _ = ((((1 / 12 : ℝ) : AddCircle (1 : ℝ)) + ((t : ℝ) : AddCircle (1 : ℝ)),
    ((0 : ℝ) : AddCircle (1 : ℝ))) : KTorus)
  rw [← AddCircle.coe_add]

/-- ★★ **A clock's recorded count at a flow time**: there is a count that is a recorded fact of
the run, within `1` of the clock's rate times the flow time. -/
theorem clock_count {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (x : CPN (N + 1)) {T : ℝ} (hT : 0 ≤ T) :
    (∃ n : ℕ, clockStart x ∈ (clockNet N ρ).readout.semantics.event (TickReadout.startFact 0 T n)
        ∧ |(n : ℝ) - T| ≤ 1)
      ∧ ∃ m : ℕ, clockStart x
          ∈ (clockNet N ρ).readout.semantics.event (TickReadout.startFact 1 T m)
        ∧ |(m : ℝ) - ρ * T| ≤ 1 := by
  have hrep : rep netTheta.1 = 1 / 12 := rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  constructor
  · have hc := isTickCount_pointer (π := fun y : Tower N 3 => towerPointers N 3 y 0)
      (γ := fun s => (clockNet N ρ).dynamics.flow s (clockStart x)) (q := netTheta)
      (D := fun t => t) hT continuous_id.continuousOn (monotone_id.monotoneOn _) rfl
      (fun t _ _ => (clock_pointers ρ x t).1)
    rw [hrep] at hc
    exact ⟨_, ((clockNet N ρ).readout.mem_event_startFact 0 T _ _).2 hc,
      abs_card_tickIndices_sub_le hT⟩
  · have hmono : Monotone fun t : ℝ => ρ * t := fun _ _ h => mul_le_mul_of_nonneg_left h hρ
    have hc := isTickCount_pointer (π := fun y : Tower N 3 => towerPointers N 3 y 1)
      (γ := fun s => (clockNet N ρ).dynamics.flow s (clockStart x)) (q := netTheta)
      (D := fun t => ρ * t) hT (continuous_const.mul continuous_id).continuousOn
      (hmono.monotoneOn _) (mul_zero ρ) (fun t _ _ => (clock_pointers ρ x t).2)
    rw [hrep] at hc
    exact ⟨_, ((clockNet N ρ).readout.mem_event_startFact 1 T _ _).2 hc,
      abs_card_tickIndices_sub_le (mul_nonneg hρ hT)⟩

/-- ★★★ **Three events read by two clocks of one flow, and the transformation tested on the
third.** On the arena of `clockNet`, from every carrier, at any three flow times
`T₁`, `T₂`, `T ≥ 0` with `T₂ − T₁ > 2`: there are six counts, each a recorded fact of the one
run, such that clock `B`'s count at `T`, predicted from the two clocks' counts at `T₁` and
`T₂`, is within `(2 + 2ρ)(1 + |n − n₁| / |n₂ − n₁|)` of its recorded count. -/
theorem two_clock_run {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (x : CPN (N + 1)) {T₁ T₂ T : ℝ}
    (h1 : 0 ≤ T₁) (h2 : 0 ≤ T₂) (h : 0 ≤ T) (hgap : 2 < T₂ - T₁) :
    ∃ n₁ n₂ n m₁ m₂ m : ℕ,
      clockStart x ∈ (clockNet N ρ).readout.semantics.event (TickReadout.startFact 0 T₁ n₁)
        ∧ clockStart x ∈ (clockNet N ρ).readout.semantics.event (TickReadout.startFact 0 T₂ n₂)
        ∧ clockStart x ∈ (clockNet N ρ).readout.semantics.event (TickReadout.startFact 0 T n)
        ∧ clockStart x ∈ (clockNet N ρ).readout.semantics.event (TickReadout.startFact 1 T₁ m₁)
        ∧ clockStart x ∈ (clockNet N ρ).readout.semantics.event (TickReadout.startFact 1 T₂ m₂)
        ∧ clockStart x ∈ (clockNet N ρ).readout.semantics.event (TickReadout.startFact 1 T m)
        ∧ |predictCount n₁ n₂ m₁ m₂ n - m|
          ≤ (2 + 2 * ρ) * (1 + |(n : ℝ) - n₁| / |(n₂ : ℝ) - n₁|) := by
  obtain ⟨⟨n₁, f1, e1⟩, m₁, g1, d1⟩ := clock_count hρ x h1
  obtain ⟨⟨n₂, f2, e2⟩, m₂, g2, d2⟩ := clock_count hρ x h2
  obtain ⟨⟨n, f3, e3⟩, m, g3, d3⟩ := clock_count hρ x h
  have hne : (n₁ : ℝ) ≠ n₂ := fun e => by
    have a1 := abs_le.1 e1
    have a2 := abs_le.1 e2
    rw [e] at a1
    linarith [a1.1, a1.2, a2.1, a2.2]
  refine ⟨n₁, n₂, n, m₁, m₂, m, f1, f2, f3, g1, g2, g3, ?_⟩
  have key := abs_predictCount_sub_le (a := ρ) (c := 0) (δ := 1) (δ' := 1) hρ e1 e2 e3
    (by rw [add_zero]; exact d1) (by rw [add_zero]; exact d2) (by rw [add_zero]; exact d3) hne
  have e : (2 * 1 + 2 * ρ * 1 : ℝ) = 2 + 2 * ρ := by ring
  rw [e] at key
  exact key

/-- ★★★ **Along the family of runs scaled by `N`, the error does not grow.** With the three flow
times `K w₁`, `K w₂`, `K w` and `K |w₂ − w₁| ≥ 4`, the prediction is within
`(2 + 2ρ)(2 + 2 |w − w₁| / |w₂ − w₁|)` of the recorded count, for every `K`; so the error over
the size `K` of the configuration tends to `0`. -/
theorem two_clock_run_scaled {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (x : CPN (N + 1)) {w₁ w₂ w K : ℝ}
    (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂) (h : 0 ≤ w) (hw : w₁ ≠ w₂) (hK0 : 0 < K)
    (hK : 4 ≤ K * |w₂ - w₁|) :
    ∃ n₁ n₂ n m₁ m₂ m : ℕ,
      clockStart x
          ∈ (clockNet N ρ).readout.semantics.event (TickReadout.startFact 0 (K * w₁) n₁)
        ∧ clockStart x
          ∈ (clockNet N ρ).readout.semantics.event (TickReadout.startFact 0 (K * w₂) n₂)
        ∧ clockStart x
          ∈ (clockNet N ρ).readout.semantics.event (TickReadout.startFact 0 (K * w) n)
        ∧ clockStart x
          ∈ (clockNet N ρ).readout.semantics.event (TickReadout.startFact 1 (K * w₁) m₁)
        ∧ clockStart x
          ∈ (clockNet N ρ).readout.semantics.event (TickReadout.startFact 1 (K * w₂) m₂)
        ∧ clockStart x
          ∈ (clockNet N ρ).readout.semantics.event (TickReadout.startFact 1 (K * w) m)
        ∧ |predictCount n₁ n₂ m₁ m₂ n - m|
          ≤ (2 + 2 * ρ) * (2 + 2 * |w - w₁| / |w₂ - w₁|) := by
  obtain ⟨⟨n₁, f1, e1⟩, m₁, g1, d1⟩ := clock_count hρ x (mul_nonneg hK0.le h1)
  obtain ⟨⟨n₂, f2, e2⟩, m₂, g2, d2⟩ := clock_count hρ x (mul_nonneg hK0.le h2)
  obtain ⟨⟨n, f3, e3⟩, m, g3, d3⟩ := clock_count hρ x (mul_nonneg hK0.le h)
  refine ⟨n₁, n₂, n, m₁, m₂, m, f1, f2, f3, g1, g2, g3, ?_⟩
  have key := abs_predictCount_sub_le_scaled (a := ρ) (c := 0) (δ := 1) (δ' := 1) hρ
    zero_le_one zero_le_one hw (by linarith) hK0 e1 e2 e3
    (by rw [add_zero]; exact d1) (by rw [add_zero]; exact d2) (by rw [add_zero]; exact d3)
  have e : (2 * 1 + 2 * ρ * 1 : ℝ) = 2 + 2 * ρ := by ring
  rw [e] at key
  exact key

end CSD.RecordLayer

end
