/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SharedClockArena
public import CsdLean4.RecordLayer.TowerOpenStarts
public import CsdLean4.RecordLayer.UnifiedReleasedTransit

/-!
# The arena with the shared clock, from starts of non-zero volume

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP3, tasks 5 and 8; BACKLOG #448 block
(6), items (d) and (e); `specs/operational-spacetime-architecture.md` §10. No new assumption.

`torus_shared_clock_one_arena` (`RecordLayer/SharedClockArena.lean`) is from prepared starts
on the fibre where the forty-seven profiles vanish, a null set. Here the same arena is run
from starts of non-zero symplectic volume: the carrier's ray turned by any unitary of the
whole carrier within `1/(10⁹ k)` of the identity, every pointer within `1/(10¹⁵ k²)` of
`(1/12, 0)`. The forty-seven pointers act back on the carrier of twenty-two clocks and the
messenger; the back-action is bounded by `tower_drift` (`RecordLayer/TowerOpenStarts.lean`).

* `norm_kronecker_one_le`, `norm_shGate_le`, `shStrength_nonneg`, `shStrength_le`;
* `shRunFrom`, `sh_fact_of_count`;
* `sh_pair_reading`, `sh_det_count_open`, `sh_rest_reading_open`, `sh_mov_reading_open`,
  `sh_cross_reading_open` — each kind of pointer, off the fibre;
* `sh_triangles_dir`, `sh_six_triangles_open` — the triangles;
* ★★★ `torus_shared_clock_speed_open_starts` — **the record at the detector and both groups'
  readings of the rate, from starts of non-zero volume of the arena with the shared clock**;
* ★★★ `torus_shared_clock_open_starts` — **from every such start: the thirty-six triangle
  pointers have tick counts that are recorded facts, their form is within `47/(100 k)` of the
  Minkowski form, of signature `(1, 3)` for `k ≥ 2`; and the messenger's pointer on the first
  triangle's outgoing clock has a tick count, a recorded fact of the same run, which with the
  next moving clock's gives the rate `2J` within `4/(11 k)`.**

## Exact scope

* **Starts of non-zero volume, shrinking with `k`.** The sets have positive symplectic volume
  at each `k` (`towerVolume_turnedStartSet_pos`); the tolerances `1/(10⁹ k)` and
  `1/(10¹⁵ k²)` are those of the limiting-speed arena and are tighter than the six triangles'
  own (`1/(5·10⁶ k)`, `1/(2·10¹² k²)`). This is not robustness uniform in `k`.
* **The turning unitary is any unitary of the whole carrier**, not a product: the starts are
  not product rays.
* **The histories on the fibre are the corpus's**: `torus_family_meeting_history`,
  `torus_family_rest_history`, `torus_family_moving_history`, `famDet_shift_aimed`. What is
  new is the bound of the back-action of forty-seven pointers, and the equalities of
  `RecordLayer/SharedClockArena.lean` that place each pointer's displacement on the fibre.
* **The same tolerances in the readings** as on the two halves: the readings' errors do not
  grow with the number of pointers, the region of starts shrinks instead.
* The arenas with a term between pointers are joined in
  `RecordLayer/SharedClockStoppedReading.lean`, on the fibre.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UA-25, UD-386, UD-392, UD-531, UD-532, UD-533);
`RecordLayer/SharedClockArena.lean` (`sh_shift_left`, `sh_shift_right`, `sh_shift_cross`);
`RecordLayer/TowerOpenStarts.lean` (`tower_drift`, `tower_pair_reading_open`,
`tower_det_count_open`, `tower_rest_reading_open`, `tower_mov_reading_open`);
`RecordLayer/SixTrianglesOneFlow.lean` (`six_triangles_dir`,
`torus_family_six_triangles_one_flow`); `RecordLayer/TorusOneArenaOpenStarts.lean`
(`torus_record_and_two_groups_open_starts`); `RecordLayer/TowerRecordDynamics.lean`
(`turnedStartSet`, `towerVolume_turnedStartSet_pos`).
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Norms and strengths -/

section Norms

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `‖W ⊗ 1‖ ≤ ‖W‖`. -/
theorem norm_kronecker_one_le (W : Matrix ι ι ℂ) : ‖W ⊗ₖ (1 : Matrix κ κ ℂ)‖ ≤ ‖W‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have hx : Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ) (W ⊗ₖ (1 : Matrix κ κ ℂ)) x
      = (EuclideanSpace.equiv (ι × κ) ℂ).symm ((W ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ x.ofLp) := rfl
  rw [hx]
  have hrow : ∀ i k, ((W ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ x.ofLp) (i, k)
      = (W *ᵥ fun l => x.ofLp (l, k)) i := by
    intro i k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
    simp
  have hslice : ∀ k, ∑ i, ‖(W *ᵥ fun l => x.ofLp (l, k)) i‖ ^ 2
      ≤ ‖W‖ ^ 2 * ∑ l, ‖x.ofLp (l, k)‖ ^ 2 := by
    intro k
    have h := Matrix.l2_opNorm_mulVec W
      (WithLp.toLp 2 (fun l => x.ofLp (l, k)) : EuclideanSpace ℂ ι)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)] at h2
    exact h2
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg W),
    ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have := hslice k
  simpa [hrow] using this

end Norms

section Bounds

variable {L : ℕ} [NeZero L] (Q k : ℕ)

set_option synthInstance.maxSize 4096 in
/-- Every observable of the arena with the shared clock has norm at most `1`. -/
theorem norm_shGate_le (j : ℕ) : ‖shGate L Q k j‖ ≤ 1 := by
  unfold shGate
  split_ifs
  · exact norm_pairObs_idem_invol_le_one _ (coincProj_isHermitian _ _ _)
      (coincProj_mul_self _ _ _)
      (kronecker_isHermitian Matrix.isHermitian_one (levelSwap_isHermitian _))
      (by rw [← Matrix.mul_kronecker_mul, one_mul, levelSwap_mul_self,
        Matrix.one_kronecker_one])
  · unfold grandGate joinGate
    split_ifs
    · exact (norm_kronecker_one_le _).trans (norm_sixGates_le k j)
    · exact (norm_one_kronecker_le _).trans (norm_oneGate_le Q k _)

omit [NeZero L] in
theorem shStrength_nonneg (j : ℕ) : 0 ≤ shStrength Q j := by
  unfold shStrength
  split_ifs
  · positivity
  · unfold grandStrength joinStrength
    split_ifs
    · positivity
    · exact oneStrength_nonneg Q _

omit [NeZero L] in
theorem shStrength_le (j : ℕ) : shStrength Q j ≤ 50 / (8 * (Q : ℝ)) := by
  have h16 : 16 / (10 * (Q : ℝ)) ≤ 50 / (8 * (Q : ℝ)) := by
    have h : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
    have e1 : 16 / (10 * (Q : ℝ)) = 16 / 10 * (1 / (Q : ℝ)) := by ring
    have e2 : 50 / (8 * (Q : ℝ)) = 50 / 8 * (1 / (Q : ℝ)) := by ring
    rw [e1, e2]
    nlinarith
  unfold shStrength
  split_ifs
  · exact h16
  · unfold grandStrength joinStrength
    split_ifs
    · exact h16
    · exact oneStrength_le Q _

end Bounds

/-! ### Each kind of pointer, off the fibre -/

section Kinds

variable {L : ℕ} [NeZero L] {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
  (hL : L = 65536 * Q * k) {N : ℕ} (e : GrandIdx L ≃ Fin (N + 1)) (q : GenArena (Fin 1))

/-- **The run of the arena with the shared clock** from the prepared ray with the messenger
`m` turned by `V`, the pointers at `θ`. -/
abbrev shRunFrom (m : GenArena (MsgIdx L)) (V : Matrix.unitaryGroup (GrandIdx L) ℂ)
    (θ : ℕ → KTorus) : ℝ → Tower N 46 :=
  towerRunC (grandH L Q k) (shGate L Q k) (shStrength Q) e 46
    (arenaKick V (shRay hk hQ hL q m)) θ

set_option synthInstance.maxSize 4096 in
/-- A tick count of the run is a recorded fact of the start. -/
theorem sh_fact_of_count (m : GenArena (MsgIdx L)) (V : Matrix.unitaryGroup (GrandIdx L) ℂ)
    (θ : ℕ → KTorus) (j : Fin (46 + 1)) {T : ℝ} {n : ℕ}
    (h : IsTowerCount (shRunFrom hk hQ hL e q m V θ) j T n) :
    gatedStart N 46 (idxArenaEquiv e (arenaKick V (shRay hk hQ hL q m))) θ
      ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact j T n) :=
  (TickReadout.mem_event_startFact _ _ _ _ _).2 h

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- **A triangle's pointer, off the fibre**, with the hypotheses of
`copies_pointer_robust_reading`. -/
theorem sh_pair_reading (m : GenArena (MsgIdx L)) (θ : ℕ → KTorus)
    (hθ : ∀ j, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ j))
    (V : Matrix.unitaryGroup (GrandIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ)))
    (j : Fin (35 + 1)) (a : Fin (11 + 2)) (b : Fin (11 + 1)) (c₁ c₂ cv : Fin 3 → ℤ)
    (hcv : cv = c₂ - c₁) (p₁ p₂ : GenArena (ChartIdx L))
    (hpa : sixClockRays hk hQ hL a = placedRay L Q k c₁ p₁)
    (hpb : sixClockRays hk hQ hL (a.succAbove b) = placedRay L Q k c₂ p₂)
    (hGj : sixGates L k j = pairObs (copiesPairEquiv (ChartIdx L) 11 a b) (clocksNearGate L k))
    {τ D W ρ R A cB : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 6120) (hD : 1 ≤ D) (hDW : D ≤ W)
    (hW : 1000 ≤ W) (hR : 0 < R) (hr1 : ρ * (16 / (Q : ℝ)) ≤ R)
    (hr2 : R ≤ (ρ + 1 / (10 ^ 6 * (k : ℝ))) * (16 / (Q : ℝ))) (hρ : 4 / 5 ≤ ρ)
    (hAl : 19 / 100 ≤ A) (hAu : A ≤ 1 / 4)
    (hS : ∀ t, 0 ≤ t → t ≤ τ * Q * k - τ * Q * k / (D * k) →
      |coincShift (famClockH_isHermitian L Q k) (famClockH_isHermitian L Q k)
          (clocksGate L Q k cv) (-(16 / (10 * (Q : ℝ)))) p₁ p₂ t - A * (1 - Real.cos (R * t))|
        ≤ 41 / 1000)
    (hC : ∀ s t, τ * Q * k - τ * Q * k / (W * k) ≤ s → s ≤ t →
      t ≤ τ * Q * k + τ * Q * k / (W * k) →
      |coincShift (famClockH_isHermitian L Q k) (famClockH_isHermitian L Q k)
          (clocksGate L Q k cv) (-(16 / (10 * (Q : ℝ)))) p₁ p₂ t
        - coincShift (famClockH_isHermitian L Q k) (famClockH_isHermitian L Q k)
          (clocksGate L Q k cv) (-(16 / (10 * (Q : ℝ)))) p₁ p₂ s| ≤ 1 / 1000)
    (hB : famMovB τ D W + (ρ - 4 / 5) * (τ / D) ≤ cB) {t : ℝ}
    (ht : |t - τ * Q * k| ≤ τ * Q * k / (W * k)) :
    ∃ n : ℕ, IsTowerCount (shRunFrom hk hQ hL e q m V θ) ⟨j, by omega⟩ t n
      ∧ |(n : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - ρ * (τ * Q * k)| ≤ (cB + 1) * Q := by
  have hDev := famClockH_isHermitian L Q k
  have hpair : ∀ s : ℝ, coincShift hDev hDev (clocksGate L Q k cv) (-(16 / (10 * (Q : ℝ))))
        p₁ p₂ s
      = freeShift (copiesH_isHermitian hDev (11 + 2)) (sixGates L k j)
          (-(16 / (10 * (Q : ℝ)))) (copiesRay (11 + 2) (sixClockRays hk hQ hL)) s := fun s => by
    rw [coincShift_eq_freeShift, hGj,
      freeShift_copies_pair hDev (clocksNearGate L k) _ 11 a b _ s, hpa, hpb,
      freeShift_clocksNearGate_placed hDev c₁ c₂, hcv]
  exact tower_pair_reading_open (norm_shGate_le Q k) (shStrength_nonneg Q) (shStrength_le Q)
    (by norm_num) (grandH_isHermitian L Q k) (shGate_isHermitian Q k) hk hQ e
    (⟨j, by omega⟩ : Fin (46 + 1)) (shRay hk hQ hL q m) (shStrength_left j (by omega)) cv p₁ p₂
    (fun s => (hpair s).trans (sh_shift_left hk hQ hL q j (by omega) m _ s).symm)
    V hV θ hθ hτ0 hτ hD hDW hW hR hr1 hr2 hρ hAl hAu hS hC hB ht

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- **The detector pointer, off the fibre.** -/
theorem sh_det_count_open (m : GenArena (MsgIdx L)) (V : Matrix.unitaryGroup (GrandIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i)) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : T ≤ 6200 * (Q : ℝ) * k) :
    (freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m T
        ≤ 1 / 100 →
      gatedStart N 46 (idxArenaEquiv e (arenaKick V (shRay hk hQ hL q m))) θ
        ∈ (shReadout L Q k e).semantics.event
          (TickReadout.startFact (⟨36 + 0, by omega⟩ : Fin (46 + 1)) T 0))
    ∧ (13 / 50 ≤ freeShift (famMsgH_isHermitian L k) (famDetProj L Q k)
          (-(575 / (1152 * (Q : ℝ)))) m T →
        freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m T
          ≤ 9 / 10 →
      gatedStart N 46 (idxArenaEquiv e (arenaKick V (shRay hk hQ hL q m))) θ
        ∈ (shReadout L Q k e).semantics.event
          (TickReadout.startFact (⟨36 + 0, by omega⟩ : Fin (46 + 1)) T 1)) := by
  have hpos : ∀ x : GenArena (GrandIdx L), 0 ≤ arenaObs (shGate L Q k (36 + 0)) x := by
    have eG : shGate L Q k (36 + 0)
        = (1 : Matrix (ThirteenIdx L) (ThirteenIdx L) ℂ) ⊗ₖ oneGate L Q k 0 := by
      simp [shGate, joinGate]
    rw [eG]
    exact fun x => arenaObs_proj_nonneg
      (kronecker_isHermitian Matrix.isHermitian_one (oneGate_isHermitian Q k 0))
      (by rw [← Matrix.mul_kronecker_mul, one_mul, oneGate_zero_mul_self]) x
  have hfs : freeShift (grandH_isHermitian L Q k) (shGate L Q k (36 + 0))
        (-(shStrength Q (36 + 0))) (shRay hk hQ hL q m) T
      = freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m
          T := by
    rw [sh_shift_right hk hQ hL q 0 (by omega), shStrength_right 0 (by omega),
      one_shift_det hk hQ hL q m]
    rfl
  obtain ⟨h0, h1⟩ := tower_det_count_open (norm_shGate_le Q k) (shStrength_nonneg Q)
    (shStrength_le Q) (by norm_num) (grandH_isHermitian L Q k) (shGate_isHermitian Q k) hk hQ e
    (⟨36 + 0, by omega⟩ : Fin (46 + 1)) hpos (shRay hk hQ hL q m) V hV θ hθ hT0 hT
  refine ⟨fun h => sh_fact_of_count hk hQ hL e q m V θ _ (h0 ?_),
    fun ha hb => sh_fact_of_count hk hQ hL e q m V θ _ (h1 ?_ ?_)⟩
  · exact hfs.le.trans h
  · exact ha.trans hfs.ge
  · exact hfs.le.trans hb

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- **A resting clock's pointer of the limiting-speed half, off the fibre**, with the
hypotheses of `one_rest_reading_open`. -/
theorem sh_rest_reading_open (j : Fin 10) (sv : Fin 3 → ℕ)
    (hsh : ∀ (m : GenArena (MsgIdx L)) (z t : ℝ),
      freeShift (oneH_isHermitian L Q k) (oneGate L Q k j) z (oneRay hk hQ hL q m) t
        = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (tickClockH_isHermitian (50 / (Q : ℝ))))
          (famRestGate L Q k sv) z (prodRay m tickRay) t)
    (hc : oneStrength Q j = 50 / (8 * (Q : ℝ))) {τ : ℕ} (j' : Fin 4)
    (hsv : ∀ l, 3 * sv l = 4 * τ * isoDir j' l) (hτ : τ ≤ 6144) (i₀ : Fin 3)
    (hi₀ : 12288 ≤ τ * isoDir j' i₀) (V : Matrix.unitaryGroup (GrandIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (46000 * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (46000 * k)) :
    ∃ n : ℕ, gatedStart N 46 (idxArenaEquiv e (arenaKick V (shRay hk hQ hL q
          (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j'))))) θ
        ∈ (shReadout L Q k e).semantics.event
          (TickReadout.startFact (⟨36 + j, by omega⟩ : Fin (46 + 1)) t n)
      ∧ |restReading Q n - 4 * ((τ : ℝ) * Q * k)| ≤ 24 * Q := by
  obtain ⟨n, hn, rd⟩ := tower_rest_reading_open (norm_shGate_le Q k) (shStrength_nonneg Q)
    (shStrength_le Q) (by norm_num) (grandH_isHermitian L Q k) (shGate_isHermitian Q k) hk hQ e
    hL (⟨36 + j, by omega⟩ : Fin (46 + 1)) sv j' (shRay hk hQ hL q _)
    (fun z t => (sh_shift_right hk hQ hL q j (by omega) _ z t).trans (hsh _ z t))
    ((shStrength_right j (by omega)).trans hc) hsv hτ i₀ hi₀ V hV θ hθ ht1 ht2
  exact ⟨n, sh_fact_of_count hk hQ hL e q _ V θ _ hn, rd⟩

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- **A moving clock's pointer of the limiting-speed half, off the fibre**, with the
hypotheses of `one_mov_reading_open`. -/
theorem sh_mov_reading_open (j : Fin 10) (cv : Fin 3 → ℤ)
    (hsh : ∀ (m : GenArena (MsgIdx L)) (z t : ℝ),
      freeShift (oneH_isHermitian L Q k) (oneGate L Q k j) z (oneRay hk hQ hL q m) t
        = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (famClockH_isHermitian L Q k))
          (famMovGate L Q k cv) z (prodRay m (famDevRay hk hQ hL)) t)
    (hc : oneStrength Q j = 16 / (10 * (Q : ℝ))) {τ D W : ℕ} (j' : Fin 4)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, famRelV j' l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7))
    (hB : famMovB τ D W ≤ 12) (V : Matrix.unitaryGroup (GrandIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k)) :
    ∃ n : ℕ, gatedStart N 46 (idxArenaEquiv e (arenaKick V (shRay hk hQ hL q
          (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j'))))) θ
        ∈ (shReadout L Q k e).semantics.event
          (TickReadout.startFact (⟨36 + j, by omega⟩ : Fin (46 + 1)) t n)
      ∧ |(n : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)|
          ≤ (12 + 1) * Q := by
  obtain ⟨n, hn, rd⟩ := tower_mov_reading_open (norm_shGate_le Q k) (shStrength_nonneg Q)
    (shStrength_le Q) (by norm_num) (grandH_isHermitian L Q k) (shGate_isHermitian Q k) hk hQ e
    hL (⟨36 + j, by omega⟩ : Fin (46 + 1)) cv j' (shRay hk hQ hL q _)
    (fun z t => (sh_shift_right hk hQ hL q j (by omega) _ z t).trans (hsh _ z t))
    ((shStrength_right j (by omega)).trans hc) hτ0 hτ hcv hsn i₀ hci hD1 hDW hW hap hB V hV θ
    hθ ht1 ht2
  exact ⟨n, sh_fact_of_count hk hQ hL e q _ V θ _ hn, rd⟩

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★ **The messenger's pointer on the triangles' outgoing clock, off the fibre.** -/
theorem sh_cross_reading_open {τ D W : ℕ} (j' : Fin 4)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144)
    (hcv : ∀ l, famRelV j' l * τ = (((![8192, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ))
    (hsn : ∀ l, 60000 * (|(((![8192, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ)| / W + 152 * τ / 10 ^ 7)
      ≤ 32768)
    (i₀ : Fin 3) (hci : |(((![8192, 0, 0] : Fin 3 → ℤ) i₀ : ℤ) : ℝ)| ≤ 30000) (hD1 : 1 ≤ D)
    (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(((![8192, 0, 0] : Fin 3 → ℤ) i₀ : ℤ) : ℝ)| / D
      - 151 * τ / 10 ^ 7))
    (hB : famMovB τ D W ≤ 12) (V : Matrix.unitaryGroup (GrandIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k)) :
    ∃ n : ℕ, gatedStart N 46 (idxArenaEquiv e (arenaKick V (shRay hk hQ hL q
          (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j'))))) θ
        ∈ (shReadout L Q k e).semantics.event
          (TickReadout.startFact (⟨46, by omega⟩ : Fin (46 + 1)) t n)
      ∧ |(n : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)|
          ≤ (12 + 1) * Q := by
  obtain ⟨n, hn, rd⟩ := tower_mov_reading_open (norm_shGate_le Q k) (shStrength_nonneg Q)
    (shStrength_le Q) (by norm_num) (grandH_isHermitian L Q k) (shGate_isHermitian Q k) hk hQ e
    hL (⟨46, by omega⟩ : Fin (46 + 1)) (![8192, 0, 0] : Fin 3 → ℤ) j' (shRay hk hQ hL q _)
    (fun z t => sh_shift_cross hk hQ hL q _ z t)
    shStrength_cross hτ0 hτ hcv hsn i₀ hci hD1 hDW hW hap hB V hV θ hθ ht1 ht2
  exact ⟨n, sh_fact_of_count hk hQ hL e q _ V θ _ hn, rd⟩

end Kinds

/-! ### The triangles -/

section Triangles

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxSize 4096 in
/-- **One triangle of the six, in the arena with the shared clock, off the fibre**: the
statement of `six_triangles_dir` for this arena's run. -/
theorem sh_triangles_dir {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : GrandIdx L ≃ Fin (N + 1))
    (q : GenArena (Fin 1)) (m : GenArena (MsgIdx L))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (θ : ℕ → KTorus) (hθ : ∀ j, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ j))
    (V : Matrix.unitaryGroup (GrandIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (i : Fin 6) :
    ∃ N0 N1 N2 N3 N4 N5 : ℕ,
      IsTowerCount (shRunFrom hk hQ hL e q m V θ) ⟨6 * i + 0, by omega⟩ tAp N0
      ∧ IsTowerCount (shRunFrom hk hQ hL e q m V θ) ⟨6 * i + 1, by omega⟩ tCp N1
      ∧ IsTowerCount (shRunFrom hk hQ hL e q m V θ) ⟨6 * i + 2, by omega⟩ tAq N2
      ∧ IsTowerCount (shRunFrom hk hQ hL e q m V θ) ⟨6 * i + 3, by omega⟩ tBq N3
      ∧ IsTowerCount (shRunFrom hk hQ hL e q m V θ) ⟨6 * i + 4, by omega⟩ tBs N4
      ∧ IsTowerCount (shRunFrom hk hQ hL e q m V θ) ⟨6 * i + 5, by omega⟩ tCs N5
      ∧ |((N2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (N0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - 4 / 5 * (2560 * (Q : ℝ) * k)| ≤ (17 : ℝ) * Q
      ∧ |((N4 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (N3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - 4 / 5 * (2560 * (Q : ℝ) * k)| ≤ (18 : ℝ) * Q
      ∧ |((N5 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (N1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - 2 * (2560 * (Q : ℝ) * k)| ≤ (21 : ℝ) * Q := by
  have hi := i.isLt
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hd := sixDir_sq i
  have hi₀ := sixAxis_two i
  -- pointer 0: Ap
  have hc30 : ∀ l, |((((fun l => -800 * sixDir i l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 2400 := fun l => by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc20 : 1600 ≤ |((((fun l => -800 * sixDir i l) : Fin 3 → ℤ) (sixAxis i) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨R0, A0, hR0, r10, r20, hAl0, hAu0, hS0, hC0⟩ :=
    torus_family_meeting_history (τ := 1000) (D := 580) (W := 4600)
      hk hQ hL 0 (dirLo Q (sixDir i)) 0 (dirMom k (sixDir i))
      (fun l => by simp) (fun l => dirMom_eq_angle hk hQ1 hL (sixDir i) l)
      (4 / 5) le_rfl (by norm_num)
      (fun h1 h2 => dirRate_mem hk hd h1 h2) (fun l => -(4 / 5) * (sixDir i l : ℝ))
      (rest_dir_rel_le hk hd) (fun l => -800 * sixDir i l) (by norm_num) (by norm_num)
      (fun l => by push_cast; ring)
      (fun l => by
        have h2 := div_le_div_of_nonneg_right (hc30 l) (by norm_num : (0 : ℝ) ≤ 4600)
        push_cast at h2 ⊢
        linarith)
      (sixAxis i) ((hc30 (sixAxis i)).trans (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num)
      (by
        have h2 := div_le_div_of_nonneg_right hc20 (by norm_num : (0 : ℝ) ≤ 580)
        push_cast at h2 ⊢
        linarith)
  simp only [Nat.cast_ofNat] at hS0 hC0
  obtain ⟨N0, hN0, rd0⟩ := sh_pair_reading hk hQ hL e q m θ hθ V hV
    ⟨6 * i + 0, by omega⟩ (kA i 0) (kB i 0) 0 (fun l => -800 * sixDir i l) (fun l => -800 * sixDir
        i l)
    (by funext l; simp; try ring)
    (famRay hk hQ hL 0) (famRay hk hQ hL (dirLo Q (sixDir i)))
    (by rw [sixClockRays, kA_val i 0]; exact clockRayN_zero hk hQ hL i)
    (by rw [sixClockRays, kAB_val i 0 (by norm_num)]; exact clockRayN_out hk hQ hL i)
    (sixGates_eq k i 0 (by norm_num))
    (τ := 1000) (D := 580) (W := 4600) (ρ := 4 / 5) (cB := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR0 r10 r20 (by norm_num) hAl0 hAu0
    hS0 hC0 (by have := famMovB_dir_p; norm_num at this ⊢; linarith) hAp
  -- pointer 1: Cp
  have hc31 : ∀ l, |((((fun l => 800 * sixDir i l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 2400 := fun l => by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc21 : 1600 ≤ |((((fun l => 800 * sixDir i l) : Fin 3 → ℤ) (sixAxis i) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨R1, A1, hR1, r11, r21, hAl1, hAu1, hS1, hC1⟩ :=
    torus_family_meeting_history (τ := 1000) (D := 580) (W := 4600)
      hk hQ hL (dirLo Q (sixDir i)) 0 (dirMom k (sixDir i)) 0
      (fun l => dirMom_eq_angle hk hQ1 hL (sixDir i) l) (fun l => by simp)
      1 (by norm_num) le_rfl
      (fun h1 _ => restRate_mem hk h1) (fun l => 4 / 5 * (sixDir i l : ℝ))
      (dir_rest_rel_le hk hd) (fun l => 800 * sixDir i l) (by norm_num) (by norm_num)
      (fun l => by push_cast; ring)
      (fun l => by
        have h2 := div_le_div_of_nonneg_right (hc31 l) (by norm_num : (0 : ℝ) ≤ 4600)
        push_cast at h2 ⊢
        linarith)
      (sixAxis i) ((hc31 (sixAxis i)).trans (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num)
      (by
        have h2 := div_le_div_of_nonneg_right hc21 (by norm_num : (0 : ℝ) ≤ 580)
        push_cast at h2 ⊢
        linarith)
  simp only [Nat.cast_ofNat] at hS1 hC1
  obtain ⟨N1, hN1, rd1⟩ := sh_pair_reading hk hQ hL e q m θ hθ V hV
    ⟨6 * i + 1, by omega⟩ (kA i 1) (kB i 1) (fun l => -800 * sixDir i l) 0 (fun l => 800 * sixDir
        i l)
    (by funext l; simp; try ring)
    (famRay hk hQ hL (dirLo Q (sixDir i))) (famRay hk hQ hL 0)
    (by rw [sixClockRays, kA_val i 1]; exact clockRayN_out hk hQ hL i)
    (by rw [sixClockRays, kAB_val i 1 (by norm_num)]; exact clockRayN_zero hk hQ hL i)
    (sixGates_eq k i 1 (by norm_num))
    (τ := 1000) (D := 580) (W := 4600) (ρ := 1) (cB := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR1 r11 r21 (by norm_num) hAl1 hAu1
    hS1 hC1 famMovB_dir_p hCp
  -- pointer 2: Aq
  have hc32 : ∀ l, |((((fun l => -5696 * sixDir i l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 17088 := fun l =>
      by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc22 : 11392 ≤ |((((fun l => -5696 * sixDir i l) : Fin 3 → ℤ) (sixAxis i) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨R2, A2, hR2, r12, r22, hAl2, hAu2, hS2, hC2⟩ :=
    torus_family_meeting_history (τ := 3560) (D := 4000) (W := 35000)
      hk hQ hL (dirLo Q (-sixDir i)) (dirLo Q (sixDir i)) (dirMom k (-sixDir i)) (dirMom k (sixDir
          i))
      (fun l => dirMom_eq_angle hk hQ1 hL (-sixDir i) l) (fun l => dirMom_eq_angle hk hQ1 hL
          (sixDir i) l)
      (4 / 5) le_rfl (by norm_num)
      (fun h1 h2 => dirRate_mem hk hd h1 h2) (fun l => -(8 / 5) * (sixDir i l : ℝ))
      (dirBack_dir_rel_le hk hd) (fun l => -5696 * sixDir i l) (by norm_num) (by norm_num)
      (fun l => by push_cast; ring)
      (fun l => by
        have h2 := div_le_div_of_nonneg_right (hc32 l) (by norm_num : (0 : ℝ) ≤ 35000)
        push_cast at h2 ⊢
        linarith)
      (sixAxis i) ((hc32 (sixAxis i)).trans (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num)
      (by
        have h2 := div_le_div_of_nonneg_right hc22 (by norm_num : (0 : ℝ) ≤ 4000)
        push_cast at h2 ⊢
        linarith)
  simp only [Nat.cast_ofNat] at hS2 hC2
  obtain ⟨N2, hN2, rd2⟩ := sh_pair_reading hk hQ hL e q m θ hθ V hV
    ⟨6 * i + 2, by omega⟩ (kA i 2) (kB i 2) (fun l => 4896 * sixDir i l) (fun l => -800 * sixDir i
        l) (fun l => -5696 * sixDir i l)
    (by funext l; simp; try ring)
    (famRay hk hQ hL (dirLo Q (-sixDir i))) (famRay hk hQ hL (dirLo Q (sixDir i)))
    (by rw [sixClockRays, kA_val i 2]; exact clockRayN_back hk hQ hL i)
    (by rw [sixClockRays, kAB_val i 2 (by norm_num)]; exact clockRayN_out hk hQ hL i)
    (sixGates_eq k i 2 (by norm_num))
    (τ := 3560) (D := 4000) (W := 35000) (ρ := 4 / 5) (cB := 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR2 r12 r22 (by norm_num) hAl2 hAu2
    hS2 hC2 (by have := famMovB_dir_q; norm_num at this ⊢; linarith) hAq
  -- pointer 3: Bq
  have hc33 : ∀ l, |((((fun l => 5696 * sixDir i l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 17088 := fun l => by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc23 : 11392 ≤ |((((fun l => 5696 * sixDir i l) : Fin 3 → ℤ) (sixAxis i) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨R3, A3, hR3, r13, r23, hAl3, hAu3, hS3, hC3⟩ :=
    torus_family_meeting_history (τ := 3560) (D := 4000) (W := 35000)
      hk hQ hL (dirLo Q (sixDir i)) (dirLo Q (-sixDir i)) (dirMom k (sixDir i)) (dirMom k (-sixDir
          i))
      (fun l => dirMom_eq_angle hk hQ1 hL (sixDir i) l) (fun l => dirMom_eq_angle hk hQ1 hL
          (-sixDir i) l)
      (4 / 5) le_rfl (by norm_num)
      (fun h1 h2 => dirRate_mem hk (sq_sum_neg hd) h1 h2) (fun l => 8 / 5 * (sixDir i l : ℝ))
      (dir_dirBack_rel_le hk hd) (fun l => 5696 * sixDir i l) (by norm_num) (by norm_num)
      (fun l => by push_cast; ring)
      (fun l => by
        have h2 := div_le_div_of_nonneg_right (hc33 l) (by norm_num : (0 : ℝ) ≤ 35000)
        push_cast at h2 ⊢
        linarith)
      (sixAxis i) ((hc33 (sixAxis i)).trans (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num)
      (by
        have h2 := div_le_div_of_nonneg_right hc23 (by norm_num : (0 : ℝ) ≤ 4000)
        push_cast at h2 ⊢
        linarith)
  simp only [Nat.cast_ofNat] at hS3 hC3
  obtain ⟨N3, hN3, rd3⟩ := sh_pair_reading hk hQ hL e q m θ hθ V hV
    ⟨6 * i + 3, by omega⟩ (kA i 3) (kB i 3) (fun l => -800 * sixDir i l) (fun l => 4896 * sixDir i
        l) (fun l => 5696 * sixDir i l)
    (by funext l; simp; try ring)
    (famRay hk hQ hL (dirLo Q (sixDir i))) (famRay hk hQ hL (dirLo Q (-sixDir i)))
    (by rw [sixClockRays, kA_val i 3]; exact clockRayN_out hk hQ hL i)
    (by rw [sixClockRays, kAB_val i 3 (by norm_num)]; exact clockRayN_back hk hQ hL i)
    (sixGates_eq k i 3 (by norm_num))
    (τ := 3560) (D := 4000) (W := 35000) (ρ := 4 / 5) (cB := 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR3 r13 r23 (by norm_num) hAl3 hAu3
    hS3 hC3 (by have := famMovB_dir_q; norm_num at this ⊢; linarith) hBq
  -- pointer 4: Bs
  have hc34 : ∀ l, |((((fun l => 4896 * sixDir i l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 14688 := fun l => by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc24 : 9792 ≤ |((((fun l => 4896 * sixDir i l) : Fin 3 → ℤ) (sixAxis i) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨R4, A4, hR4, r14, r24, hAl4, hAu4, hS4, hC4⟩ :=
    torus_family_meeting_history (τ := 6120) (D := 3400) (W := 32500)
      hk hQ hL 0 (dirLo Q (-sixDir i)) 0 (dirMom k (-sixDir i))
      (fun l => by simp) (fun l => dirMom_eq_angle hk hQ1 hL (-sixDir i) l)
      (4 / 5) le_rfl (by norm_num)
      (fun h1 h2 => dirRate_mem hk (sq_sum_neg hd) h1 h2) (fun l => 4 / 5 * (sixDir i l : ℝ))
      (rest_dirBack_rel_le hk hd) (fun l => 4896 * sixDir i l) (by norm_num) (by norm_num)
      (fun l => by push_cast; ring)
      (fun l => by
        have h2 := div_le_div_of_nonneg_right (hc34 l) (by norm_num : (0 : ℝ) ≤ 32500)
        push_cast at h2 ⊢
        linarith)
      (sixAxis i) ((hc34 (sixAxis i)).trans (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num)
      (by
        have h2 := div_le_div_of_nonneg_right hc24 (by norm_num : (0 : ℝ) ≤ 3400)
        push_cast at h2 ⊢
        linarith)
  simp only [Nat.cast_ofNat] at hS4 hC4
  obtain ⟨N4, hN4, rd4⟩ := sh_pair_reading hk hQ hL e q m θ hθ V hV
    ⟨6 * i + 4, by omega⟩ (kA i 4) (kB i 4) 0 (fun l => 4896 * sixDir i l) (fun l => 4896 * sixDir
        i l)
    (by funext l; simp; try ring)
    (famRay hk hQ hL 0) (famRay hk hQ hL (dirLo Q (-sixDir i)))
    (by rw [sixClockRays, kA_val i 4]; exact clockRayN_zero hk hQ hL i)
    (by rw [sixClockRays, kAB_val i 4 (by norm_num)]; exact clockRayN_back hk hQ hL i)
    (sixGates_eq k i 4 (by norm_num))
    (τ := 6120) (D := 3400) (W := 32500) (ρ := 4 / 5) (cB := 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR4 r14 r24 (by norm_num) hAl4 hAu4
    hS4 hC4 (by have := famMovB_dir_s; norm_num at this ⊢; linarith) hBs
  -- pointer 5: Cs
  have hc35 : ∀ l, |((((fun l => -4896 * sixDir i l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 14688 := fun l =>
      by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc25 : 9792 ≤ |((((fun l => -4896 * sixDir i l) : Fin 3 → ℤ) (sixAxis i) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨R5, A5, hR5, r15, r25, hAl5, hAu5, hS5, hC5⟩ :=
    torus_family_meeting_history (τ := 6120) (D := 3400) (W := 32500)
      hk hQ hL (dirLo Q (-sixDir i)) 0 (dirMom k (-sixDir i)) 0
      (fun l => dirMom_eq_angle hk hQ1 hL (-sixDir i) l) (fun l => by simp)
      1 (by norm_num) le_rfl
      (fun h1 _ => restRate_mem hk h1) (fun l => -(4 / 5) * (sixDir i l : ℝ))
      (dirBack_rest_rel_le hk hd) (fun l => -4896 * sixDir i l) (by norm_num) (by norm_num)
      (fun l => by push_cast; ring)
      (fun l => by
        have h2 := div_le_div_of_nonneg_right (hc35 l) (by norm_num : (0 : ℝ) ≤ 32500)
        push_cast at h2 ⊢
        linarith)
      (sixAxis i) ((hc35 (sixAxis i)).trans (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num)
      (by
        have h2 := div_le_div_of_nonneg_right hc25 (by norm_num : (0 : ℝ) ≤ 3400)
        push_cast at h2 ⊢
        linarith)
  simp only [Nat.cast_ofNat] at hS5 hC5
  obtain ⟨N5, hN5, rd5⟩ := sh_pair_reading hk hQ hL e q m θ hθ V hV
    ⟨6 * i + 5, by omega⟩ (kA i 5) (kB i 5) (fun l => 4896 * sixDir i l) 0 (fun l => -4896 *
        sixDir i l)
    (by funext l; simp; try ring)
    (famRay hk hQ hL (dirLo Q (-sixDir i))) (famRay hk hQ hL 0)
    (by rw [sixClockRays, kA_val i 5]; exact clockRayN_back hk hQ hL i)
    (by rw [sixClockRays, kAB_val i 5 (by norm_num)]; exact clockRayN_zero hk hQ hL i)
    (sixGates_eq k i 5 (by norm_num))
    (τ := 6120) (D := 3400) (W := 32500) (ρ := 1) (cB := 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR5 r15 r25 (by norm_num) hAl5 hAu5
    hS5 hC5 famMovB_dir_s hCs
  have w0 := abs_le.1 rd0
  have w1 := abs_le.1 rd1
  have w2 := abs_le.1 rd2
  have w3 := abs_le.1 rd3
  have w4 := abs_le.1 rd4
  have w5 := abs_le.1 rd5
  refine ⟨N0, N1, N2, N3, N4, N5, hN0, hN1, hN2, hN3, hN4, hN5, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith [w0.1, w0.2, w2.1, w2.2]
  · rw [abs_le]
    constructor <;> linarith [w3.1, w3.2, w4.1, w4.2]
  · rw [abs_le]
    constructor <;> linarith [w1.1, w1.2, w5.1, w5.2]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★ **The six triangles in the arena with the shared clock, off the fibre**: the statement
of `torus_family_six_triangles_one_flow` for this arena's run, from the carrier's ray turned
within `1/(10⁹ k)` and the pointers within `1/(10¹⁵ k²)` of `(1/12, 0)`. -/
theorem sh_six_triangles_open {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : GrandIdx L ≃ Fin (N + 1))
    (q : GenArena (Fin 1)) (m : GenArena (MsgIdx L))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (θ : ℕ → KTorus) (hθ : ∀ j, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ j))
    (V : Matrix.unitaryGroup (GrandIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) :
    ∃ N0 N1 N2 N3 N4 N5 : Fin 6 → ℕ,
      (∀ i : Fin 6,
        IsTowerCount (shRunFrom hk hQ hL e q m V θ) ⟨6 * i + 0, by omega⟩ tAp (N0 i)
        ∧ IsTowerCount (shRunFrom hk hQ hL e q m V θ) ⟨6 * i + 1, by omega⟩ tCp (N1 i)
        ∧ IsTowerCount (shRunFrom hk hQ hL e q m V θ) ⟨6 * i + 2, by omega⟩ tAq (N2 i)
        ∧ IsTowerCount (shRunFrom hk hQ hL e q m V θ) ⟨6 * i + 3, by omega⟩ tBq (N3 i)
        ∧ IsTowerCount (shRunFrom hk hQ hL e q m V θ) ⟨6 * i + 4, by omega⟩ tBs (N4 i)
        ∧ IsTowerCount (shRunFrom hk hQ hL e q m V θ) ⟨6 * i + 5, by omega⟩ tCs (N5 i))
      ∧ (∀ x y : Fin 4,
          |gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k) x y - mink4 x y| ≤ 47 / (100 * (k : ℝ)))
      ∧ (∀ i i' : Fin 6,
          |((N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((N5 i' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (N1 i' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))| ≤ (42 : ℝ) * Q)
      ∧ (2 ≤ k →
          0 < form4 (gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) (Pi.single 0 1) (Pi.single 0 1)
          ∧ ∀ w : Fin 4 → ℝ, w ≠ 0 →
            form4 (gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) w (Pi.single 0 1) = 0 →
            form4 (gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) w w < 0) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hT : (0 : ℝ) < 2560 * (Q : ℝ) * k := by positivity
  choose N0 N1 N2 N3 N4 N5 hN using fun i : Fin 6 =>
    sh_triangles_dir hk hQ hL e q m hAp hCp hAq hBq hBs hCs θ hθ V hV i
  have hent : ∀ x y : Fin 4,
      |gram6
          (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
          (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
          (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
          (2560 * (Q : ℝ) * k) x y - mink4 x y| ≤ 47 / (100 * (k : ℝ)) := by
    intro x y
    refine (abs_gram6_sub_le (δ := 21 * Q) hT
      (fun i => (hN i).2.2.2.2.2.2.1.trans (by linarith))
      (fun i => (hN i).2.2.2.2.2.2.2.1.trans (by linarith))
      (fun i => (hN i).2.2.2.2.2.2.2.2) x y).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hQ2 : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
    have e1 : 14 * (21 * (Q : ℝ) * (4 * (2560 * (Q : ℝ) * k) + 21 * Q)) * (100 * k)
        = (Q : ℝ) ^ 2 * (301056000 * (k : ℝ) ^ 2 + 617400 * k) := by ring
    have e2 : 47 * (2560 * (Q : ℝ) * k) ^ 2 = (Q : ℝ) ^ 2 * (308019200 * (k : ℝ) ^ 2) := by
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hQ2.le
  refine ⟨N0, N1, N2, N3, N4, N5,
    fun i => ⟨(hN i).1, (hN i).2.1, (hN i).2.2.1, (hN i).2.2.2.1, (hN i).2.2.2.2.1,
      (hN i).2.2.2.2.2.1⟩, hent, fun i i' => ?_, fun hk2 => ?_⟩
  · have h1 := abs_le.1 (hN i).2.2.2.2.2.2.2.2
    have h2 := abs_le.1 (hN i').2.2.2.2.2.2.2.2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    refine form4_lorentzian_of_near (ε := 47 / (100 * (k : ℝ))) ?_ (gram6_symm _ _ _ _) hent
    rw [div_lt_iff₀ (by positivity)]
    linarith

end Triangles

/-! ### The limiting speed -/

section Speed

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The record and both groups' readings of the rate, from starts of non-zero volume of
the arena with the shared clock.** The statement of `torus_record_and_two_groups_open_starts`
for the arena of forty-seven pointers; pointer `36 + j` is that arena's pointer `j`. -/
theorem torus_shared_clock_speed_open_starts {Q k : ℕ} (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k) {N : ℕ} (e : GrandIdx L ≃ Fin (N + 1))
    (q : GenArena (Fin 1)) :
    (0 < towerVolume N 46 (turnedStartSet e (shRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) 46
          (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)))
        ∧ 0 < towerVolume N 46 (turnedStartSet e (shRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))) 46
          (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2))))
      ∧ (∀ (v : EuclideanSpace ℂ (MsgIdx L)) (hv : v ≠ 0),
        Matrix.toEuclideanLin (famSrcProj L k) v = v →
        ∀ z ∈ turnedStartSet e (shRay hk hQ hL q (Projectivization.mk ℂ v hv)) 46
            (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
          z ∈ (shReadout L Q k e).semantics.event
            (TickReadout.startFact (⟨36 + 0, by omega⟩ : Fin (46 + 1))
              ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) 0))
      ∧ (∀ z ∈ turnedStartSet e (shRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) 46
            (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
          ∀ z' ∈ turnedStartSet e (shRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))) 46
            (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
          (shReadout L Q k e).RecordArrives (⟨36 + 0, by omega⟩ : Fin (46 + 1)) z z'
            ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
            (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q))
      ∧ (∀ z ∈ turnedStartSet e (shRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) 46
            (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
          ∀ {tA tB tD sA sB : ℝ},
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tA →
          tA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tB →
          tB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((6144 : ℕ) : ℝ) * Q * k - ((6144 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tD →
          tD ≤ ((6144 : ℕ) : ℝ) * Q * k + ((6144 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) ≤ sA →
          sA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) ≤ sB →
          sB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) →
          ∃ MA MB MD NA NB : ℕ,
            z ∈ (shReadout L Q k e).semantics.event
                (TickReadout.startFact (⟨36 + 1, by omega⟩ : Fin (46 + 1)) tA MA)
            ∧ z ∈ (shReadout L Q k e).semantics.event
                (TickReadout.startFact (⟨36 + 2, by omega⟩ : Fin (46 + 1)) tB MB)
            ∧ z ∈ (shReadout L Q k e).semantics.event
                (TickReadout.startFact (⟨36 + 3, by omega⟩ : Fin (46 + 1)) tD MD)
            ∧ z ∈ (shReadout L Q k e).semantics.event
                (TickReadout.startFact (⟨36 + 6, by omega⟩ : Fin (46 + 1)) sA NA)
            ∧ z ∈ (shReadout L Q k e).semantics.event
                (TickReadout.startFact (⟨36 + 7, by omega⟩ : Fin (46 + 1)) sB NB)
            ∧ |2560 * (Q : ℝ) * k
                  / ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
                    - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
                ≤ 4 / (23 * (k : ℝ))
            ∧ |24576 * (Q : ℝ) * k / ((MD : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
                ≤ 4 / (235 * (k : ℝ))
            ∧ |1280 * (Q : ℝ) * k
                  / ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
                    - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8)
                      / 4) - 2 * 2|
                ≤ 4 / (11 * (k : ℝ)))
      ∧ (∀ z' ∈ turnedStartSet e (shRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))) 46
            (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
          ∀ {tA tB sA sB : ℝ},
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tA →
          tA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tB →
          tB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) ≤ sA →
          sA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) ≤ sB →
          sB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) →
          ∃ MA MB NA NB : ℕ,
            z' ∈ (shReadout L Q k e).semantics.event
                (TickReadout.startFact (⟨36 + 4, by omega⟩ : Fin (46 + 1)) tA MA)
            ∧ z' ∈ (shReadout L Q k e).semantics.event
                (TickReadout.startFact (⟨36 + 5, by omega⟩ : Fin (46 + 1)) tB MB)
            ∧ z' ∈ (shReadout L Q k e).semantics.event
                (TickReadout.startFact (⟨36 + 8, by omega⟩ : Fin (46 + 1)) sA NA)
            ∧ z' ∈ (shReadout L Q k e).semantics.event
                (TickReadout.startFact (⟨36 + 9, by omega⟩ : Fin (46 + 1)) sB NB)
            ∧ |2560 * (Q : ℝ) * k
                  / ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
                    - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
                ≤ 4 / (23 * (k : ℝ))
            ∧ |3200 * (Q : ℝ) * k
                  / ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                      (-(27 / 2))
                    - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                      (-12)) / 4) - 2 * 2|
                ≤ 4 / (29 * (k : ℝ))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQ0 := one_Q_pos hk hQ
  have hQle : (Q : ℝ) ≤ Q * k := by nlinarith
  have he : (0 : ℝ) ≤ 52 * Q := by positivity
  have hl0 : (0 : ℝ) < 1 / (1000 * (k : ℝ)) := by positivity
  have hTA0 : 0 ≤ ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) := by
    have hl1 : 1 / (1000 * (k : ℝ)) ≤ 1 / 1000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    exact mul_nonneg (by nlinarith) (by linarith)
  have hTAle : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) ≤ 6144 * (Q : ℝ) * k - Q := by
    have h6 : (0 : ℝ) ≤ 6144 * (Q : ℝ) * k - Q := by nlinarith
    nlinarith [mul_nonneg h6 hl0.le]
  have hTAP : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
      ≤ 6144 * (Q : ℝ) * k - 1536 / 2225 * Q := by linarith
  have hTCD : 6144 * (Q : ℝ) * k + 384 / 2875 * Q
      ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q := by nlinarith
  have hTD7 : 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q ≤ 7000 * (Q : ℝ) * k := by
    nlinarith
  have hTD6 : 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q ≤ 6200 * (Q : ℝ) * k := by
    nlinarith
  have hTA6 : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) ≤ 6200 * (Q : ℝ) * k := by
    nlinarith
  have hTD0 : 0 ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q := by nlinarith
  have hTPD : 6144 * (Q : ℝ) * k - 1536 / 2225 * Q
      ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q := by nlinarith
  obtain ⟨hsmall, hbig, hcap⟩ := famDet_shift_aimed (L := L) hk hQ hL
  have hr0 : (0 : ℝ) < 1 / (10 ^ 9 * (k : ℝ)) := by positivity
  have hρ0 : (0 : ℝ) < 1 / (10 ^ 15 * (k : ℝ) ^ 2) := by positivity
  refine ⟨⟨towerVolume_turnedStartSet_pos e _ 46 hr0 hρ0,
      towerVolume_turnedStartSet_pos e _ 46 hr0 hρ0⟩, ?_, ?_, ?_, ?_⟩
  · rintro v hv hPv z ⟨V, hV, θ, hθ, rfl⟩
    exact (sh_det_count_open hk hQ hL e q _ V hV.le θ hθ hTA0 hTA6).1
      (famDet_shift_confined hk hQ hL hv hPv hTA0 le_rfl)
  · rintro z ⟨V, hV, θ, hθ, rfl⟩ z' ⟨V', hV', θ', hθ', rfl⟩
    exact TickReadout.recordArrives_of_facts _ (⟨36 + 0, by omega⟩ : Fin (46 + 1)) hTD0
      ((sh_det_count_open hk hQ hL e q _ V hV.le θ hθ hTA0 hTA6).1 (hsmall _ hTA0 hTAP))
      ((sh_det_count_open hk hQ hL e q _ V hV.le θ hθ hTD0 hTD6).2 (hbig _ hTCD)
        (hcap _ hTPD le_rfl))
      ((sh_det_count_open hk hQ hL e q _ V' hV'.le θ' hθ' hTD0 hTD6).1
        (famDet_shift_missed (L := L) hk hQ hL hTD0 hTD7))
  · rintro z ⟨V, hV, θ, hθ, rfl⟩ tA tB tD sA sB htA1 htA2 htB1 htB2 htD1 htD2 hsA1 hsA2 hsB1
      hsB2
    obtain ⟨MA, hMA, hrA⟩ := sh_rest_reading_open hk hQ hL e q (1 : Fin 10)
      (![20480, 0, 0] : Fin 3 → ℕ) (one_shift_rest1 hk hQ hL q) rfl (τ := 5120) 0
      (fun l => by fin_cases l <;> decide) (by norm_num) 0 (by decide) V hV.le θ hθ htA1 htA2
    obtain ⟨MB, hMB, hrB⟩ := sh_rest_reading_open hk hQ hL e q (2 : Fin 10)
      (![23040, 0, 0] : Fin 3 → ℕ) (one_shift_rest2 hk hQ hL q) rfl (τ := 5760) 0
      (fun l => by fin_cases l <;> decide) (by norm_num) 0 (by decide) V hV.le θ hθ htB1 htB2
    obtain ⟨MD, hMD, hrD⟩ := sh_rest_reading_open hk hQ hL e q (3 : Fin 10)
      (![24576, 0, 0] : Fin 3 → ℕ) (one_shift_rest3 hk hQ hL q) rfl (τ := 6144) 0
      (fun l => by fin_cases l <;> decide) (by norm_num) 0 (by decide) V hV.le θ hθ htD1 htD2
    have hEA : ∀ l, famRelV 0 l * ((5120 : ℕ) : ℝ)
        = (((![8192, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
      intro l
      fin_cases l <;> norm_num [famRelV, isoDir]
    have hEB : ∀ l, famRelV 0 l * ((5760 : ℕ) : ℝ)
        = (((![9216, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
      intro l
      fin_cases l <;> norm_num [famRelV, isoDir]
    have hBA : famMovB ((5120 : ℕ) : ℝ) ((2800 : ℕ) : ℝ) ((32000 : ℕ) : ℝ) ≤ 12 := by
      have hπ := Real.pi_lt_d2
      unfold famMovB
      norm_num
      linarith
    have hBB : famMovB ((5760 : ℕ) : ℝ) ((2800 : ℕ) : ℝ) ((32000 : ℕ) : ℝ) ≤ 12 := by
      have hπ := Real.pi_lt_d2
      unfold famMovB
      norm_num
      linarith
    obtain ⟨NA, hNA, hNAb⟩ := sh_mov_reading_open hk hQ hL e q (6 : Fin 10)
      (![8192, 0, 0] : Fin 3 → ℤ) (one_shift_mov1 hk hQ hL q) rfl (τ := 5120) (D := 2800)
      (W := 32000) 0 (by norm_num) (by norm_num) hEA (fun l => by fin_cases l <;> norm_num)
      0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hBA V hV.le θ hθ
      hsA1 hsA2
    obtain ⟨NB, hNB, hNBb⟩ := sh_mov_reading_open hk hQ hL e q (7 : Fin 10)
      (![9216, 0, 0] : Fin 3 → ℤ) (one_shift_mov2 hk hQ hL q) rfl (τ := 5760) (D := 2800)
      (W := 32000) 0 (by norm_num) (by norm_num) hEB (fun l => by fin_cases l <;> norm_num)
      0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hBB V hV.le θ hθ
      hsB1 hsB2
    have hmA := abs_le.1 (mov_reading_le_of_count (c₀ := 8) hNAb)
    have hmB := abs_le.1 (mov_reading_le_of_count (c₀ := 9) hNBb)
    have hA' := abs_le.1 hrA
    have hB' := abs_le.1 hrB
    have hD' := abs_le.1 hrD
    refine ⟨MA, MB, MD, NA, NB, hMA, hMB, hMD, hNA, hNB, ?_, ?_, ?_⟩
    · have h1 : |(restReading Q MB - restReading Q MA) - 2560 * (Q : ℝ) * k| ≤ 2 * (52 * Q) := by
        push_cast at hA' hB'
        rw [abs_le]
        constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2]
      have hlt : 2 * (52 * (Q : ℝ)) < 2560 * (Q : ℝ) * k := by nlinarith
      have h2 := (abs_div_sub_one_le h1 he hlt).trans
        (speed_error_le hQ0 hk1 (by norm_num : (0 : ℝ) < 23) (by norm_num))
      have e4 : restReading Q MB - restReading Q MA
          = 4 * ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
            - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) := by
        unfold restReading
        ring
      rw [e4] at h2
      exact (abs_div_sub_rate_le h2).trans (le_of_eq (by ring))
    · have h1 : |restReading Q MD - 24576 * (Q : ℝ) * k| ≤ 2 * (52 * Q) := by
        push_cast at hD'
        rw [abs_le]
        constructor <;> linarith [hD'.1, hD'.2]
      have hlt : 2 * (52 * (Q : ℝ)) < 24576 * (Q : ℝ) * k := by nlinarith
      have h2 := (abs_div_sub_one_le h1 he hlt).trans
        (speed_error_le hQ0 hk1 (by norm_num : (0 : ℝ) < 235) (by norm_num))
      have e4 : restReading Q MD = 4 * ((MD : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) := by
        unfold restReading
        ring
      rw [e4] at h2
      exact (abs_div_sub_rate_le h2).trans (le_of_eq (by ring))
    · have h1 : |(movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
            - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8)
          - 1280 * (Q : ℝ) * k| ≤ 2 * (52 * Q) := by
        push_cast at hmA hmB
        rw [abs_le]
        constructor <;> linarith [hmA.1, hmA.2, hmB.1, hmB.2]
      have hlt : 2 * (52 * (Q : ℝ)) < 1280 * (Q : ℝ) * k := by nlinarith
      have h2 := (abs_div_sub_one_le h1 he hlt).trans
        (speed_error_le hQ0 hk1 (by norm_num : (0 : ℝ) < 11) (by norm_num))
      have e4 : movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
            - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
          = 4 * ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
              - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8)
                / 4) := by
        ring
      rw [e4] at h2
      exact (abs_div_sub_rate_le h2).trans (le_of_eq (by ring))
  · rintro z' ⟨V, hV, θ, hθ, rfl⟩ tA tB sA sB htA1 htA2 htB1 htB2 hsA1 hsA2 hsB1 hsB2
    obtain ⟨MA, hMA, hrA⟩ := sh_rest_reading_open hk hQ hL e q (4 : Fin 10)
      (![0, 20480, 0] : Fin 3 → ℕ) (one_shift_rest4 hk hQ hL q) rfl (τ := 5120) 1
      (fun l => by fin_cases l <;> decide) (by norm_num) 1 (by decide) V hV.le θ hθ htA1 htA2
    obtain ⟨MB, hMB, hrB⟩ := sh_rest_reading_open hk hQ hL e q (5 : Fin 10)
      (![0, 23040, 0] : Fin 3 → ℕ) (one_shift_rest5 hk hQ hL q) rfl (τ := 5760) 1
      (fun l => by fin_cases l <;> decide) (by norm_num) 1 (by decide) V hV.le θ hθ htB1 htB2
    have hEA : ∀ l, famRelV 1 l * ((5120 : ℕ) : ℝ)
        = (((![-12288, 20480, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
      intro l
      fin_cases l <;> norm_num [famRelV, isoDir]
    have hEB : ∀ l, famRelV 1 l * ((5760 : ℕ) : ℝ)
        = (((![-13824, 23040, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
      intro l
      fin_cases l <;> norm_num [famRelV, isoDir]
    have hBA : famMovB ((5120 : ℕ) : ℝ) ((7000 : ℕ) : ℝ) ((64000 : ℕ) : ℝ) ≤ 12 := by
      have hπ := Real.pi_lt_d2
      unfold famMovB
      norm_num
      linarith
    have hBB : famMovB ((5760 : ℕ) : ℝ) ((8000 : ℕ) : ℝ) ((64000 : ℕ) : ℝ) ≤ 12 := by
      have hπ := Real.pi_lt_d2
      unfold famMovB
      norm_num
      linarith
    obtain ⟨NA, hNA, hNAb⟩ := sh_mov_reading_open hk hQ hL e q (8 : Fin 10)
      (![-12288, 20480, 0] : Fin 3 → ℤ) (one_shift_mov3 hk hQ hL q) rfl (τ := 5120)
      (D := 7000) (W := 64000) 1 (by norm_num) (by norm_num) hEA
      (fun l => by fin_cases l <;> norm_num)
      1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hBA V hV.le θ hθ
      hsA1 hsA2
    obtain ⟨NB, hNB, hNBb⟩ := sh_mov_reading_open hk hQ hL e q (9 : Fin 10)
      (![-13824, 23040, 0] : Fin 3 → ℤ) (one_shift_mov4 hk hQ hL q) rfl (τ := 5760)
      (D := 8000) (W := 64000) 1 (by norm_num) (by norm_num) hEB
      (fun l => by fin_cases l <;> norm_num)
      1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hBB V hV.le θ hθ
      hsB1 hsB2
    have hmA := abs_le.1 (mov_reading_le_of_count (c₀ := -12) hNAb)
    have hmB := abs_le.1 (mov_reading_le_of_count (c₀ := -(27 / 2)) hNBb)
    have hA' := abs_le.1 hrA
    have hB' := abs_le.1 hrB
    refine ⟨MA, MB, NA, NB, hMA, hMB, hNA, hNB, ?_, ?_⟩
    · have h1 : |(restReading Q MB - restReading Q MA) - 2560 * (Q : ℝ) * k| ≤ 2 * (52 * Q) := by
        push_cast at hA' hB'
        rw [abs_le]
        constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2]
      have hlt : 2 * (52 * (Q : ℝ)) < 2560 * (Q : ℝ) * k := by nlinarith
      have h2 := (abs_div_sub_one_le h1 he hlt).trans
        (speed_error_le hQ0 hk1 (by norm_num : (0 : ℝ) < 23) (by norm_num))
      have e4 : restReading Q MB - restReading Q MA
          = 4 * ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
            - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) := by
        unfold restReading
        ring
      rw [e4] at h2
      exact (abs_div_sub_rate_le h2).trans (le_of_eq (by ring))
    · have h1 : |(movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (-(27 / 2))
            - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-12))
          - 3200 * (Q : ℝ) * k| ≤ 2 * (52 * Q) := by
        push_cast at hmA hmB
        rw [abs_le]
        constructor <;> linarith [hmA.1, hmA.2, hmB.1, hmB.2]
      have hlt : 2 * (52 * (Q : ℝ)) < 3200 * (Q : ℝ) * k := by nlinarith
      have h2 := (abs_div_sub_one_le h1 he hlt).trans
        (speed_error_le hQ0 hk1 (by norm_num : (0 : ℝ) < 29) (by norm_num))
      have e4 : movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (-(27 / 2))
            - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-12)
          = 4 * ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                (-(27 / 2))
              - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-12))
                / 4) := by
        ring
      rw [e4] at h2
      exact (abs_div_sub_rate_le h2).trans (le_of_eq (by ring))

end Speed

/-! ### The shared clock -/

section Main

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **One clock read by the metric's pointers and by the messenger's, from starts of
non-zero volume.** The arena of forty-seven pointers and one energy. For every start with the
carrier's ray turned by a unitary within `1/(10⁹ k)` of the identity and every pointer within
`1/(10¹⁵ k²)` of `(1/12, 0)`:

1. *The metric*, whatever the messenger's ray: the thirty-six pointers of the six triangles
   have tick counts at their reading times, recorded facts of the run; the form of the
   eighteen readings is within `47/(100 k)` of the Minkowski form in every entry; the six
   readings of the resting clock agree within `42 Q`; for `k ≥ 2` the form has signature
   `(1, 3)`. Pointers `0` and `2` read copy `1`, the first triangle's outgoing clock.
2. *The shared clock*, with the family's messenger along the first axis: the forty-seventh
   pointer, the messenger's on copy `1`, has a tick count at every reading time near
   `5120 Q k`, a recorded fact of the same run, and with the count of the moving clock met
   near `5760 Q k` it gives distance over elapsed clock time within `4/(11 k)` of `2 · 2`. -/
theorem torus_shared_clock_open_starts {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : GrandIdx L ≃ Fin (N + 1)) (q : GenArena (Fin 1)) :
    (∀ (m : GenArena (MsgIdx L)),
      ∀ z ∈ turnedStartSet e (shRay hk hQ hL q m) 46
          (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
      ∀ {tAp tCp tAq tBq tBs tCs : ℝ},
        |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k) →
        |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k) →
        |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k) →
        |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k) →
        |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k) →
        |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k) →
    ∃ N0 N1 N2 N3 N4 N5 : Fin 6 → ℕ,
          (∀ i : Fin 6,
            z ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact
                (⟨6 * i + 0, by omega⟩ : Fin (46 + 1)) tAp (N0 i))
            ∧ z ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact
                (⟨6 * i + 1, by omega⟩ : Fin (46 + 1)) tCp (N1 i))
            ∧ z ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact
                (⟨6 * i + 2, by omega⟩ : Fin (46 + 1)) tAq (N2 i))
            ∧ z ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact
                (⟨6 * i + 3, by omega⟩ : Fin (46 + 1)) tBq (N3 i))
            ∧ z ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact
                (⟨6 * i + 4, by omega⟩ : Fin (46 + 1)) tBs (N4 i))
            ∧ z ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact
                (⟨6 * i + 5, by omega⟩ : Fin (46 + 1)) tCs (N5 i)))
          ∧ (∀ x y : Fin 4,
              |gram6
                  (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                  (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                  (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                  (2560 * (Q : ℝ) * k) x y - mink4 x y| ≤ 47 / (100 * (k : ℝ)))
          ∧ (∀ i i' : Fin 6,
              |((N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                  - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                - ((N5 i' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                  - (N1 i' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))| ≤ (42 : ℝ) * Q)
          ∧ (2 ≤ k →
              0 < form4 (gram6
                  (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                  (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                  (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                  (2560 * (Q : ℝ) * k)) (Pi.single 0 1) (Pi.single 0 1)
              ∧ ∀ w : Fin 4 → ℝ, w ≠ 0 →
                form4 (gram6
                  (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                  (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                  (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                  (2560 * (Q : ℝ) * k)) w (Pi.single 0 1) = 0 →
                form4 (gram6
                  (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                  (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                  (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                  (2560 * (Q : ℝ) * k)) w w < 0))
      ∧ (∀ z ∈ turnedStartSet e (shRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) 46
            (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
          ∀ {sA sB : ℝ},
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) ≤ sA →
          sA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) ≤ sB →
          sB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) →
          ∃ NA NB : ℕ,
            z ∈ (shReadout L Q k e).semantics.event
                (TickReadout.startFact (⟨46, by omega⟩ : Fin (46 + 1)) sA NA)
            ∧ z ∈ (shReadout L Q k e).semantics.event
                (TickReadout.startFact (⟨36 + 7, by omega⟩ : Fin (46 + 1)) sB NB)
            ∧ |1280 * (Q : ℝ) * k
                  / ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
                    - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8)
                      / 4) - 2 * 2|
                ≤ 4 / (11 * (k : ℝ))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ0 := one_Q_pos hk hQ
  have hQle : (Q : ℝ) ≤ Q * k := by nlinarith
  have he : (0 : ℝ) ≤ 52 * Q := by positivity
  refine ⟨?_, ?_⟩
  · rintro m z ⟨V, hV, θ, hθ, rfl⟩ tAp tCp tAq tBq tBs tCs hAp hCp hAq hBq hBs hCs
    obtain ⟨N0, N1, N2, N3, N4, N5, hc, hform, hrest, hsig⟩ :=
      sh_six_triangles_open hk hQ hL e q m hAp hCp hAq hBq hBs hCs θ hθ V hV.le
    exact ⟨N0, N1, N2, N3, N4, N5,
      fun i => ⟨sh_fact_of_count hk hQ hL e q m V θ _ (hc i).1,
        sh_fact_of_count hk hQ hL e q m V θ _ (hc i).2.1,
        sh_fact_of_count hk hQ hL e q m V θ _ (hc i).2.2.1,
        sh_fact_of_count hk hQ hL e q m V θ _ (hc i).2.2.2.1,
        sh_fact_of_count hk hQ hL e q m V θ _ (hc i).2.2.2.2.1,
        sh_fact_of_count hk hQ hL e q m V θ _ (hc i).2.2.2.2.2⟩,
      hform, hrest, hsig⟩
  · rintro z ⟨V, hV, θ, hθ, rfl⟩ sA sB hsA1 hsA2 hsB1 hsB2
    have hEA : ∀ l, famRelV 0 l * ((5120 : ℕ) : ℝ)
        = (((![8192, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
      intro l
      fin_cases l <;> norm_num [famRelV, isoDir]
    have hEB : ∀ l, famRelV 0 l * ((5760 : ℕ) : ℝ)
        = (((![9216, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
      intro l
      fin_cases l <;> norm_num [famRelV, isoDir]
    have hBA : famMovB ((5120 : ℕ) : ℝ) ((2800 : ℕ) : ℝ) ((32000 : ℕ) : ℝ) ≤ 12 := by
      have hπ := Real.pi_lt_d2
      unfold famMovB
      norm_num
      linarith
    have hBB : famMovB ((5760 : ℕ) : ℝ) ((2800 : ℕ) : ℝ) ((32000 : ℕ) : ℝ) ≤ 12 := by
      have hπ := Real.pi_lt_d2
      unfold famMovB
      norm_num
      linarith
    obtain ⟨NA, hNA, hNAb⟩ := sh_cross_reading_open hk hQ hL e q (τ := 5120) (D := 2800)
      (W := 32000) 0 (by norm_num) (by norm_num) hEA (fun l => by fin_cases l <;> norm_num)
      0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hBA V hV.le θ hθ
      hsA1 hsA2
    obtain ⟨NB, hNB, hNBb⟩ := sh_mov_reading_open hk hQ hL e q (7 : Fin 10)
      (![9216, 0, 0] : Fin 3 → ℤ) (one_shift_mov2 hk hQ hL q) rfl (τ := 5760) (D := 2800)
      (W := 32000) 0 (by norm_num) (by norm_num) hEB (fun l => by fin_cases l <;> norm_num)
      0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hBB V hV.le θ hθ
      hsB1 hsB2
    have hmA := abs_le.1 (mov_reading_le_of_count (c₀ := 8) hNAb)
    have hmB := abs_le.1 (mov_reading_le_of_count (c₀ := 9) hNBb)
    refine ⟨NA, NB, hNA, hNB, ?_⟩
    have h1 : |(movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
          - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8)
        - 1280 * (Q : ℝ) * k| ≤ 2 * (52 * Q) := by
      push_cast at hmA hmB
      rw [abs_le]
      constructor <;> linarith [hmA.1, hmA.2, hmB.1, hmB.2]
    have hlt : 2 * (52 * (Q : ℝ)) < 1280 * (Q : ℝ) * k := by nlinarith
    have h2 := (abs_div_sub_one_le h1 he hlt).trans
      (speed_error_le hQ0 hk1 (by norm_num : (0 : ℝ) < 11) (by norm_num))
    have e4 : movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
          - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
        = 4 * ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
            - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8)
              / 4) := by
      ring
    rw [e4] at h2
    exact (abs_div_sub_rate_le h2).trans (le_of_eq (by ring))

end Main

end CSD.RecordLayer

end
