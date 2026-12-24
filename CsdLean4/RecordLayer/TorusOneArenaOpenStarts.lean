/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TorusOneArenaRecord
public import CsdLean4.RecordLayer.TorusReceptionHistory
public import CsdLean4.RecordLayer.TriangleOpenPreparation

/-!
# The record and both groups' clocks in one flow, from starts of non-zero volume

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (S6 and S8 of `specs/operational-spacetime-architecture.md`: one arena for the
limiting speed, off the fibre where the profiles vanish), towards #298 and #446. No new
assumption.

`torus_record_and_two_groups_one_flow` (`RecordLayer/TorusOneArenaRecord.lean`) is about the
runs from two prepared starts, on the fibre where no pointer acts back on the carrier. Here
the same statements hold from every start with the carrier's ray turned by a unitary within
`1/(10⁹ k)` of the identity and every pointer within `1/(10¹⁵ k²)` of `(1/12, 0)`: sets of
starts of non-zero symplectic volume. Off the fibre the ten pointers act back on the carrier;
the carrier's matrix changes by at most ten strengths times the pointers' offsets
(`norm_fibreHn_sub_le`), and each pointer's displacement drifts from its history on the fibre
by at most `1/1000` over the run.

* `pointer_count_zero_near`, `pointer_count_one_near` — the count of a pointer started within
  `1/1000` of `1/12` that only advances; `mov_reading_le_of_count`;
* `oneStrength_nonneg`, `oneStrength_le`, `oneGate_zero_mul_self`, `norm_oneGate_le`;
  `oneFibreH`, `oneStartFrom`, ★ `one_run_pointer` — the pointers of the one arena from any
  start; `oneLam`, `oneLam_mul_le`;
* ★★ `one_drift`, `abs_one_shift_sub_le` — every pointer's displacement off the fibre is
  within `oneLam Q k · t` of its displacement on the fibre, up to `6200 Q k`;
* ★★ `one_det_count_open`, `one_rest_reading_open`, `one_mov_reading_open` — the detector
  pointer's counts, a resting clock's reading and a moving clock's reading from such a start;
* ★★★ `torus_record_and_two_groups_open_starts` — **from sets of starts of non-zero volume:
  no confined preparation is recorded at the detector before the cone's time; a record
  arrives there in `[t₀, t₁]` from the family's messenger and not from the messenger sent
  along the second axis; and in those same runs both groups' clocks have tick counts that are
  recorded facts, giving the rate `2J` within `4/(11 k)` along the motion and `4/(23 k)`
  across it.**

## Exact scope

* **The sets of starts shrink with `k`**: radius `1/(10⁹ k)` for the ray and `1/(10¹⁵ k²)` for
  the pointers. They have non-zero volume at each `k`; that is not robustness uniform in `k`.
  The resting clocks' slack sets the size: their swing's error on the fibre is `77/1000`
  against the `1/12` a count allows.
* **The carrier's ray is turned by a unitary of the whole carrier**, so the starts are not
  product rays; the pointers' second angles are free within their bound.
* **No new estimate of the carriers.** The histories are those of
  `RecordLayer/TorusReceptionHistory.lean`; the detector's bounds are those of
  `RecordLayer/TorusOneArenaRecord.lean`.
* **The record's lower end for the family's messenger is the packet's estimate**; the cone's
  statement is part 2, for every confined vector. The clocks read two points of the path
  before the detector, one resting clock is at the detector, and there is no timer, as in
  `torus_record_and_two_groups_one_flow`.
* **The other arenas of `operationalSpacetime_from_sigma` are not joined here.**

References: `specs/BACKLOG.md` #447, #446, #298; `specs/operational-spacetime-architecture.md`
(N1, N3, N4, N10; S6, S8); `specs/unified-record-spacetime-plan.md` (UA-4, UA-7, UA-8, UA-12,
UA-18, UD-385 to UD-388, UO-32); `RecordLayer/TorusOneArenaRecord.lean`
(`torus_record_and_two_groups_one_flow`, `one_shift_det`, `famDet_shift_aimed`);
`RecordLayer/TorusReceptionHistory.lean` (`torus_family_rest_history`,
`torus_family_moving_history`, `rest_pointer_robust_reading`);
`RecordLayer/TriangleOpenPreparation.lean` (`family_pointer_robust_reading`);
`RecordLayer/TowerRun.lean` (`towerGatedRun_pointer`, `norm_fibreHn_sub_le`);
`RecordLayer/TowerRecordDynamics.lean` (`turnedStartSet`, `towerVolume_turnedStartSet_pos`,
`window_count`); `RecordLayer/UnifiedFibreDrift.lean` (`freeShift_drift`);
`RecordLayer/UnifiedRayDrift.lean` (`freeShift_ray_drift`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Counts of a pointer started near `1/12` that only advances -/

section PointerCount

variable {X : Type*} {π : X → KTorus} {γ : ℝ → X} {D : ℝ → ℝ} {T η : ℝ}
  {φ : AddCircle (1 : ℝ)}

/-- **No tick while the angle is at most `1/3`.** A pointer started at `1/12 + η`,
`|η| ≤ 1/1000`, whose angle only advances, by `D`: if `1/12 + η + D T ≤ 1/3` its count at `T`
is `0`. -/
theorem pointer_count_zero_near (hT : 0 ≤ T) (hDc : Continuous D) (hDm : Monotone D)
    (hD0 : D 0 = 0)
    (hγ : ∀ u, π (γ u) = pshift (D u) ((((1 / 12 + η : ℝ) : AddCircle (1 : ℝ))), φ))
    (hη : |η| ≤ 1 / 1000) (h : 1 / 12 + η + D T ≤ 1 / 3) :
    IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ T 0 := by
  have a := abs_le.1 hη
  have hc := window_count_zero hDc hDm hγ (a := 0) hT (by rw [hD0]; linarith)
    (by rw [zero_add]; exact h)
  simpa only [zero_add] using hc

/-- **One tick while the angle is in `(1/3, 4/3]`.** A pointer started at `1/12 + η`,
`|η| ≤ 1/1000`, whose angle only advances, by `D`: if `1/3 < 1/12 + η + D T ≤ 4/3` its count
at `T` is `1`. -/
theorem pointer_count_one_near (hT : 0 ≤ T) (hDc : Continuous D) (hDm : Monotone D)
    (hD0 : D 0 = 0)
    (hγ : ∀ u, π (γ u) = pshift (D u) ((((1 / 12 + η : ℝ) : AddCircle (1 : ℝ))), φ))
    (hη : |η| ≤ 1 / 1000) (h1 : 1 / 3 < 1 / 12 + η + D T) (h2 : 1 / 12 + η + D T ≤ 4 / 3) :
    IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ T 1 := by
  have a := abs_le.1 hη
  have hc := window_count hDc hDm hγ (a := 0) hT (by rw [hD0]; linarith)
    (by rw [hD0]; linarith)
  rw [zero_add, hD0, add_zero, sub_zero] at hc
  have hz : tickIndices (1 / 6) (1 / 3) (1 / 12 + η) (D T) = {0} := by
    ext m
    rw [mem_tickIndices, Finset.mem_singleton]
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : (m : ℝ) < 1 := by linarith
      have h6 : (-1 : ℝ) < m := by linarith
      have h7 : m < 1 := by exact_mod_cast h5
      have h8 : (-1 : ℤ) < m := by exact_mod_cast h6
      omega
    · rintro rfl
      constructor <;> push_cast <;> linarith
  rw [hz, Finset.card_singleton] at hc
  simpa only [zero_add] using hc

end PointerCount

/-- A moving reading from a count within `13 Q` of `(4/5) T`: within `52 Q` of
`4 · (4/5) T − (3/4) c₀ · 1024 Q k`. -/
theorem mov_reading_le_of_count {Q k τ c₀ : ℝ} {N : ℕ}
    (h : |(N : ℝ) * (2 * Real.pi / (16 / Q)) - 4 / 5 * (τ * Q * k)| ≤ (12 + 1) * Q) :
    |movReading (Q * k) ((N : ℝ) * (2 * Real.pi / (16 / Q))) c₀
      - (16 / 5 * (τ * Q * k) - 3 / 4 * c₀ * (1024 * (Q * k)))| ≤ 52 * Q := by
  have e : movReading (Q * k) ((N : ℝ) * (2 * Real.pi / (16 / Q))) c₀
      - (16 / 5 * (τ * Q * k) - 3 / 4 * c₀ * (1024 * (Q * k)))
      = 4 * ((N : ℝ) * (2 * Real.pi / (16 / Q)) - 4 / 5 * (τ * Q * k)) := by
    unfold movReading
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

/-! ### The one arena off the fibre -/

section Fibre

variable {L : ℕ} [NeZero L]

theorem tickClockY_mul_self' : tickClockY * tickClockY = 1 := by
  have h := tickClockY_conjTranspose_mul_self
  rwa [tickClockY_isHermitian.eq] at h

theorem oneStrength_nonneg (Q : ℕ) : ∀ j, 0 ≤ oneStrength Q j
  | 0 => by show (0 : ℝ) ≤ 575 / (1152 * (Q : ℝ)); positivity
  | 1 | 2 | 3 | 4 | 5 => by show (0 : ℝ) ≤ 50 / (8 * (Q : ℝ)); positivity
  | 6 | 7 | 8 | 9 => by show (0 : ℝ) ≤ 16 / (10 * (Q : ℝ)); positivity
  | _ + 10 => le_rfl

theorem oneStrength_le (Q : ℕ) : ∀ j, oneStrength Q j ≤ 50 / (8 * (Q : ℝ))
  | 0 => by
    show 575 / (1152 * (Q : ℝ)) ≤ 50 / (8 * (Q : ℝ))
    have h : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
    have e1 : 575 / (1152 * (Q : ℝ)) = 575 / 1152 * (1 / (Q : ℝ)) := by ring
    have e2 : 50 / (8 * (Q : ℝ)) = 50 / 8 * (1 / (Q : ℝ)) := by ring
    rw [e1, e2]
    nlinarith
  | 1 | 2 | 3 | 4 | 5 => le_rfl
  | 6 | 7 | 8 | 9 => by
    show 16 / (10 * (Q : ℝ)) ≤ 50 / (8 * (Q : ℝ))
    have h : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
    have e1 : 16 / (10 * (Q : ℝ)) = 16 / 10 * (1 / (Q : ℝ)) := by ring
    have e2 : 50 / (8 * (Q : ℝ)) = 50 / 8 * (1 / (Q : ℝ)) := by ring
    rw [e1, e2]
    nlinarith
  | _ + 10 => by show (0 : ℝ) ≤ 50 / (8 * (Q : ℝ)); positivity

/-- The detector's observable is a projector. -/
theorem oneGate_zero_mul_self (Q k : ℕ) :
    oneGate L Q k 0 * oneGate L Q k 0 = oneGate L Q k 0 := by
  show famDetProj L Q k ⊗ₖ (1 : Matrix (OneTail L) (OneTail L) ℂ)
      * famDetProj L Q k ⊗ₖ (1 : Matrix (OneTail L) (OneTail L) ℂ)
    = famDetProj L Q k ⊗ₖ (1 : Matrix (OneTail L) (OneTail L) ℂ)
  rw [← Matrix.mul_kronecker_mul, famDetProj_mul_self, one_mul]

set_option synthInstance.maxSize 4096 in
/-- Every observable of the one arena has norm at most `1`. -/
theorem norm_oneGate_le (Q k : ℕ) : ∀ j, ‖oneGate L Q k j‖ ≤ 1
  | 0 => norm_le_one_of_isHermitian_idem
      (kronecker_isHermitian (famDetProj_isHermitian Q k) Matrix.isHermitian_one)
      (oneGate_zero_mul_self Q k)
  | 1 | 2 | 3 | 4 | 5 =>
    norm_pairObs_idem_invol_le_one _ (coincProj_isHermitian _ _ _) (coincProj_mul_self _ _ _)
      (kronecker_isHermitian Matrix.isHermitian_one tickClockY_isHermitian)
      (by rw [← Matrix.mul_kronecker_mul, one_mul, tickClockY_mul_self',
        Matrix.one_kronecker_one])
  | 6 | 7 | 8 | 9 =>
    norm_pairObs_idem_invol_le_one _ (coincProj_isHermitian _ _ _) (coincProj_mul_self _ _ _)
      (kronecker_isHermitian Matrix.isHermitian_one (levelSwap_isHermitian _))
      (by rw [← Matrix.mul_kronecker_mul, one_mul, levelSwap_mul_self,
        Matrix.one_kronecker_one])
  | _ + 10 => by
    show ‖(0 : Matrix (OneIdx L) (OneIdx L) ℂ)‖ ≤ 1
    rw [norm_zero]
    exact zero_le_one

variable (L) in
/-- **The carrier's matrix on a fibre of the one arena**: the uncoupled matrix plus the ten
observables with the pointers' conserved profile values. -/
abbrev oneFibreH (Q k : ℕ) (θ : ℕ → KTorus) : Matrix (OneIdx L) (OneIdx L) ℂ :=
  fibreHn (oneH L Q k) (oneGate L Q k)
    (fun i => (scaledTrainF_periodic (oneStrength Q i)).lift (θ i).2) 9

theorem oneFibreH_isHermitian (Q k : ℕ) (θ : ℕ → KTorus) : (oneFibreH L Q k θ).IsHermitian :=
  fibreHn_isHermitian (oneH_isHermitian L Q k) (oneGate_isHermitian Q k) _ 9

/-- **A start of the one arena**: the carrier's ray `P` turned by `V`, the pointers at `θ`. -/
def oneStartFrom {N : ℕ} (e : OneIdx L ≃ Fin (N + 1)) (P : GenArena (OneIdx L))
    (V : Matrix.unitaryGroup (OneIdx L) ℂ) (θ : ℕ → KTorus) : Tower N 9 :=
  gatedStart N 9 (idxArenaEquiv e (arenaKick V P)) θ

/-- ★ **The pointers of the one arena from any start.** Pointer `j` is at
`pshift (freeShift G_j z_j)` of its start along the orbit of the fibre's matrix from the
turned ray. -/
theorem one_run_pointer {Q k N : ℕ} (e : OneIdx L ≃ Fin (N + 1)) (P : GenArena (OneIdx L))
    (V : Matrix.unitaryGroup (OneIdx L) ℂ) (θ : ℕ → KTorus) (t : ℝ) (j : Fin 10) :
    towerPointers N 9 ((oneDynamics L Q k e).flow t (oneStartFrom e P V θ)) j
      = pshift (freeShift (oneFibreH_isHermitian Q k θ) (oneGate L Q k j)
          ((scaledTrainF_periodic (oneStrength Q j)).deriv_periodic.lift (θ j).2)
          (arenaKick V P) t) (θ j) :=
  towerGatedRun_pointer e (oneH_isHermitian L Q k) (oneGate_isHermitian Q k)
    (fun j => scaledTrainF_periodic (oneStrength Q j))
    (fun j => contDiff_scaledTrainF (oneStrength Q j)) 9 (arenaKick V P) θ
    (oneFibreH_isHermitian Q k θ) t j

/-- **The drift rate of the one arena** for starts with the ray turned by a unitary within
`1/(10⁹ k)` of the identity and the pointers within `1/(10¹⁵ k²)` of `(1/12, 0)`. -/
def oneLam (Q k : ℕ) : ℝ :=
  1 / (10 ^ 15 * (k : ℝ) ^ 2)
      * (40 * (50 / (8 * (Q : ℝ))) ^ 2 * (6200 * (Q : ℝ) * k) + 14 * (50 / (8 * (Q : ℝ))))
    + 4 * (50 / (8 * (Q : ℝ))) * (1 / (10 ^ 9 * (k : ℝ)))

theorem oneLam_nonneg (Q k : ℕ) : 0 ≤ oneLam Q k := by
  unfold oneLam
  positivity

/-- Over the run the drift is at most `1/1000`. -/
theorem oneLam_mul_le {Q k : ℕ} (hk : 1 ≤ k) (hQ : 0 < (Q : ℝ)) :
    oneLam Q k * (6200 * (Q : ℝ) * k) ≤ 1 / 1000 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have e : oneLam Q k * (6200 * (Q : ℝ) * k)
      = 40 * 38750 ^ 2 / 10 ^ 15 + 14 * 38750 / (10 ^ 15 * (k : ℝ)) + 4 * 38750 / 10 ^ 9 := by
    unfold oneLam
    field_simp
    ring
  rw [e]
  have h1 : 14 * 38750 / (10 ^ 15 * (k : ℝ)) ≤ 14 * 38750 / 10 ^ 15 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have h2 : (40 * 38750 ^ 2 / 10 ^ 15 + 14 * 38750 / 10 ^ 15 + 4 * 38750 / 10 ^ 9 : ℝ)
      ≤ 1 / 1000 := by norm_num
  linarith

end Fibre

/-! ### The drift of every pointer -/

section Drift

variable {L : ℕ} [NeZero L] {Q k : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 4096 in
/-- ★★ **The drift rate of every pointer of the one arena.** For a start with the ray turned by
`V` within `1/(10⁹ k)` of the identity and every pointer within `1/(10¹⁵ k²)` of `(1/12, 0)`,
and a flow time `t_c ≤ 6200 Q k`: the fibre's term, the strength's term and the ray's term of
pointer `j` sum to at most `oneLam Q k`. -/
theorem one_drift (V : Matrix.unitaryGroup (OneIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i)) (j : ℕ) {tc : ℝ}
    (h0 : 0 ≤ tc) (h1 : tc ≤ 6200 * (Q : ℝ) * k) :
    4 * |(scaledTrainF_periodic (oneStrength Q j)).deriv_periodic.lift (θ j).2|
          * ‖oneGate L Q k j‖ * tc * ‖oneFibreH L Q k θ - oneH L Q k‖
        + 2 * |(scaledTrainF_periodic (oneStrength Q j)).deriv_periodic.lift (θ j).2
            - -(oneStrength Q j)| * ‖oneGate L Q k j‖
        + 4 * oneStrength Q j * ‖oneGate L Q k j‖ * ‖V.val - 1‖ ≤ oneLam Q k := by
  obtain ⟨gm, hgm⟩ : ∃ gm : ℝ, gm = 50 / (8 * (Q : ℝ)) := ⟨_, rfl⟩
  have hgm0 : 0 ≤ gm := by rw [hgm]; positivity
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : ℝ, ρ' = 1 / (10 ^ 15 * (k : ℝ) ^ 2) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ' := by rw [hρ']; positivity
  obtain ⟨vb, hvb⟩ : ∃ vb : ℝ, vb = 1 / (10 ^ 9 * (k : ℝ)) := ⟨_, rfl⟩
  have hvb0 : 0 ≤ vb := by rw [hvb]; positivity
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 6200 * (Q : ℝ) * k := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  rw [← hρ'] at hθ
  rw [← hvb] at hV
  rw [← hT] at h1
  have hnear : ∀ i, |(scaledTrainF_periodic (oneStrength Q i)).lift (θ i).2| ≤ gm * ρ'
      ∧ |(scaledTrainF_periodic (oneStrength Q i)).deriv_periodic.lift (θ i).2| ≤ gm
      ∧ |(scaledTrainF_periodic (oneStrength Q i)).deriv_periodic.lift (θ i).2
          - -(oneStrength Q i)| ≤ gm * (7 * ρ') := fun i => by
    obtain ⟨η, x, hη, hx, h1, h2⟩ := hθ i
    exact scaledTrainF_near (g := oneStrength Q i) h2
      (by rw [abs_of_nonneg (oneStrength_nonneg Q i), hgm]; exact oneStrength_le Q i) hx.le
  have hE : ‖oneFibreH L Q k θ - oneH L Q k‖ ≤ 10 * (gm * ρ') := by
    refine (norm_fibreHn_sub_le _ _ _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => gm * ρ') fun i _ => ?_).trans (le_of_eq ?_)
    · have := mul_le_mul (hnear i).1 (norm_oneGate_le (L := L) Q k i)
        (norm_nonneg (oneGate L Q k i)) (by positivity)
      linarith
    · simp
  have hG0 := norm_nonneg (oneGate L Q k j)
  have hE0 := norm_nonneg (oneFibreH L Q k θ - oneH L Q k)
  have s1 : |(scaledTrainF_periodic (oneStrength Q j)).deriv_periodic.lift (θ j).2|
      * ‖oneGate L Q k j‖ ≤ gm * 1 :=
    mul_le_mul (hnear j).2.1 (norm_oneGate_le Q k j) hG0 hgm0
  have s2 := mul_le_mul s1 h1 h0 (by positivity : (0 : ℝ) ≤ gm * 1)
  have s3 := mul_le_mul s2 hE hE0 (by positivity : (0 : ℝ) ≤ gm * 1 * T)
  have s4 : |(scaledTrainF_periodic (oneStrength Q j)).deriv_periodic.lift (θ j).2
      - -(oneStrength Q j)| * ‖oneGate L Q k j‖ ≤ gm * (7 * ρ') * 1 :=
    mul_le_mul (hnear j).2.2 (norm_oneGate_le Q k j) hG0 (by positivity)
  have s5 : ‖oneGate L Q k j‖ * ‖V.val - 1‖ ≤ 1 * vb :=
    mul_le_mul (norm_oneGate_le Q k j) hV (norm_nonneg _) zero_le_one
  have s6 : oneStrength Q j * (‖oneGate L Q k j‖ * ‖V.val - 1‖) ≤ gm * (1 * vb) :=
    mul_le_mul (by rw [hgm]; exact oneStrength_le Q j) s5
      (mul_nonneg hG0 (norm_nonneg _)) hgm0
  have e : 4 * (gm * 1 * T * (10 * (gm * ρ'))) + 2 * (gm * (7 * ρ') * 1) + 4 * (gm * (1 * vb))
      = oneLam Q k := by
    rw [oneLam, hgm, hρ', hvb, hT]
    ring
  linarith only [s3, s4, s6, e]

/-- **The displacement of every pointer off the fibre, against the one on the fibre.** Up to
`6200 Q k` they differ by at most `oneLam Q k` times the flow time. -/
theorem abs_one_shift_sub_le (V : Matrix.unitaryGroup (OneIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i)) (j : ℕ)
    (P : GenArena (OneIdx L)) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 6200 * (Q : ℝ) * k) :
    |freeShift (oneFibreH_isHermitian Q k θ) (oneGate L Q k j)
          ((scaledTrainF_periodic (oneStrength Q j)).deriv_periodic.lift (θ j).2)
          (arenaKick V P) t
        - freeShift (oneH_isHermitian L Q k) (oneGate L Q k j) (-(oneStrength Q j)) P t|
      ≤ oneLam Q k * t := by
  have d1 := freeShift_drift (oneH_isHermitian L Q k) (oneFibreH_isHermitian Q k θ)
    (oneGate L Q k j) (-(oneStrength Q j))
    ((scaledTrainF_periodic (oneStrength Q j)).deriv_periodic.lift (θ j).2) (arenaKick V P)
    (T := t) le_rfl h0 le_rfl
  have d2 := freeShift_ray_drift (oneH_isHermitian L Q k) (oneGate L Q k j)
    (-(oneStrength Q j)) V P h0
  simp only [freeShift_zero, sub_zero] at d1 d2
  rw [abs_neg, abs_of_nonneg (oneStrength_nonneg Q j)] at d2
  have hl := mul_le_mul_of_nonneg_right (one_drift V hV θ hθ j h0 h1) h0
  have a1 := abs_le.1 d1
  have a2 := abs_le.1 d2
  rw [abs_le]
  constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]

end Drift

/-! ### Each kind of pointer from a start off the fibre -/

section Kinds

variable {L : ℕ} [NeZero L] {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
  (hL : L = 65536 * Q * k) {N : ℕ} (e : OneIdx L ≃ Fin (N + 1)) (q : GenArena (Fin 1))

include hk hQ in
theorem one_Q_pos : (0 : ℝ) < Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  nlinarith

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★ **The detector pointer from a start off the fibre.** For a start with the ray turned
within `1/(10⁹ k)` and the pointers within `1/(10¹⁵ k²)` of `(1/12, 0)`, and `T ≤ 6200 Q k`:
if the displacement on the fibre is at most `1/100` at `T` the detector pointer has counted
`0` at `T`, and if it is between `13/50` and `9/10` it has counted `1`. Both are recorded
facts of the one arena. -/
theorem one_det_count_open (m : GenArena (MsgIdx L)) (V : Matrix.unitaryGroup (OneIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i)) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : T ≤ 6200 * (Q : ℝ) * k) :
    (freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m T
        ≤ 1 / 100 →
      oneStartFrom e (oneRay hk hQ hL q m) V θ
        ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact (0 : Fin 10) T 0))
    ∧ (13 / 50 ≤ freeShift (famMsgH_isHermitian L k) (famDetProj L Q k)
          (-(575 / (1152 * (Q : ℝ)))) m T →
        freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m T
          ≤ 9 / 10 →
      oneStartFrom e (oneRay hk hQ hL q m) V θ
        ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact (0 : Fin 10) T 1)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ0 := one_Q_pos hk hQ
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  have hρs : 1 / (10 ^ 15 * (k : ℝ) ^ 2) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨η, x, hη, hx, hθ1, hθ2⟩ := hθ 0
  have hη' : |η| ≤ 1 / 1000 := hη.le.trans hρs
  have hg0 : (0 : ℝ) ≤ 575 / (1152 * (Q : ℝ)) := by positivity
  have hzn := (scaledTrainF_near (g := 575 / (1152 * (Q : ℝ))) hθ2
    (abs_of_nonneg hg0).le (hx.le.trans hρs)).2.2
  have hz : (scaledTrainF_periodic (575 / (1152 * (Q : ℝ)))).deriv_periodic.lift (θ 0).2
      ≤ 0 := by
    have a := abs_le.1 hzn
    nlinarith [a.2]
  have hd := abs_le.1 (abs_one_shift_sub_le V hV θ (fun i => hθ i) 0
    (oneRay hk hQ hL q m) hT0 hT)
  rw [one_shift_det hk hQ hL q m,
    show oneStrength Q 0 = 575 / (1152 * (Q : ℝ)) from rfl] at hd
  have hlT : oneLam Q k * T ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_left hT (oneLam_nonneg Q k)).trans (oneLam_mul_le hk hQ0)
  have hDc : Continuous fun u : ℝ => freeShift (oneFibreH_isHermitian Q k θ) (oneGate L Q k 0)
      ((scaledTrainF_periodic (575 / (1152 * (Q : ℝ)))).deriv_periodic.lift (θ 0).2)
      (arenaKick V (oneRay hk hQ hL q m)) u := continuous_freeShift _ _ _ _
  have hG0 : ∀ x : GenArena (OneIdx L), 0 ≤ arenaObs (oneGate L Q k 0) x := fun x =>
    arenaObs_proj_nonneg
      (kronecker_isHermitian (famDetProj_isHermitian Q k) Matrix.isHermitian_one)
      (oneGate_zero_mul_self Q k) x
  have hDm : Monotone fun u : ℝ => freeShift (oneFibreH_isHermitian Q k θ) (oneGate L Q k 0)
      ((scaledTrainF_periodic (575 / (1152 * (Q : ℝ)))).deriv_periodic.lift (θ 0).2)
      (arenaKick V (oneRay hk hQ hL q m)) u := fun a b hab =>
    freeShift_mono_of_nonneg _ _ hG0 hz _ hab
  have hγ : ∀ u, towerPointers N 9
        ((oneDynamics L Q k e).flow u (oneStartFrom e (oneRay hk hQ hL q m) V θ)) (0 : Fin 10)
      = pshift (freeShift (oneFibreH_isHermitian Q k θ) (oneGate L Q k 0)
          ((scaledTrainF_periodic (575 / (1152 * (Q : ℝ)))).deriv_periodic.lift (θ 0).2)
          (arenaKick V (oneRay hk hQ hL q m)) u)
        ((((1 / 12 + η : ℝ) : AddCircle (1 : ℝ))), (θ 0).2) := fun u => by
    rw [one_run_pointer e _ V θ u (0 : Fin 10)]
    exact congrArg (pshift _) (Prod.ext hθ1 rfl)
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
  · rw [TickReadout.mem_event_startFact]
    exact pointer_count_zero_near
      (π := fun z : Tower N 9 => towerPointers N 9 z (0 : Fin 10)) hT0 hDc hDm
      (freeShift_zero _ _ _ _) hγ hη' (by
        have a := abs_le.1 hη'
        linarith [hd.2])
  · rw [TickReadout.mem_event_startFact]
    exact pointer_count_one_near
      (π := fun z : Tower N 9 => towerPointers N 9 z (0 : Fin 10)) hT0 hDc hDm
      (freeShift_zero _ _ _ _) hγ hη' (by
        have a := abs_le.1 hη'
        linarith [hd.1]) (by
        have a := abs_le.1 hη'
        linarith [hd.2])

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★ **A resting clock's pointer from a start off the fibre.** If pointer `j` of the one
arena is the gate of the resting clock at `Q k · sv`, `3 sv = 4 τ n̂_{j'}`, then from a start
with the messenger `j'`, the ray turned within `1/(10⁹ k)` and the pointers within
`1/(10¹⁵ k²)` of `(1/12, 0)`: at every reading time within `T/(46000 k)` of `T = τ Q k` the
pointer has a count that is a recorded fact, and its reading is within `24 Q` of `4 T`. -/
theorem one_rest_reading_open (j : Fin 10) (sv : Fin 3 → ℕ)
    (hsh : ∀ (m : GenArena (MsgIdx L)) (z t : ℝ),
      freeShift (oneH_isHermitian L Q k) (oneGate L Q k j) z (oneRay hk hQ hL q m) t
        = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (tickClockH_isHermitian (50 / (Q : ℝ))))
          (famRestGate L Q k sv) z (prodRay m tickRay) t)
    (hc : oneStrength Q j = 50 / (8 * (Q : ℝ))) {τ : ℕ} (j' : Fin 4)
    (hsv : ∀ l, 3 * sv l = 4 * τ * isoDir j' l) (hτ : τ ≤ 6144) (i₀ : Fin 3)
    (hi₀ : 12288 ≤ τ * isoDir j' i₀) (V : Matrix.unitaryGroup (OneIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (46000 * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (46000 * k)) :
    ∃ n : ℕ, oneStartFrom e (oneRay hk hQ hL q
          (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j'))) V θ
        ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact j t n)
      ∧ |restReading Q n - 4 * ((τ : ℝ) * Q * k)| ≤ 24 * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQ0 := one_Q_pos hk hQ
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  have hρs : 1 / (10 ^ 15 * (k : ℝ) ^ 2) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hτ0 : (0 : ℝ) < τ := by
    have h : 0 < τ := by
      rcases Nat.eq_zero_or_pos τ with h | h
      · rw [h] at hi₀
        omega
      · exact h
    exact_mod_cast h
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  obtain ⟨η, x, hη, hx, hθ1, hθ2⟩ := hθ j
  obtain ⟨hS, hC⟩ := torus_family_rest_history hk hQ hL j' sv hsv hτ i₀ hi₀
  have hDsp : ∀ s, freeShift (oneH_isHermitian L Q k) (oneGate L Q k j) (-(50 / (8 * (Q : ℝ))))
        (oneRay hk hQ hL q
          (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j'))) s
      = coincShift (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
          (tickClockH_isHermitian (50 / (Q : ℝ)))
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (fun _ : Fin 2 => famSite L Q k sv)
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
          (-(50 / (8 * (Q : ℝ))))
          (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j'))
          (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero) s := fun s => by
    rw [hsh, coincShift_eq_freeShift]
    rfl
  have htc : (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (46000 * k) ≤ 6200 * (Q : ℝ) * k := by
    have e : (τ : ℝ) * Q * k / (46000 * k) = τ * Q / 46000 := by field_simp
    rw [e]
    have h1 : (τ : ℝ) * Q ≤ 6144 * Q := mul_le_mul_of_nonneg_right hτr hQ0.le
    have h2 : (τ : ℝ) * Q * k ≤ 6144 * Q * k := mul_le_mul_of_nonneg_right h1 hk0.le
    have h3 : (Q : ℝ) ≤ Q * k := by nlinarith
    nlinarith
  have htc0 : (0 : ℝ) ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (46000 * k) := by positivity
  have hrate := one_drift (L := L) (Q := Q) V hV θ hθ j htc0 htc
  obtain ⟨z', hz'⟩ : ∃ z' : ℝ,
      z' = (scaledTrainF_periodic (oneStrength Q j)).deriv_periodic.lift (θ j).2 := ⟨_, rfl⟩
  rw [← hz', hc] at hrate
  have hrun : ∀ u, towerPointers N 9 ((oneDynamics L Q k e).flow u
        (oneStartFrom e (oneRay hk hQ hL q
          (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j'))) V θ)) j
      = pshift (freeShift (oneFibreH_isHermitian Q k θ) (oneGate L Q k j) z'
          (arenaKick V (oneRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j')))) u)
        (θ j) := fun u => by
    rw [hz']
    exact one_run_pointer e _ V θ u j
  obtain ⟨n, hn, rd⟩ := rest_pointer_robust_reading (oneH_isHermitian L Q k)
    (oneFibreH_isHermitian Q k θ) (oneGate L Q k j)
    (oneRay hk hQ hL q
      (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j'))) V
    (π := fun z : Tower N 9 => towerPointers N 9 z j)
    (γ := fun u => (oneDynamics L Q k e).flow u
      (oneStartFrom e (oneRay hk hQ hL q
        (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j'))) V θ))
    (θ := θ j) (Q := Q) (k := k) (τ := τ) (z' := z') (lam := oneLam Q k) hQ0 hk1 hτ0 hτr hrun hθ1
    (norm_oneGate_le Q k j)
    (fun u h0 h1 => by rw [hDsp]; exact hS u h0 h1)
    (fun s u h0 h1 h2 => by rw [hDsp, hDsp]; exact hC s u h0 h1 h2)
    hrate (hη.le.trans hρs)
    ((mul_le_mul_of_nonneg_left htc (oneLam_nonneg Q k)).trans (oneLam_mul_le hk hQ0))
    (t := t) (by rw [abs_le]; constructor <;> linarith)
  exact ⟨n, (TickReadout.mem_event_startFact _ _ _ _ _).2 hn, rd⟩

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★ **A moving clock's pointer from a start off the fibre.** If pointer `j` of the one arena
is the gate of the moving clock started at `Q k · cv`, under the hypotheses of
`torus_family_moving_count` with `famMovB τ D W ≤ 12`, then from a start with the messenger
`j'`, the ray turned within `1/(10⁹ k)` and the pointers within `1/(10¹⁵ k²)` of `(1/12, 0)`:
at every reading time within `T/(W k)` of `T = τ Q k` the pointer has a count that is a
recorded fact, and the count times the rest tick is within `13 Q` of `(4/5) T`. -/
theorem one_mov_reading_open (j : Fin 10) (cv : Fin 3 → ℤ)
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
    (hB : famMovB τ D W ≤ 12) (V : Matrix.unitaryGroup (OneIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k)) :
    ∃ n : ℕ, oneStartFrom e (oneRay hk hQ hL q
          (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j'))) V θ
        ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact j t n)
      ∧ |(n : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)|
          ≤ (12 + 1) * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQ0 := one_Q_pos hk hQ
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  have hρs : 1 / (10 ^ 15 * (k : ℝ) ^ 2) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hτ0r : (0 : ℝ) < τ := by exact_mod_cast hτ0
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hDWr : (D : ℝ) ≤ W := by exact_mod_cast hDW
  have hWr : (1000 : ℝ) ≤ W := by exact_mod_cast hW
  obtain ⟨η, x, hη, hx, hθ1, hθ2⟩ := hθ j
  obtain ⟨R, A, hR, hRlo, hRhi, hAl, hAu, hS, hC⟩ :=
    torus_family_moving_history (D := D) (W := W) hk hQ hL j' cv hτ0 hτ hcv hsn i₀ hci hD1
      hDW hW hap
  have hDsp : ∀ s, freeShift (oneH_isHermitian L Q k) (oneGate L Q k j)
        (-(16 / (10 * (Q : ℝ))))
        (oneRay hk hQ hL q
          (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j'))) s
      = coincShift (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
          (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ)))
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          (-(16 / (10 * (Q : ℝ))))
          (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j'))
          (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL)) s := fun s => by
    rw [hsh, coincShift_eq_freeShift]
    rfl
  have htc : (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k) ≤ 6200 * (Q : ℝ) * k := by
    have h0 : (0 : ℝ) ≤ (τ : ℝ) * Q * k := by positivity
    have h1 : (τ : ℝ) * Q * k / (W * k) ≤ τ * Q * k / 1000 :=
      div_le_div_of_nonneg_left h0 (by norm_num) (by nlinarith)
    have h2 : (τ : ℝ) * Q * k ≤ 6144 * (Q * k) := by
      have := mul_le_mul_of_nonneg_right hτr (by positivity : (0 : ℝ) ≤ Q * k)
      linarith [show (τ : ℝ) * Q * k = τ * (Q * k) by ring]
    have h3 : (0 : ℝ) ≤ Q * k := by positivity
    nlinarith
  have htc0 : (0 : ℝ) ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k) := by positivity
  have hrate := one_drift (L := L) (Q := Q) V hV θ hθ j htc0 htc
  obtain ⟨z', hz'⟩ : ∃ z' : ℝ,
      z' = (scaledTrainF_periodic (oneStrength Q j)).deriv_periodic.lift (θ j).2 := ⟨_, rfl⟩
  rw [← hz', hc] at hrate
  have hrun : ∀ u, towerPointers N 9 ((oneDynamics L Q k e).flow u
        (oneStartFrom e (oneRay hk hQ hL q
          (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j'))) V θ)) j
      = pshift (freeShift (oneFibreH_isHermitian Q k θ) (oneGate L Q k j) z'
          (arenaKick V (oneRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j')))) u)
        (θ j) := fun u => by
    rw [hz']
    exact one_run_pointer e _ V θ u j
  obtain ⟨n, hn, rd⟩ := family_pointer_robust_reading (oneH_isHermitian L Q k)
    (oneFibreH_isHermitian Q k θ) (oneGate L Q k j)
    (oneRay hk hQ hL q
      (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j'))) V
    (π := fun z : Tower N 9 => towerPointers N 9 z j)
    (γ := fun u => (oneDynamics L Q k e).flow u
      (oneStartFrom e (oneRay hk hQ hL q
        (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j'))) V θ))
    (θ := θ j) (Q := Q) (k := k) (τ := τ) (D := D) (W := W) (z' := z') (ρ := 4 / 5) (R := R)
    (A := A)
    (lam := oneLam Q k) (cB := 12) hQ0 hk1 hτ0r hD1r hDWr hrun hθ1
    (norm_oneGate_le Q k j) hR hRlo hRhi le_rfl hAl hAu
    (fun u h0 h1 => by rw [hDsp]; exact hS u h0 h1)
    (fun s u h0 h1 h2 => by rw [hDsp, hDsp]; exact hC s u h0 h1 h2)
    hrate (hη.le.trans hρs)
    (((mul_le_mul_of_nonneg_left htc (oneLam_nonneg Q k)).trans
      (oneLam_mul_le hk hQ0)).trans (by norm_num))
    (by rw [sub_self, zero_mul, add_zero]; exact hB)
    (t := t) (by rw [abs_le]; constructor <;> linarith)
  exact ⟨n, (TickReadout.mem_event_startFact _ _ _ _ _).2 hn, rd⟩

end Kinds

/-! ### The record and both groups' clocks, from starts of non-zero volume -/

section Main

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The record of the messenger and both groups' readings of its speed in one flow, from
starts of non-zero volume.** The arena of `torus_record_and_two_groups_one_flow`. Write `U₀`,
`U₁` for the starts with the carrier's ray turned by a unitary within `1/(10⁹ k)` of the
identity from the prepared ray with the family's messenger along the first axis, along the
second, and every pointer within `1/(10¹⁵ k²)` of `(1/12, 0)`; and
`t₀ = (6144 Q k − Q)(1 − 1/(1000 k))`, `t₁ = 6144 Q k + (384/2875) Q + (192/14375) Q`.

1. `U₀` and `U₁` have non-zero symplectic volume.
2. *The cone.* For every vector inside the source box, from every start of that kind around
   its prepared ray, "the detector pointer has counted `0` at `t₀`" is a recorded fact.
3. *The record.* For every `z ∈ U₀` and `z' ∈ U₁`, a record arrives at the detector pointer in
   the run from `z` and not in the run from `z'`, in `[t₀, t₁]`.
4. *The same run, read by both groups.* For every `z ∈ U₀`, the resting clocks at
   `20480 Q k`, `23040 Q k` and at the detector and the two moving clocks have tick counts
   that are recorded facts of the run from `z`, with distance over elapsed clock time within
   `4/(23 k)`, `4/(235 k)` and `4/(11 k)` of `2 · 2`.
5. *Across the motion.* For every `z' ∈ U₁`, the same for the two resting and two moving
   clocks on that messenger's path, within `4/(23 k)` and `4/(29 k)` of `2 · 2`. -/
theorem torus_record_and_two_groups_open_starts {Q k : ℕ} (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k) {N : ℕ} (e : OneIdx L ≃ Fin (N + 1))
    (q : GenArena (Fin 1)) :
    (0 < towerVolume N 9 (turnedStartSet e (oneRay hk hQ hL q
          (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) 9
          (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)))
        ∧ 0 < towerVolume N 9 (turnedStartSet e (oneRay hk hQ hL q
          (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))) 9
          (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2))))
      ∧ (∀ (v : EuclideanSpace ℂ (MsgIdx L)) (hv : v ≠ 0),
        Matrix.toEuclideanLin (famSrcProj L k) v = v →
        ∀ z ∈ turnedStartSet e (oneRay hk hQ hL q (Projectivization.mk ℂ v hv)) 9
            (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
          z ∈ (oneReadout L Q k e).semantics.event
            (TickReadout.startFact (0 : Fin 10)
              ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) 0))
      ∧ (∀ z ∈ turnedStartSet e (oneRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) 9
            (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
          ∀ z' ∈ turnedStartSet e (oneRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))) 9
            (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
          (oneReadout L Q k e).RecordArrives (0 : Fin 10) z z'
            ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
            (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q))
      ∧ (∀ z ∈ turnedStartSet e (oneRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) 9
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
            z ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact (1 : Fin 10) tA MA)
            ∧ z ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (2 : Fin 10) tB MB)
            ∧ z ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (3 : Fin 10) tD MD)
            ∧ z ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (6 : Fin 10) sA NA)
            ∧ z ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (7 : Fin 10) sB NB)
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
      ∧ (∀ z' ∈ turnedStartSet e (oneRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))) 9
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
            z' ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (4 : Fin 10) tA MA)
            ∧ z' ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (5 : Fin 10) tB MB)
            ∧ z' ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (8 : Fin 10) sA NA)
            ∧ z' ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (9 : Fin 10) sB NB)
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
  refine ⟨⟨towerVolume_turnedStartSet_pos e _ 9 hr0 hρ0,
      towerVolume_turnedStartSet_pos e _ 9 hr0 hρ0⟩, ?_, ?_, ?_, ?_⟩
  · rintro v hv hPv z ⟨V, hV, θ, hθ, rfl⟩
    exact (one_det_count_open hk hQ hL e q _ V hV.le θ hθ hTA0 hTA6).1
      (famDet_shift_confined hk hQ hL hv hPv hTA0 le_rfl)
  · rintro z ⟨V, hV, θ, hθ, rfl⟩ z' ⟨V', hV', θ', hθ', rfl⟩
    exact TickReadout.recordArrives_of_facts _ (0 : Fin 10) hTD0
      ((one_det_count_open hk hQ hL e q _ V hV.le θ hθ hTA0 hTA6).1 (hsmall _ hTA0 hTAP))
      ((one_det_count_open hk hQ hL e q _ V hV.le θ hθ hTD0 hTD6).2 (hbig _ hTCD)
        (hcap _ hTPD le_rfl))
      ((one_det_count_open hk hQ hL e q _ V' hV'.le θ' hθ' hTD0 hTD6).1
        (famDet_shift_missed (L := L) hk hQ hL hTD0 hTD7))
  · rintro z ⟨V, hV, θ, hθ, rfl⟩ tA tB tD sA sB htA1 htA2 htB1 htB2 htD1 htD2 hsA1 hsA2 hsB1
      hsB2
    obtain ⟨MA, hMA, hrA⟩ := one_rest_reading_open hk hQ hL e q (1 : Fin 10)
      (![20480, 0, 0] : Fin 3 → ℕ) (one_shift_rest1 hk hQ hL q) rfl (τ := 5120) 0
      (fun l => by fin_cases l <;> decide) (by norm_num) 0 (by decide) V hV.le θ hθ htA1 htA2
    obtain ⟨MB, hMB, hrB⟩ := one_rest_reading_open hk hQ hL e q (2 : Fin 10)
      (![23040, 0, 0] : Fin 3 → ℕ) (one_shift_rest2 hk hQ hL q) rfl (τ := 5760) 0
      (fun l => by fin_cases l <;> decide) (by norm_num) 0 (by decide) V hV.le θ hθ htB1 htB2
    obtain ⟨MD, hMD, hrD⟩ := one_rest_reading_open hk hQ hL e q (3 : Fin 10)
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
    obtain ⟨NA, hNA, hNAb⟩ := one_mov_reading_open hk hQ hL e q (6 : Fin 10)
      (![8192, 0, 0] : Fin 3 → ℤ) (one_shift_mov1 hk hQ hL q) rfl (τ := 5120) (D := 2800)
      (W := 32000) 0 (by norm_num) (by norm_num) hEA (fun l => by fin_cases l <;> norm_num)
      0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hBA V hV.le θ hθ
      hsA1 hsA2
    obtain ⟨NB, hNB, hNBb⟩ := one_mov_reading_open hk hQ hL e q (7 : Fin 10)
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
    obtain ⟨MA, hMA, hrA⟩ := one_rest_reading_open hk hQ hL e q (4 : Fin 10)
      (![0, 20480, 0] : Fin 3 → ℕ) (one_shift_rest4 hk hQ hL q) rfl (τ := 5120) 1
      (fun l => by fin_cases l <;> decide) (by norm_num) 1 (by decide) V hV.le θ hθ htA1 htA2
    obtain ⟨MB, hMB, hrB⟩ := one_rest_reading_open hk hQ hL e q (5 : Fin 10)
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
    obtain ⟨NA, hNA, hNAb⟩ := one_mov_reading_open hk hQ hL e q (8 : Fin 10)
      (![-12288, 20480, 0] : Fin 3 → ℤ) (one_shift_mov3 hk hQ hL q) rfl (τ := 5120)
      (D := 7000) (W := 64000) 1 (by norm_num) (by norm_num) hEA
      (fun l => by fin_cases l <;> norm_num)
      1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hBA V hV.le θ hθ
      hsA1 hsA2
    obtain ⟨NB, hNB, hNBb⟩ := one_mov_reading_open hk hQ hL e q (9 : Fin 10)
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

end Main

end CSD.RecordLayer

end
