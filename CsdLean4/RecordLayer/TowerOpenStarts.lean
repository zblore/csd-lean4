/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TorusOneArenaOpenStarts
public import CsdLean4.RecordLayer.SixTrianglesOneFlow

/-!
# Pointers of a carrier with many gated pointers, from starts off the fibre

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP3, task 8; BACKLOG #448 block (6),
item (e); `specs/operational-spacetime-architecture.md` §10. No new assumption.

`RecordLayer/TorusOneArenaOpenStarts.lean` bounds the back-action of ten pointers on the
carrier of the limiting-speed arena, and `copies_pointer_robust_reading`
(`RecordLayer/SixTrianglesOneFlow.lean`) that of thirty-six pointers on thirteen clocks. Both
arguments use the carrier only through its matrix, its observables' norms and its pointers'
strengths. Here they are stated once, for any carrier with at most fifty gated pointers of
strengths at most `50/(8 Q)` and observables of norm at most `1`.

* `towerLam`, `towerLam_nonneg`, `towerLam_mul_le` — the drift rate, and `≤ 1/1000` over the run;
* `towerFibreH`, `towerRunC`, `IsTowerCount`;
* ★★ `tower_drift`, `abs_tower_shift_sub_le` — every pointer's displacement off the fibre is
  within `towerLam · t` of its displacement on the fibre, up to `6200 Q k`;
* ★★ `tower_det_count_open` — a pointer on an observable with expectations `≥ 0`: counts `0`
  and `1` from the displacement on the fibre;
* ★★ `tower_rest_reading_open`, `tower_mov_reading_open` — a pointer whose displacement on the
  fibre is that of the family's messenger with a resting clock, with a moving clock;
* ★★ `tower_pair_reading_open` — a pointer whose displacement on the fibre has the history of a
  meeting of two of the family's clocks.

## Exact scope

* **Starts**: the carrier's ray turned by a unitary within `1/(10⁹ k)` of the identity, every
  pointer within `1/(10¹⁵ k²)` of `(1/12, 0)`. The region shrinks with `k`; this is not
  robustness uniform in `k`.
* **At most fifty pointers**, each of strength at most `50/(8 Q)`; flow times up to
  `6200 Q k`. The number fifty enters the drift rate `towerLam`.
* **No new estimate of a packet.** The histories on the fibre are those of
  `torus_family_rest_history`, `torus_family_moving_history`, or a hypothesis
  (`tower_pair_reading_open`).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UD-386, UD-532);
`RecordLayer/TorusOneArenaOpenStarts.lean` (`one_drift`, `one_det_count_open`,
`one_rest_reading_open`, `one_mov_reading_open`); `RecordLayer/TowerRun.lean`
(`towerGatedRun_pointer`, `norm_fibreHn_sub_le`); `RecordLayer/TriangleOpenPreparation.lean`
(`family_pointer_robust_reading`); `RecordLayer/TorusReceptionHistory.lean`
(`rest_pointer_robust_reading`, `torus_family_rest_history`, `torus_family_moving_history`).
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The drift rate -/

/-- **The drift rate of a carrier with at most fifty pointers** of strengths at most
`50/(8 Q)`, for starts with the ray turned within `1/(10⁹ k)` of the identity and the pointers
within `1/(10¹⁵ k²)` of `(1/12, 0)`. -/
def towerLam (Q k : ℕ) : ℝ :=
  1 / (10 ^ 15 * (k : ℝ) ^ 2)
      * (200 * (50 / (8 * (Q : ℝ))) ^ 2 * (6200 * (Q : ℝ) * k) + 14 * (50 / (8 * (Q : ℝ))))
    + 4 * (50 / (8 * (Q : ℝ))) * (1 / (10 ^ 9 * (k : ℝ)))

theorem towerLam_nonneg (Q k : ℕ) : 0 ≤ towerLam Q k := by
  unfold towerLam
  positivity

/-- Over the run the drift is at most `1/1000`. -/
theorem towerLam_mul_le {Q k : ℕ} (hk : 1 ≤ k) (hQ : 0 < (Q : ℝ)) :
    towerLam Q k * (6200 * (Q : ℝ) * k) ≤ 1 / 1000 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have e : towerLam Q k * (6200 * (Q : ℝ) * k)
      = 200 * 38750 ^ 2 / 10 ^ 15 + 14 * 38750 / (10 ^ 15 * (k : ℝ)) + 4 * 38750 / 10 ^ 9 := by
    unfold towerLam
    field_simp
    ring
  rw [e]
  have h1 : 14 * 38750 / (10 ^ 15 * (k : ℝ)) ≤ 14 * 38750 / 10 ^ 15 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have h2 : (200 * 38750 ^ 2 / 10 ^ 15 + 14 * 38750 / 10 ^ 15 + 4 * 38750 / 10 ^ 9 : ℝ)
      ≤ 1 / 1000 := by norm_num
  linarith

section Gen

variable {ν : Type*} [Fintype ν] [DecidableEq ν] [Nonempty ν] {H : Matrix ν ν ℂ}
  {G : ℕ → Matrix ν ν ℂ} {cs : ℕ → ℝ} {Q k : ℕ}

variable (H G cs) in
/-- **The carrier's matrix on a fibre**: the uncoupled matrix plus the observables with the
pointers' conserved profile values. -/
abbrev towerFibreH (np : ℕ) (θ : ℕ → KTorus) : Matrix ν ν ℂ :=
  fibreHn H G (fun i => (scaledTrainF_periodic (cs i)).lift (θ i).2) np

omit [Fintype ν] [DecidableEq ν] [Nonempty ν] in
theorem towerFibreH_isHermitian (hH : H.IsHermitian) (hG : ∀ j, (G j).IsHermitian)
    (cs : ℕ → ℝ) (np : ℕ) (θ : ℕ → KTorus) : (towerFibreH H G cs np θ).IsHermitian :=
  fibreHn_isHermitian hH hG _ np

variable (H G cs) in
/-- **The run** of the carrier with `np + 1` gated pointers of strengths `cs`, from the ray
`P` and the pointer angles `θ`. -/
abbrev towerRunC {N : ℕ} (e : ν ≃ Fin (N + 1)) (np : ℕ) (P : GenArena ν) (θ : ℕ → KTorus) :
    ℝ → Tower N np :=
  towerGatedRun e H G (f := fun i => scaledTrainF (cs i))
    (fun i => scaledTrainF_periodic (cs i)) (fun i => contDiff_scaledTrainF (cs i)) np P θ

/-- Pointer `j` of the tower has the tick count `m` at the flow time `t`. -/
def IsTowerCount {N np : ℕ} (γ : ℝ → Tower N np) (j : Fin (np + 1)) (t : ℝ) (m : ℕ) : Prop :=
  IsTickCount {x : Tower N np | towerPointers N np x j ∈ readyArc 2}
    {x : Tower N np | towerPointers N np x j ∈ displayArc} γ t m

variable (hGn : ∀ j, ‖G j‖ ≤ 1) (hcs0 : ∀ j, 0 ≤ cs j)
  (hcsle : ∀ j, cs j ≤ 50 / (8 * (Q : ℝ))) {np : ℕ} (hn : np + 1 ≤ 50)

include hGn hcs0 hcsle hn

omit [Nonempty ν] in
set_option maxHeartbeats 800000 in
/-- ★★ **The drift rate of every pointer.** For a start with the ray turned by `V` within
`1/(10⁹ k)` of the identity and every pointer within `1/(10¹⁵ k²)` of `(1/12, 0)`, and a flow
time `t_c ≤ 6200 Q k`: the fibre's term, the strength's term and the ray's term of pointer `j`
sum to at most `towerLam Q k`. -/
theorem tower_drift (V : Matrix.unitaryGroup ν ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i)) (j : ℕ) {tc : ℝ}
    (h0 : 0 ≤ tc) (h1 : tc ≤ 6200 * (Q : ℝ) * k) :
    4 * |(scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2|
          * ‖G j‖ * tc * ‖towerFibreH H G cs np θ - H‖
        + 2 * |(scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2
            - -(cs j)| * ‖G j‖
        + 4 * cs j * ‖G j‖ * ‖V.val - 1‖ ≤ towerLam Q k := by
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
  have hnear : ∀ i, |(scaledTrainF_periodic (cs i)).lift (θ i).2| ≤ gm * ρ'
      ∧ |(scaledTrainF_periodic (cs i)).deriv_periodic.lift (θ i).2| ≤ gm
      ∧ |(scaledTrainF_periodic (cs i)).deriv_periodic.lift (θ i).2
          - -(cs i)| ≤ gm * (7 * ρ') := fun i => by
    obtain ⟨η, x, hη, hx, h1, h2⟩ := hθ i
    exact scaledTrainF_near (g := cs i) h2
      (by rw [abs_of_nonneg (hcs0 i), hgm]; exact hcsle i) hx.le
  have hE : ‖towerFibreH H G cs np θ - H‖ ≤ 50 * (gm * ρ') := by
    refine (norm_fibreHn_sub_le _ _ _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => gm * ρ') fun i _ => ?_).trans ?_
    · have := mul_le_mul (hnear i).1 (hGn i)
        (norm_nonneg (G i)) (by positivity)
      linarith
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h50 : ((np + 1 : ℕ) : ℝ) ≤ 50 := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_right h50 (by positivity)
  have hG0 := norm_nonneg (G j)
  have hE0 := norm_nonneg (towerFibreH H G cs np θ - H)
  have s1 : |(scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2|
      * ‖G j‖ ≤ gm * 1 :=
    mul_le_mul (hnear j).2.1 (hGn j) hG0 hgm0
  have s2 := mul_le_mul s1 h1 h0 (by positivity : (0 : ℝ) ≤ gm * 1)
  have s3 := mul_le_mul s2 hE hE0 (by positivity : (0 : ℝ) ≤ gm * 1 * T)
  have s4 : |(scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2
      - -(cs j)| * ‖G j‖ ≤ gm * (7 * ρ') * 1 :=
    mul_le_mul (hnear j).2.2 (hGn j) hG0 (by positivity)
  have s5 : ‖G j‖ * ‖V.val - 1‖ ≤ 1 * vb :=
    mul_le_mul (hGn j) hV (norm_nonneg _) zero_le_one
  have s6 : cs j * (‖G j‖ * ‖V.val - 1‖) ≤ gm * (1 * vb) :=
    mul_le_mul (by rw [hgm]; exact hcsle j) s5
      (mul_nonneg hG0 (norm_nonneg _)) hgm0
  have e : 4 * (gm * 1 * T * (50 * (gm * ρ'))) + 2 * (gm * (7 * ρ') * 1) + 4 * (gm * (1 * vb))
      = towerLam Q k := by
    rw [towerLam, hgm, hρ', hvb, hT]
    ring
  linarith only [s3, s4, s6, e]

variable (hH : H.IsHermitian) (hG : ∀ j, (G j).IsHermitian)

include hH hG

/-- **The displacement of every pointer off the fibre, against the one on the fibre.** Up to
`6200 Q k` they differ by at most `towerLam Q k` times the flow time. -/
theorem abs_tower_shift_sub_le (V : Matrix.unitaryGroup ν ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i)) (j : ℕ)
    (P : GenArena ν) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 6200 * (Q : ℝ) * k) :
    |freeShift (towerFibreH_isHermitian hH hG cs np θ) (G j)
          ((scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2)
          (arenaKick V P) t
        - freeShift hH (G j) (-(cs j)) P t|
      ≤ towerLam Q k * t := by
  have d1 := freeShift_drift (hH) (towerFibreH_isHermitian hH hG cs np θ)
    (G j) (-(cs j))
    ((scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2) (arenaKick V P)
    (T := t) le_rfl h0 le_rfl
  have d2 := freeShift_ray_drift (hH) (G j)
    (-(cs j)) V P h0
  simp only [freeShift_zero, sub_zero] at d1 d2
  rw [abs_neg, abs_of_nonneg (hcs0 j)] at d2
  have hl := mul_le_mul_of_nonneg_right
    (tower_drift (H := H) hGn hcs0 hcsle hn V hV θ hθ j h0 h1) h0
  have a1 := abs_le.1 d1
  have a2 := abs_le.1 d2
  rw [abs_le]
  constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]

variable (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) {N : ℕ} (e : ν ≃ Fin (N + 1))

include hk hQ

set_option maxHeartbeats 1600000 in
/-- ★★ **A pointer on an observable with expectations `≥ 0`, from a start off the fibre.** For
`T ≤ 6200 Q k`: if the displacement on the fibre is at most `1/100` at `T` the pointer has
counted `0` at `T`, and if it is between `13/50` and `9/10` it has counted `1`. -/
theorem tower_det_count_open (j : Fin (np + 1))
    (hpos : ∀ x : GenArena ν, 0 ≤ arenaObs (G j) x) (P : GenArena ν)
    (V : Matrix.unitaryGroup ν ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i)) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : T ≤ 6200 * (Q : ℝ) * k) :
    (freeShift hH (G j) (-(cs j)) P T ≤ 1 / 100 →
      IsTowerCount (towerRunC H G cs e np (arenaKick V P) θ) j T 0)
    ∧ (13 / 50 ≤ freeShift hH (G j) (-(cs j)) P T →
        freeShift hH (G j) (-(cs j)) P T ≤ 9 / 10 →
      IsTowerCount (towerRunC H G cs e np (arenaKick V P) θ) j T 1) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ0 := one_Q_pos hk hQ
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  have hρs : 1 / (10 ^ 15 * (k : ℝ) ^ 2) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨η, x, hη, hx, hθ1, hθ2⟩ := hθ j
  have hη' : |η| ≤ 1 / 1000 := hη.le.trans hρs
  have hg0 : (0 : ℝ) ≤ cs j := hcs0 j
  have hzn := (scaledTrainF_near (g := cs j) hθ2
    (abs_of_nonneg hg0).le (hx.le.trans hρs)).2.2
  have hz : (scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2
      ≤ 0 := by
    have a := abs_le.1 hzn
    nlinarith [a.2]
  have hd := abs_le.1 (abs_tower_shift_sub_le hGn hcs0 hcsle hn hH hG V hV θ (fun i => hθ i) j
    P hT0 hT)
  have hlT : towerLam Q k * T ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_left hT (towerLam_nonneg Q k)).trans (towerLam_mul_le hk hQ0)
  have hDc : Continuous fun u : ℝ => freeShift (towerFibreH_isHermitian hH hG cs np θ) (G j)
      ((scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2)
      (arenaKick V P) u := continuous_freeShift _ _ _ _
  have hDm : Monotone fun u : ℝ => freeShift (towerFibreH_isHermitian hH hG cs np θ) (G j)
      ((scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2)
      (arenaKick V P) u := fun a b hab =>
    freeShift_mono_of_nonneg _ _ hpos hz _ hab
  have hγ : ∀ u, towerPointers N np
        (towerRunC H G cs e np (arenaKick V P) θ u) j
      = pshift (freeShift (towerFibreH_isHermitian hH hG cs np θ) (G j)
          ((scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2)
          (arenaKick V P) u)
        ((((1 / 12 + η : ℝ) : AddCircle (1 : ℝ))), (θ j).2) := fun u => by
    rw [towerGatedRun_pointer e hH hG _ _ np (arenaKick V P) θ
      (towerFibreH_isHermitian hH hG cs np θ) u j]
    exact congrArg (pshift _) (Prod.ext hθ1 rfl)
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
  · exact pointer_count_zero_near
      (π := fun z : Tower N np => towerPointers N np z j) hT0 hDc hDm
      (freeShift_zero _ _ _ _) hγ hη' (by
        have a := abs_le.1 hη'
        linarith [hd.2])
  · exact pointer_count_one_near
      (π := fun z : Tower N np => towerPointers N np z j) hT0 hDc hDm
      (freeShift_zero _ _ _ _) hγ hη' (by
        have a := abs_le.1 hη'
        linarith [hd.1]) (by
        have a := abs_le.1 hη'
        linarith [hd.2])

variable {L : ℕ} [NeZero L] (hL : L = 65536 * Q * k)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★ **A resting clock's pointer from a start off the fibre.** If on the fibre pointer `j`
is displaced as the gate of the resting clock at `Q k · sv`, `3 sv = 4 τ n̂_{j'}`, for the
family's messenger `j'` and that clock alone: at every reading time within `T/(46000 k)` of
`T = τ Q k` the pointer has a count, and its reading is within `24 Q` of `4 T`. -/
theorem tower_rest_reading_open (j : Fin (np + 1)) (sv : Fin 3 → ℕ) (j' : Fin 4)
    (P : GenArena ν)
    (hsh : ∀ z t : ℝ, freeShift hH (G j) z P t
        = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (tickClockH_isHermitian (50 / (Q : ℝ))))
          (famRestGate L Q k sv) z
          (prodRay (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j'))
            tickRay) t)
    (hc : cs j = 50 / (8 * (Q : ℝ))) {τ : ℕ}
    (hsv : ∀ l, 3 * sv l = 4 * τ * isoDir j' l) (hτ : τ ≤ 6144) (i₀ : Fin 3)
    (hi₀ : 12288 ≤ τ * isoDir j' i₀) (V : Matrix.unitaryGroup ν ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (46000 * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (46000 * k)) :
    ∃ n : ℕ, IsTowerCount (towerRunC H G cs e np (arenaKick V P) θ) j t n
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
  have hDsp : ∀ s, freeShift (hH) (G j) (-(50 / (8 * (Q : ℝ))))
        P s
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
  have hrate := tower_drift (H := H) hGn hcs0 hcsle hn V hV θ hθ j htc0 htc
  obtain ⟨z', hz'⟩ : ∃ z' : ℝ,
      z' = (scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2 := ⟨_, rfl⟩
  rw [← hz', hc] at hrate
  have hrun : ∀ u, towerPointers N np (towerRunC H G cs e np (arenaKick V P) θ u) j
      = pshift (freeShift (towerFibreH_isHermitian hH hG cs np θ) (G j) z'
          (arenaKick V P) u)
        (θ j) := fun u => by
    rw [hz']
    exact towerGatedRun_pointer e hH hG _ _ np (arenaKick V P) θ
      (towerFibreH_isHermitian hH hG cs np θ) u j
  obtain ⟨n, hn, rd⟩ := rest_pointer_robust_reading (hH)
    (towerFibreH_isHermitian hH hG cs np θ) (G j)
    P V
    (π := fun z : Tower N np => towerPointers N np z j)
    (γ := fun u => towerRunC H G cs e np (arenaKick V P) θ u)
    (θ := θ j) (Q := Q) (k := k) (τ := τ) (z' := z') (lam := towerLam Q k) hQ0 hk1 hτ0 hτr hrun hθ1
    (hGn j)
    (fun u h0 h1 => by rw [hDsp]; exact hS u h0 h1)
    (fun s u h0 h1 h2 => by rw [hDsp, hDsp]; exact hC s u h0 h1 h2)
    hrate (hη.le.trans hρs)
    ((mul_le_mul_of_nonneg_left htc (towerLam_nonneg Q k)).trans (towerLam_mul_le hk hQ0))
    (t := t) (by rw [abs_le]; constructor <;> linarith)
  exact ⟨n, hn, rd⟩

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★ **A moving clock's pointer from a start off the fibre.** If on the fibre pointer `j` is
displaced as the gate of the moving clock started at `Q k · cv`, for the family's messenger
`j'` and that clock alone, under the hypotheses of `torus_family_moving_count` with
`famMovB τ D W ≤ 12`: at every reading time within `T/(W k)` of `T = τ Q k` the pointer has a
count, and the count times the rest tick is within `13 Q` of `(4/5) T`. -/
theorem tower_mov_reading_open (j : Fin (np + 1)) (cv : Fin 3 → ℤ) (j' : Fin 4)
    (P : GenArena ν)
    (hsh : ∀ z t : ℝ, freeShift hH (G j) z P t
        = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (famClockH_isHermitian L Q k))
          (famMovGate L Q k cv) z
          (prodRay (Projectivization.mk ℂ (famVec L Q k j') (famVec_ne_zero hk hQ hL j'))
            (famDevRay hk hQ hL)) t)
    (hc : cs j = 16 / (10 * (Q : ℝ))) {τ D W : ℕ}
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, famRelV j' l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7))
    (hB : famMovB τ D W ≤ 12) (V : Matrix.unitaryGroup ν ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k)) :
    ∃ n : ℕ, IsTowerCount (towerRunC H G cs e np (arenaKick V P) θ) j t n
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
  have hDsp : ∀ s, freeShift (hH) (G j)
        (-(16 / (10 * (Q : ℝ))))
        P s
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
  have hrate := tower_drift (H := H) hGn hcs0 hcsle hn V hV θ hθ j htc0 htc
  obtain ⟨z', hz'⟩ : ∃ z' : ℝ,
      z' = (scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2 := ⟨_, rfl⟩
  rw [← hz', hc] at hrate
  have hrun : ∀ u, towerPointers N np (towerRunC H G cs e np (arenaKick V P) θ u) j
      = pshift (freeShift (towerFibreH_isHermitian hH hG cs np θ) (G j) z'
          (arenaKick V P) u)
        (θ j) := fun u => by
    rw [hz']
    exact towerGatedRun_pointer e hH hG _ _ np (arenaKick V P) θ
      (towerFibreH_isHermitian hH hG cs np θ) u j
  obtain ⟨n, hn, rd⟩ := family_pointer_robust_reading (hH)
    (towerFibreH_isHermitian hH hG cs np θ) (G j)
    P V
    (π := fun z : Tower N np => towerPointers N np z j)
    (γ := fun u => towerRunC H G cs e np (arenaKick V P) θ u)
    (θ := θ j) (Q := Q) (k := k) (τ := τ) (D := D) (W := W) (z' := z') (ρ := 4 / 5) (R := R)
    (A := A)
    (lam := towerLam Q k) (cB := 12) hQ0 hk1 hτ0r hD1r hDWr hrun hθ1
    (hGn j) hR hRlo hRhi le_rfl hAl hAu
    (fun u h0 h1 => by rw [hDsp]; exact hS u h0 h1)
    (fun s u h0 h1 h2 => by rw [hDsp, hDsp]; exact hC s u h0 h1 h2)
    hrate (hη.le.trans hρs)
    (((mul_le_mul_of_nonneg_left htc (towerLam_nonneg Q k)).trans
      (towerLam_mul_le hk hQ0)).trans (by norm_num))
    (by rw [sub_self, zero_mul, add_zero]; exact hB)
    (t := t) (by rw [abs_le]; constructor <;> linarith)
  exact ⟨n, hn, rd⟩

omit hL in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★ **A pointer on a meeting of two of the family's clocks, from a start off the fibre.**
If on the fibre pointer `j`, of strength `16/(10 Q)`, is displaced as the pointer of the gate
with the offset `cv` for two clocks `p₁`, `p₂` alone, and that displacement has the history of
a meeting at `T = τ Q k` (rate `R`, amplitude `A`): at every reading time within `T/(W k)` of
`T` the pointer has a count whose product with the rest tick is within `(c_B + 1) Q` of
`ρ T`. -/
theorem tower_pair_reading_open (j : Fin (np + 1)) (P : GenArena ν)
    (hc : cs j = 16 / (10 * (Q : ℝ))) (cv : Fin 3 → ℤ) (p₁ p₂ : GenArena (ChartIdx L))
    (hsh : ∀ s : ℝ, coincShift (famClockH_isHermitian L Q k) (famClockH_isHermitian L Q k)
          (clocksGate L Q k cv) (-(16 / (10 * (Q : ℝ)))) p₁ p₂ s
        = freeShift hH (G j) (-(16 / (10 * (Q : ℝ)))) P s)
    (V : Matrix.unitaryGroup ν ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i))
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
    ∃ n : ℕ, IsTowerCount (towerRunC H G cs e np (arenaKick V P) θ) j t n
      ∧ |(n : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - ρ * (τ * Q * k)| ≤ (cB + 1) * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQ0 := one_Q_pos hk hQ
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  have hρs : 1 / (10 ^ 15 * (k : ℝ) ^ 2) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨η, x, hη, hx, hθ1, hθ2⟩ := hθ j
  have htc0 : (0 : ℝ) ≤ τ * Q * k + τ * Q * k / (W * k) := by positivity
  have htc : τ * Q * k + τ * Q * k / (W * k) ≤ 6200 * (Q : ℝ) * k := by
    have hQk : 0 < (Q : ℝ) * k := by positivity
    have h1 : τ * Q * k / (W * k) ≤ τ * Q * k / 1000 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    have h2 : τ * Q * k = τ * (Q * k) := by ring
    nlinarith
  have hrate := tower_drift (H := H) hGn hcs0 hcsle hn V hV θ hθ j htc0 htc
  obtain ⟨z', hz'⟩ : ∃ z' : ℝ,
      z' = (scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2 := ⟨_, rfl⟩
  rw [← hz', hc] at hrate
  have hrun : ∀ u, towerPointers N np (towerRunC H G cs e np (arenaKick V P) θ u) j
      = pshift (freeShift (towerFibreH_isHermitian hH hG cs np θ) (G j) z'
          (arenaKick V P) u) (θ j) := fun u => by
    rw [hz']
    exact towerGatedRun_pointer e hH hG _ _ np (arenaKick V P) θ
      (towerFibreH_isHermitian hH hG cs np θ) u j
  obtain ⟨n, hn', rd⟩ := family_pointer_robust_reading hH
    (towerFibreH_isHermitian hH hG cs np θ) (G j) P V
    (π := fun z : Tower N np => towerPointers N np z j)
    (γ := towerRunC H G cs e np (arenaKick V P) θ)
    (θ := θ j) (Q := Q) (k := k) (τ := τ) (D := D) (W := W) (z' := z') (ρ := ρ) (R := R)
    (A := A) (lam := towerLam Q k) (cB := cB) hQ0 hk1 hτ0 hD hDW hrun hθ1
    (hGn j) hR hr1 hr2 hρ hAl hAu
    (fun u h0 h1 => by rw [← hsh]; exact hS u h0 h1)
    (fun s u h0 h1 h2 => by rw [← hsh, ← hsh]; exact hC s u h0 h1 h2)
    hrate (hη.le.trans hρs)
    (((mul_le_mul_of_nonneg_left htc (towerLam_nonneg Q k)).trans
      (towerLam_mul_le hk hQ0)).trans (by norm_num))
    hB ht
  exact ⟨n, hn', rd⟩

end Gen

end CSD.RecordLayer

end
