/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ConeRunObs

/-!
# A clock on the disclinated lattice, stopped by the record of a messenger's arrival

**Category:** 7-SigmaLayer (the record layer). BACKLOG #448 (SP1, task 5: actual clock
readings in overlapping charts), #447. Assumptions UA-18 (c′), UA-20, UA-22 (d), UA-25; no
new assumption.

A resting two-level clock on the disclinated lattice, in the chart `i`, and the family's
messenger started `8192 Q k` sites from it along an axis of the chart. A detector pointer on
"the messenger is at the clock's sites" and a reading pointer on the clock's quadrature
through a window of the detector pointer's angle; one energy, the carrier's matrix being the
disclinated lattice's.

* `ConeMsgIdx`, `coneMsgH`, `ConeStopFacts`;
* ★★★ `cone_stopped_reading` — **with `T = 2048 Q k`: there is an open set of starts around
  the prepared one from each of which, at every `t` in
  `[T + T/(15100 k), T + (11/10) T/(15100 k)]`, "the detector pointer counted `0` at
  `T − T/(2900 k)`", "it counted `1` at `T + (11/10) T/(15100 k)`" and "the reading pointer
  counted `m` at `t`" are recorded facts of the one run on the disclinated lattice, and the
  reading `4 m · 2π/(50/Q)` is within `22 Q` of `8192 Q k`.**

## Exact scope

* **The preparation is the family's packet cut to the box and placed through the chart**,
  the spinor turned on the chart's second quadrant (`conePrep`, `movedVec`). It is supplied,
  as the family's packet is on the torus.
* **The clock rests and has no place of its own on the lattice**; its place is where the
  detector's sites are. A moving clock is a second carrier and is not treated.
* **The reading is derived on the disclinated lattice from the torus's estimate**, through
  the transfer of UD-519: the run stays inside a box of one chart, where the two lattices
  agree; the difference is the cut's loss and `transferErr`.
* The frozen count is stated on a stretch of length `T/(151000 k)`; open set with no radius;
  at most four quadrants of side `L`; lattice sizes, strengths and the box supplied.

References: `specs/BACKLOG.md` #448, #447; `specs/operational-spacetime-architecture.md`
(§8.11); `specs/unified-record-spacetime-plan.md` (UA-18, UA-20, UA-22, UA-25, UD-519,
UD-520, UD-526, UD-527); `RecordLayer/ConeRunObs.lean` (`cone_run_obs`);
`RecordLayer/RecordStoppedReading.lean` (`record_stops_reading`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-- The index of the messenger on the disclinated lattice of side `L` times a ring of
length `L`. -/
abbrev ConeMsgIdx (n L : ℕ) : Type := (ConeSite n L × ZMod L) × (Fin 2 × Fin 2)

/-- The family's carrier on the disclinated lattice. -/
abbrev coneMsgH (n L k : ℕ) : Matrix (ConeMsgIdx n L) (ConeMsgIdx n L) ℂ :=
  coneDiracMat n L famα famβ 2 (famMu k) L

section Run

variable {L : ℕ} [NeZero L] {n : ℕ} [NeZero n] [Fact (2 < n)]

set_option synthInstance.maxSize 4096 in
/-- **The three recorded facts of a stopped clock on the disclinated lattice**, the clock at
the box site `bc` of the chart `i`: "the detector pointer counted `0` at `T − T/(2900 k)`",
"it counted `1` at `T + (11/10) T/(15100 k)`", "the reading pointer counted `m` at `t`";
`T = 2048 Q k`. -/
def ConeStopFacts (n L Q k : ℕ) [NeZero L] (i : ZMod n)
    (bc : BoxSite L L (famRho Q k) (famRho Q k + 1)) {N : ℕ}
    (e : ConeMsgIdx n L × Fin 2 ≃ Fin (N + 1)) (z : TriSigma N) (t : ℝ) (m : ℕ) : Prop :=
  StopFacts e (compositeH (coneMsgH n L k) (tickClockH (50 / (Q : ℝ))))
    (coneDet famα i L L (famRho Q k) (famRho Q k + 1) (coneNear Q k bc)
      ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    ((1 : Matrix (ConeMsgIdx n L) (ConeMsgIdx n L) ℂ) ⊗ₖ tickClockY)
    (695 / (2048 * (Q : ℝ))) (50 / (8 * (Q : ℝ))) z
    (2048 * (Q : ℝ) * k - 2048 * (Q : ℝ) * k / (2900 * k))
    (2048 * (Q : ℝ) * k + 11 / 10 * (2048 * (Q : ℝ) * k / (15100 * k))) t m

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **A clock on the disclinated lattice, stopped by the record of the arrival.** A
lattice of at most four quadrants of side `L = 65536 Q k`, `k ≥ 2`; the chart `i`; the clock
at the box site `bc`, the family's messenger `j` started at the box site `be`, with the clock
the family's `sv Q k` beyond it (`3 sv = 4 · 2048 · n̂_j`). With `T = 2048 Q k` there is an open
set of starts around the prepared one from each of which, at every `t` in
`[T + T/(15100 k), T + (11/10) T/(15100 k)]`, the three facts of `ConeStopFacts` are recorded
in the one run for some `m`, and the reading `4 m · 2π/(50/Q)` is within `22 Q` of
`8192 Q k`. -/
theorem cone_stopped_reading (hn : n ≤ 4) {Q k : ℕ} (hk : 2 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (i : ZMod n) (j : Fin 4) (sv : Fin 3 → ℕ)
    (hsv : ∀ l, 3 * sv l = 4 * 2048 * isoDir j l) (i₀ : Fin 3)
    (hi₀ : 6144 ≤ 2048 * isoDir j i₀) (bc be : BoxSite L L (famRho Q k) (famRho Q k + 1))
    (hsite : boxTorusSite bc = famSite L Q k sv + boxTorusSite be)
    (hcx : |(flatCoord bc.1.1).1| ≤ ((21000 * Q * k : ℕ) : ℤ))
    (hcy : |(flatCoord bc.1.1).2 - (famRho Q k + 1)| ≤ ((21000 * Q * k : ℕ) : ℤ))
    (hex : |(flatCoord be.1.1).1| + ((4 * Q : ℕ) : ℤ) ≤ famRho Q k)
    (hey : |(flatCoord be.1.1).2 - (famRho Q k + 1)| + ((4 * Q : ℕ) : ℤ) ≤ famRho Q k)
    {N : ℕ} (e : ConeMsgIdx n L × Fin 2 ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ stopStart e (prodRay (rayOf (conePrep famα i L L (famRho Q k) (famRho Q k + 1)
          (movedVec Q k j be))) tickRay) ∈ U
      ∧ ∀ z ∈ U, ∀ t, 2048 * (Q : ℝ) * k + 2048 * (Q : ℝ) * k / (15100 * k) ≤ t →
          t ≤ 2048 * (Q : ℝ) * k + 11 / 10 * (2048 * (Q : ℝ) * k / (15100 * k)) → ∃ m : ℕ,
          ConeStopFacts n L Q k i bc e z t m
            ∧ |restReading Q m - 8192 * (Q : ℝ) * k| ≤ 22 * Q := by
  have hk1 : 1 ≤ k := by omega
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk0 : (0 : ℝ) < k := by linarith
  have hQ0 : (0 : ℝ) < Q := one_Q_pos hk1 hQ
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have hu0 : (0 : ℝ) < 2048 * Q := by positivity
  have huk : 2048 * (Q : ℝ) ≤ 2048 * Q * k := le_mul_of_one_le_right hu0.le hkr
  have e29 : 2048 * (Q : ℝ) * k / (2900 * k) = 2048 * Q / 2900 := by field_simp
  have e15 : 2048 * (Q : ℝ) * k / (15100 * k) = 2048 * Q / 15100 := by field_simp
  obtain ⟨-, hc2, -, -, -, -⟩ := famBox_conds hk1 hQ hL
  have hcone := coneDiracMat_isHermitian (n := n) (R := L) cliffordThree 2 (famMu k) L
  have hTc := tickClockH_isHermitian (50 / (Q : ℝ))
  have hHc := compositeH_isHermitian hcone hTc
  obtain ⟨hlo, hhi⟩ := cone_run_obs (n := n) hn hk hQ hL i j sv hsv i₀ hi₀ bc be hsite hcx hcy
    hex hey
  have hGh := kronecker_isHermitian
    (coneDet_isHermitian (n := n) (R := L) (α := famα) (c := famRho Q k + 1) hc2 i
      (coneNear Q k bc))
    (Matrix.isHermitian_one : (1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian)
  have hGG : (coneDet famα i L L (famRho Q k) (famRho Q k + 1) (coneNear Q k bc)
        ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      * (coneDet famα i L L (famRho Q k) (famRho Q k + 1) (coneNear Q k bc)
        ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      = coneDet famα i L L (famRho Q k) (famRho Q k + 1) (coneNear Q k bc)
        ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, coneDet_mul_self cliffordThree hc2 i, Matrix.one_mul]
  have hY1 : ∀ p : GenArena (ConeMsgIdx n L × Fin 2),
      |arenaObs ((1 : Matrix (ConeMsgIdx n L) (ConeMsgIdx n L) ℂ) ⊗ₖ tickClockY) p| ≤ 1 :=
    fun p => (abs_arenaObs_le_norm _ p).trans (norm_le_one_of_isHermitian_invol
      (kronecker_isHermitian Matrix.isHermitian_one tickClockY_isHermitian)
      (by rw [← Matrix.mul_kronecker_mul, one_mul, tickClockY_mul_self',
        Matrix.one_kronecker_one]))
  have hv : 2 * (50 / (8 * (Q : ℝ))) < 13 / (Q : ℝ) := by
    have e1 : 2 * (50 / (8 * (Q : ℝ))) = 25 / 2 / Q := by
      field_simp
      ring
    rw [e1]
    exact div_lt_div_of_pos_right (by norm_num) hQ0
  have hX1 : 6 / (10 ^ 6 * (k : ℝ)) ≤ 6 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have h2g : (0 : ℝ) ≤ 2 * (695 / (2048 * (Q : ℝ))) := by positivity
  have hε0 : (0 : ℝ) ≤ 6 / (10 ^ 6 * (k : ℝ)) := by positivity
  have b0 : 6 / (10 ^ 6 * (k : ℝ)) * (2048 * (Q : ℝ) * k) = 2048 * Q * (6 / 10 ^ 6) := by
    field_simp
  have a1 : 6 / (10 ^ 6 * (k : ℝ)) * (2048 * (Q : ℝ) * k - 2048 * Q / 2900)
      ≤ 2048 * Q * (6 / 10 ^ 6) := by
    rw [← b0]
    exact mul_le_mul_of_nonneg_left (by linarith) hε0
  have gu : ∀ c : ℝ, 2 * (695 / (2048 * (Q : ℝ))) * (2048 * (Q : ℝ) * c) = 1390 * c :=
    fun c => by
      field_simp
      ring
  obtain ⟨U, hU, hmem, hall⟩ := record_stops_reading e
    (A := compositeH (coneMsgH n L k) (tickClockH (50 / (Q : ℝ))))
    (G := coneDet famα i L L (famRho Q k) (famRho Q k + 1) (coneNear Q k bc)
      ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (M := (1 : Matrix (ConeMsgIdx n L) (ConeMsgIdx n L) ℂ) ⊗ₖ tickClockY) hHc
    (fun x => arenaObs_proj_nonneg hGh hGG x) (fun x => arenaObs_proj_le_one hGh hGG x) hY1
    (prodRay (rayOf (conePrep famα i L L (famRho Q k) (famRho Q k + 1) (movedVec Q k j be)))
      tickRay)
    (g := 695 / (2048 * (Q : ℝ))) (c₃ := 50 / (8 * (Q : ℝ))) (R := 50 / (Q : ℝ)) (Amp := 1 / 4)
    (δ := 0) (ε := 6 / (10 ^ 6 * (k : ℝ))) (m := 99 / 100) (v := 13 / (Q : ℝ))
    (ta := 2048 * (Q : ℝ) * k - 2048 * (Q : ℝ) * k / (2900 * k))
    (tb₀ := 2048 * (Q : ℝ) * k - 2048 * (Q : ℝ) * k / (15100 * k))
    (tb := 2048 * (Q : ℝ) * k + 2048 * (Q : ℝ) * k / (15100 * k))
    (tc := 2048 * (Q : ℝ) * k + 11 / 10 * (2048 * (Q : ℝ) * k / (15100 * k)))
    (by positivity) (by positivity) hv (by positivity) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [e29]; linarith) (by rw [e29, e15]; linarith) (by rw [e15]; linarith)
    (by rw [e15]; linarith)
    (fun s h0 h1 => by
      rw [arenaKick_idxFreeU_composite hcone hTc, arenaObs_kronecker_one]
      exact hlo s h0 h1)
    (fun s h0 h1 => by
      rw [arenaKick_idxFreeU_composite hcone hTc, arenaObs_kronecker_one]
      exact le_trans (by linarith) (hhi s h0 h1))
    (by
      rw [e29]
      have a3 := mul_le_mul_of_nonneg_left a1 h2g
      rw [gu] at a3
      linarith)
    (by
      rw [e15]
      have a4 := gu (99 / 100 * (2 / 15100))
      have a5 : 2048 * (Q : ℝ) * (99 / 100 * (2 / 15100))
          = 99 / 100 * (2048 * (Q : ℝ) * k + 2048 * Q / 15100
            - (2048 * Q * k - 2048 * Q / 15100)) := by ring
      rw [a5] at a4
      rw [a4]
      norm_num)
    (by
      rw [e29, e15]
      have a2 : 6 / (10 ^ 6 * (k : ℝ)) * (2048 * (Q : ℝ) * k - 2048 * Q / 2900)
            + (2048 * (Q : ℝ) * k + 11 / 10 * (2048 * Q / 15100)
              - (2048 * Q * k - 2048 * Q / 2900))
          ≤ 2048 * (Q : ℝ) * (6 / 10 ^ 6 + 11 / 151000 + 1 / 2900) := by linarith
      have a3 := mul_le_mul_of_nonneg_left a2 h2g
      rw [gu] at a3
      refine a3.trans ?_
      norm_num)
    (fun t _ _ => by
      simp only [arenaKick_idxFreeU_composite hcone hTc, arenaObs_one_kronecker]
      rw [tickClock_swing (by positivity : (50 / (Q : ℝ)) ≠ 0)]
      have e1 : -2 * -(50 / (8 * (Q : ℝ))) / (50 / (Q : ℝ)) = 1 / 4 := by
        field_simp
        ring
      rw [e1, sub_self, abs_zero])
  refine ⟨U, hU, hmem, fun z hz t ht1 ht2 => ?_⟩
  obtain ⟨m, hfacts, hb⟩ := hall z hz t ht1 ht2
  refine ⟨m, hfacts, ?_⟩
  rw [e29, e15] at hb
  have c1 : 3 * (13 / (Q : ℝ)) * (2048 * (Q : ℝ) * k + 2048 * Q / 15100
        - (2048 * Q * k - 2048 * Q / 2900))
      = 39 * 2048 * (1 / 15100 + 1 / 2900) := by
    field_simp
    ring
  rw [c1] at hb
  have c2 : 2 * Real.pi * (39 * 2048 * (1 / 15100 + 1 / 2900) + 7 / 2)
      ≤ 2 * 3.15 * (39 * 2048 * (1 / 15100 + 1 / 2900) + 7 / 2) := by
    have h0 : (0 : ℝ) ≤ 39 * 2048 * (1 / 15100 + 1 / 2900) + 7 / 2 := by norm_num
    nlinarith
  obtain ⟨l, r⟩ := abs_le.1 (hb.trans c2)
  have eR : restReading Q m - 8192 * (Q : ℝ) * k
      = 4 * ((Q : ℝ) / 50) * ((m : ℝ) * (2 * Real.pi)
          - 50 / (Q : ℝ) * (2048 * Q * k - 2048 * Q / 2900))
        - 4 * (2048 * Q / 2900) := by
    unfold restReading
    field_simp
    ring
  have hc0 : (0 : ℝ) ≤ 4 * ((Q : ℝ) / 50) := by positivity
  have p1 := mul_le_mul_of_nonneg_left r hc0
  have p2 := mul_le_mul_of_nonneg_left l hc0
  rw [eR, abs_le]
  constructor <;> linarith

end Run

end CSD.RecordLayer

end
