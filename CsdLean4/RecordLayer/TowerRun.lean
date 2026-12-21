/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF4.TowerAllCoupled
public import CsdLean4.RecordLayer.UnifiedFibreRun

/-!
# The run of a carrier with any number of gated pointers

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (work package 2: many pointers in one flow), towards #298 and #446. No new
assumption.

`hexaRun_fibre` (`RecordLayer/TriangleFibreDrift.lean`) solves the run of a carrier with six
pointers, on an arena written out for six. This module does the same for `n + 1` pointers on
the tower arena, from `LF4/TowerAllCoupled.lean`: a carrier with any index type, a sequence of
Hermitian observables `G_j` and of profiles `f_j`.

* `gatedStart`, `towerCarrier_gatedStart`, `towerPointers_gatedStart` — the start with a given
  ray and given pointer angles;
* `fibreHn`, `fibreHn_isHermitian`, ★★ `norm_fibreHn_sub_le` — **the carrier's constant matrix
  `H + Σ_j c_j G_j` is within `Σ_j |c_j| ‖G_j‖` of the uncoupled one**;
* `towerGatedRun` — the flow from that start;
* ★★★ `towerGatedRun_carrier`, `towerGatedRun_pointer` — **the carrier moves by the free propagator of
  `fibreHn`, and pointer `j` is at `pshift (freeShift G_j z_j p t)` of its start along that
  orbit**, for every `n`, every ray and all pointer angles.

## Exact scope

* **Any fibre, not only the one where the profiles vanish**: the conserved profile values enter
  through `fibreHn`.
* **The coupling's form is assumed**, as in #368 and `LF4/TowerAllCoupled.lean`.
* **No carrier, gate or clock is chosen here.**

References: `LF4/TowerAllCoupled.lean` (`hamiltonianFlow_allCoupled_carrier`,
`hamiltonianFlow_allCoupled_pointers`); `LF4/PointerTower.lean` (`Tower`);
`RecordLayer/TriangleFibreDrift.lean` (`hexaRun_fibre`, `norm_fibreH6_sub_le`);
`RecordLayer/UnifiedPentaRun.lean` (`freeShift`, `freeTurn_reindex`,
`idxArenaEquiv_kick_free`); `specs/BACKLOG.md` #447; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology

namespace CSD.RecordLayer

/-! ### The start -/

/-- **The point of the tower with a given ray and given pointer angles.** -/
def gatedStart (N : ℕ) : ∀ n, CPN (N + 1) → (ℕ → KTorus) → Tower N n
  | 0 => fun x θ => ((x, θ 0) : KSigma (N + 1))
  | n + 1 => fun x θ => ((gatedStart N n x θ, θ (n + 1)) : Tower N n × KTorus)

theorem towerCarrier_gatedStart (N : ℕ) : ∀ (n : ℕ) (x : CPN (N + 1)) (θ : ℕ → KTorus),
    towerCarrier N n (gatedStart N n x θ) = x
  | 0, _, _ => rfl
  | n + 1, x, θ => towerCarrier_gatedStart N n x θ

theorem towerPointers_gatedStart (N : ℕ) : ∀ (n : ℕ) (x : CPN (N + 1)) (θ : ℕ → KTorus)
    (j : Fin (n + 1)), towerPointers N n (gatedStart N n x θ) j = θ j
  | 0, x, θ, j => by
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    rfl
  | n + 1, x, θ, j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [towerPointers_last]
      rfl
    · rw [towerPointers_castSucc]
      exact towerPointers_gatedStart N n x θ i

/-! ### The carrier's matrix on a fibre -/

section Fibre

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- **The carrier's matrix on a fibre of the arena with `n + 1` pointers**: the uncoupled matrix
plus the observables with the conserved profile values. -/
def fibreHn (H : Matrix ν ν ℂ) (G : ℕ → Matrix ν ν ℂ) (c : ℕ → ℝ) (n : ℕ) : Matrix ν ν ℂ :=
  H + ∑ j ∈ Finset.range (n + 1), ((c j : ℝ) : ℂ) • G j

omit [Fintype ν] [DecidableEq ν] in
theorem fibreHn_isHermitian {H : Matrix ν ν ℂ} {G : ℕ → Matrix ν ν ℂ} (hH : H.IsHermitian)
    (hG : ∀ j, (G j).IsHermitian) (c : ℕ → ℝ) (n : ℕ) : (fibreHn H G c n).IsHermitian := by
  unfold fibreHn
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    exact hH.add ((hG 0).smul
      (isSelfAdjoint_iff.2 (by rw [Complex.star_def, Complex.conj_ofReal])))
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    exact ih.add ((hG (n + 1)).smul
      (isSelfAdjoint_iff.2 (by rw [Complex.star_def, Complex.conj_ofReal])))

/-- ★★ **The back-reaction in the operator norm.** On a fibre the carrier's matrix is within
`Σ_j |c_j| ‖G_j‖` of the uncoupled one. -/
theorem norm_fibreHn_sub_le (H : Matrix ν ν ℂ) (G : ℕ → Matrix ν ν ℂ) (c : ℕ → ℝ) (n : ℕ) :
    ‖fibreHn H G c n - H‖ ≤ ∑ j ∈ Finset.range (n + 1), |c j| * ‖G j‖ := by
  rw [fibreHn, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

end Fibre

/-! ### The run -/

section Run

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {N : ℕ} (e : ν ≃ Fin (N + 1))
  {H : Matrix ν ν ℂ} {G : ℕ → Matrix ν ν ℂ} {f : ℕ → ℝ → ℝ}

omit [DecidableEq ν] in
/-- The tower's matrix at the start is the reindexed matrix of the fibre. -/
theorem allCoupledMatrix_gatedStart (hf : ∀ j, Function.Periodic (f j) 1) (p : GenArena ν)
    (θ : ℕ → KTorus) : ∀ n,
    allCoupledMatrix (Matrix.reindex e e H) (fun j => Matrix.reindex e e (G j)) hf n
        (gatedStart N n (idxArenaEquiv e p) θ)
      = Matrix.reindex e e (fibreHn H G (fun j => (hf j).lift (θ j).2) n)
  | 0 => by
    show Matrix.reindex e e H + _ = _
    simp [fibreHn, Matrix.submatrix_add, Matrix.submatrix_smul]
    rfl
  | n + 1 => by
    show allCoupledMatrix (Matrix.reindex e e H) (fun j => Matrix.reindex e e (G j)) hf n
        (gatedStart N n (idxArenaEquiv e p) θ)
        + (((hf (n + 1)).lift (θ (n + 1)).2 : ℝ) : ℂ) • Matrix.reindex e e (G (n + 1)) = _
    rw [allCoupledMatrix_gatedStart hf p θ n, fibreHn, fibreHn,
      Finset.sum_range_succ _ (n + 1)]
    simp [Matrix.submatrix_add, Matrix.submatrix_smul, add_assoc]

/-- **The run of a carrier with `n + 1` gated pointers**: the flow of the all-coupled energy of
the tower, from the carrier's ray `p` and the pointer angles `θ`. -/
def towerGatedRun (H : Matrix ν ν ℂ) (G : ℕ → Matrix ν ν ℂ) (hf : ∀ j, Function.Periodic (f j) 1)
    (hc : ∀ j, ContDiff ℝ ∞ (f j)) (n : ℕ) (p : GenArena ν) (θ : ℕ → KTorus) (t : ℝ) :
    Tower N n :=
  (towerForm_isSymplectic N n).hamiltonianFlow
    (contMDiff_allCoupledEnergy (Matrix.reindex e e H) (fun j => Matrix.reindex e e (G j)) hf hc
      n) t (gatedStart N n (idxArenaEquiv e p) θ)

variable (hH : H.IsHermitian) (hG : ∀ j, (G j).IsHermitian)
  (hf : ∀ j, Function.Periodic (f j) 1) (hc : ∀ j, ContDiff ℝ ∞ (f j))
include hH hG

/-- ★★★ **The carrier of the run.** It moves by the free propagator of the constant matrix
`fibreHn` of the conserved profile values. -/
theorem towerGatedRun_carrier (n : ℕ) (p : GenArena ν) (θ : ℕ → KTorus)
    (hF : (fibreHn H G (fun j => (hf j).lift (θ j).2) n).IsHermitian) (t : ℝ) :
    towerCarrier N n (towerGatedRun e H G hf hc n p θ t)
      = idxArenaEquiv e (arenaKick (idxFreeU hF t) p) := by
  rw [towerGatedRun, hamiltonianFlow_allCoupled_carrier hf (fun j => (hG j).reindex e) hc t n _
    (hH.reindex e), towerCarrier_gatedStart,
    LF4.schrodingerUnitary_congr (allCoupledMatrix_gatedStart e hf p θ n) _ (hF.reindex e),
    idxArenaEquiv_kick_free e hF]

/-- ★★★ **The pointers of the run.** Pointer `j` is at `pshift (freeShift G_j z_j p t)` of its
start along the carrier's orbit, `z_j` its profile's derivative at its conserved angle. -/
theorem towerGatedRun_pointer (n : ℕ) (p : GenArena ν) (θ : ℕ → KTorus)
    (hF : (fibreHn H G (fun j => (hf j).lift (θ j).2) n).IsHermitian) (t : ℝ)
    (j : Fin (n + 1)) :
    towerPointers N n (towerGatedRun e H G hf hc n p θ t) j
      = pshift (freeShift hF (G j) ((hf j).deriv_periodic.lift (θ j).2) p t) (θ j) := by
  rw [towerGatedRun, hamiltonianFlow_allCoupled_pointers hf (fun j => (hG j).reindex e) hc t n _
    (hH.reindex e), towerCarrier_gatedStart, towerPointers_gatedStart,
    LF4.schrodingerUnitary_congr (allCoupledMatrix_gatedStart e hf p θ n) _ (hF.reindex e),
    ← freeTurn_reindex e hF (G j)]
  rfl

end Run

end CSD.RecordLayer
