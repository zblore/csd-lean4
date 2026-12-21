/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF4.PointerTower
public import CsdLean4.LF4.EchoVolume

/-!
# A carrier coupled to all of `n + 1` pointer tori

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 3-Local (the Kähler arena). BACKLOG #447 (work package 2: many pointers in one
flow), towards #298 and #446. No new assumption.

`LF4/PointerTower.lean` has the arena with `n + 1` tori and solves the coupling of the carrier
to the newest torus. `LF4/HexaCoupledFlow.lean` couples six tori at once, on an arena written
out for six. This module couples every torus of the tower at once:

  `E_n = −2⟨A⟩ − 2 Σ_{j ≤ n} ⟨B_j⟩ f_j(ψ_j₂)`,

and solves its flow at every level. Each pointer's second angle is conserved, so the carrier
moves by the propagator of one constant matrix, `A + Σ_j f_j(ψ_j₂) B_j`, and pointer `j`'s
first angle advances by `f_j'(ψ_j₂)` times the accumulated `−2⟨B_j⟩` along that orbit.

* `allCoupledEnergy`, `contMDiff_allCoupledEnergy`, `allCoupledEnergy_add_smul`;
* `allCoupledMatrix`, `allCoupledMatrix_add_smul`, `allCoupledMatrix_isHermitian`;
* ★★★ `hamiltonianFlow_allCoupled_carrier` — **the carrier moves by the propagator of the
  constant matrix of the conserved angles**;
* ★★★ `hamiltonianFlow_allCoupled_pointers` — **every pointer's first angle advances by its
  profile's derivative times the accumulated energy of its observable along that orbit, and its
  second angle is fixed**.

## Exact scope

* **Induction on the level over `hamiltonianFlow_stepEnergy`**; nothing here is new beyond
  `LF4/PointerStep.lean`. The matrices and profiles are sequences indexed by `ℕ`; level `n`
  uses the first `n + 1`.
* **Only the bare arena.** The matrices are arbitrary Hermitian matrices on the ray's space; no
  carrier, gate or record is defined here.
* **The coupling's form is assumed**, as in #368: each pointer's term is a ray observable times
  a function of that pointer's conserved angle; no moving angle enters the energy and there is
  no term between pointers.
* **The preserved measure** is `towerVolume_map_hamiltonianFlow` of `LF4/TowerVolume.lean`,
  which holds for every smooth energy of the tower; it is not restated here.

References: `LF4/PointerStep.lean` (`hamiltonianFlow_stepEnergy`, `hamiltonianFlow_congr`);
`LF4/PointerTower.lean` (`Tower`, `towerCarrier`, `towerPointers`, `carrierEnergy`);
`LF4/ArenaCoupledFlow.lean` (`hamiltonianFlow_coupledEnergy`, `coupledMatrix`);
`LF4/HexaCoupledFlow.lean` (`sixCoupledFlow`, six tori written out);
`specs/BACKLOG.md` #447, #445; `specs/future-work.md`.
-/

@[expose] public section

open Projectivization DifferentialForm MeasureTheory
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator

namespace CSD
namespace LF4

noncomputable section

variable {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
  (B : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) {f : ℕ → ℝ → ℝ}
  (hf : ∀ j, Function.Periodic (f j) 1)

/-- **The carrier coupled to every torus of the tower through its second angle**:
`−2⟨A⟩ − 2 Σ_{j ≤ n} ⟨B_j⟩ f_j(ψ_j₂)`. -/
def allCoupledEnergy : ∀ n, Tower N n → ℝ
  | 0 => coupledEnergy A (B 0) (hf 0)
  | n + 1 => stepEnergy (allCoupledEnergy n) (carrierEnergy (B (n + 1)) n) (hf (n + 1))

theorem contMDiff_allCoupledEnergy (hc : ∀ j, ContDiff ℝ ∞ (f j)) :
    ∀ n, ContMDiff 𝓘(ℝ, TModel N n) 𝓘(ℝ, ℝ) ∞ (allCoupledEnergy A B hf n)
  | 0 => contMDiff_coupledEnergy A (B 0) (hf 0) (hc 0)
  | n + 1 => contMDiff_stepEnergy (contMDiff_allCoupledEnergy hc n)
      (contMDiff_carrierEnergy (B (n + 1)) n) (hf (n + 1)) (hc (n + 1))

theorem schrodingerHamiltonian_add_real_smul (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (c : ℝ) (x : CPN (N + 1)) :
    schrodingerHamiltonian (A + ((c : ℝ) : ℂ) • C) x
      = schrodingerHamiltonian A x + c * schrodingerHamiltonian C x := by
  rw [schrodingerHamiltonian, schrodingerHamiltonian, schrodingerHamiltonian, expectation_add,
    expectation_real_smul]
  ring

/-- The energy with `c C` added to the uncoupled matrix is the energy with `c` times the
carrier energy of `C` added. -/
theorem allCoupledEnergy_add_smul (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (c : ℝ) :
    ∀ n, allCoupledEnergy A B hf n + c • carrierEnergy C n
      = allCoupledEnergy (A + ((c : ℝ) : ℂ) • C) B hf n
  | 0 => by
    funext z
    show schrodingerHamiltonian A (z : KSigma (N + 1)).1
        + schrodingerHamiltonian (B 0) (z : KSigma (N + 1)).1
          * torusPotential (hf 0) (z : KSigma (N + 1)).2
        + c * schrodingerHamiltonian C (z : KSigma (N + 1)).1
      = schrodingerHamiltonian (A + ((c : ℝ) : ℂ) • C) (z : KSigma (N + 1)).1
        + schrodingerHamiltonian (B 0) (z : KSigma (N + 1)).1
          * torusPotential (hf 0) (z : KSigma (N + 1)).2
    rw [schrodingerHamiltonian_add_real_smul]
    ring
  | n + 1 => by
    funext z
    have h := congrFun (allCoupledEnergy_add_smul C c n) (z : Tower N n × KTorus).1
    show allCoupledEnergy A B hf n (z : Tower N n × KTorus).1
        + carrierEnergy (B (n + 1)) n (z : Tower N n × KTorus).1
          * torusPotential (hf (n + 1)) (z : Tower N n × KTorus).2
        + c * carrierEnergy C n (z : Tower N n × KTorus).1
      = allCoupledEnergy (A + ((c : ℝ) : ℂ) • C) B hf n (z : Tower N n × KTorus).1
        + carrierEnergy (B (n + 1)) n (z : Tower N n × KTorus).1
          * torusPotential (hf (n + 1)) (z : Tower N n × KTorus).2
    rw [← h]
    show _ = allCoupledEnergy A B hf n (z : Tower N n × KTorus).1
        + c * carrierEnergy C n (z : Tower N n × KTorus).1 + _
    ring

/-- **The carrier's matrix at a point of the tower**: `A + Σ_{j ≤ n} f_j(ψ_j₂) B_j`, constant
along the flow. -/
def allCoupledMatrix : ∀ n, Tower N n → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ
  | 0 => fun z => coupledMatrix A (B 0) (hf 0) (z : KSigma (N + 1)).2.2
  | n + 1 => fun z => allCoupledMatrix n (z : Tower N n × KTorus).1
      + (((hf (n + 1)).lift (z : Tower N n × KTorus).2.2 : ℝ) : ℂ) • B (n + 1)

theorem allCoupledMatrix_add_smul (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (c : ℝ) :
    ∀ (n : ℕ) (z : Tower N n), allCoupledMatrix (A + ((c : ℝ) : ℂ) • C) B hf n z
      = allCoupledMatrix A B hf n z + ((c : ℝ) : ℂ) • C
  | 0, z => by
    show A + ((c : ℝ) : ℂ) • C + _ = A + _ + ((c : ℝ) : ℂ) • C
    abel
  | n + 1, z => by
    show allCoupledMatrix (A + ((c : ℝ) : ℂ) • C) B hf n (z : Tower N n × KTorus).1 + _
      = allCoupledMatrix A B hf n (z : Tower N n × KTorus).1 + _ + ((c : ℝ) : ℂ) • C
    rw [allCoupledMatrix_add_smul C c n]
    abel

variable {A B}

theorem allCoupledMatrix_isHermitian (hA : A.IsHermitian) (hB : ∀ j, (B j).IsHermitian) :
    ∀ (n : ℕ) (z : Tower N n), (allCoupledMatrix A B hf n z).IsHermitian
  | 0, _ => coupledMatrix_isHermitian hA (hB 0) (hf 0) _
  | n + 1, z => isHermitian_add_real_smul
      (allCoupledMatrix_isHermitian hA hB n (z : Tower N n × KTorus).1) (hB (n + 1)) _

omit hf in
theorem towerPointers_last (n : ℕ) (z : Tower N (n + 1)) :
    towerPointers N (n + 1) z (Fin.last (n + 1)) = (z : Tower N n × KTorus).2 :=
  Fin.snoc_last (α := fun _ => KTorus) _ _

omit hf in
theorem towerPointers_castSucc (n : ℕ) (z : Tower N (n + 1)) (i : Fin (n + 1)) :
    towerPointers N (n + 1) z i.castSucc = towerPointers N n (z : Tower N n × KTorus).1 i :=
  Fin.snoc_castSucc (α := fun _ => KTorus) _ _ i

/-- The step: the flow at level `n + 1` in terms of the flow at level `n` with the newest
conserved profile value added to the uncoupled matrix. -/
theorem hamiltonianFlow_allCoupled_succ (hc : ∀ j, ContDiff ℝ ∞ (f j)) (t : ℝ) (n : ℕ)
    (s : Tower N n) (ψ : KTorus) :
    (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
        (contMDiff_allCoupledEnergy A B hf hc (n + 1)) t ((s, ψ) : Tower N n × KTorus)
      = (((towerForm_isSymplectic N n).hamiltonianFlow
            (contMDiff_allCoupledEnergy
              (A + (((hf (n + 1)).lift ψ.2 : ℝ) : ℂ) • B (n + 1)) B hf hc n) t s,
          (ψ.1 + (((hf (n + 1)).deriv_periodic.lift ψ.2 * ∫ u in (0 : ℝ)..t,
              carrierEnergy (B (n + 1)) n ((towerForm_isSymplectic N n).hamiltonianFlow
                (contMDiff_allCoupledEnergy
                  (A + (((hf (n + 1)).lift ψ.2 : ℝ) : ℂ) • B (n + 1)) B hf hc n) u s) : ℝ) :
            AddCircle (1 : ℝ)), ψ.2)) : Tower N n × KTorus) := by
  have h := hamiltonianFlow_stepEnergy (towerForm_isSymplectic N n)
    (contMDiff_allCoupledEnergy A B hf hc n) (contMDiff_carrierEnergy (B (n + 1)) n)
    (hf (n + 1)) (hc (n + 1)) t s ψ
  rw [hamiltonianFlow_congr (towerForm_isSymplectic N n)
    (allCoupledEnergy_add_smul A B hf (B (n + 1)) ((hf (n + 1)).lift ψ.2) n) _
    (contMDiff_allCoupledEnergy (A + (((hf (n + 1)).lift ψ.2 : ℝ) : ℂ) • B (n + 1)) B hf hc
      n)] at h
  exact h

/-- ★★★ **The carrier of the all-coupled flow.** At every level the carrier moves by the
propagator of the constant matrix `A + Σ_j f_j(ψ_j₂) B_j` of the conserved angles. -/
theorem hamiltonianFlow_allCoupled_carrier (hB : ∀ j, (B j).IsHermitian)
    (hc : ∀ j, ContDiff ℝ ∞ (f j)) (t : ℝ) :
    ∀ (n : ℕ) (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (hA : A.IsHermitian) (z : Tower N n),
      towerCarrier N n ((towerForm_isSymplectic N n).hamiltonianFlow
          (contMDiff_allCoupledEnergy A B hf hc n) t z)
        = Matrix.schrodingerUnitary (allCoupledMatrix_isHermitian hf hA hB n z) t
            • towerCarrier N n z
  | 0, A, hA, z => congrArg Prod.fst
      (hamiltonianFlow_coupledEnergy hA (hB 0) (hf 0) (hc 0) t (z : KSigma (N + 1)).1
        (z : KSigma (N + 1)).2)
  | n + 1, A, hA, z => by
    have h := hamiltonianFlow_allCoupled_succ (A := A) (B := B) hf hc t n
      (z : Tower N n × KTorus).1 (z : Tower N n × KTorus).2
    have h1 := congrArg (fun y : Tower N n × KTorus => towerCarrier N n y.1) h
    refine h1.trans ?_
    show towerCarrier N n _ = _
    rw [hamiltonianFlow_allCoupled_carrier hB hc t n _
      (isHermitian_add_real_smul hA (hB (n + 1)) _) (z : Tower N n × KTorus).1,
      schrodingerUnitary_congr
        (allCoupledMatrix_add_smul A B hf (B (n + 1)) _ n (z : Tower N n × KTorus).1)
        _ (allCoupledMatrix_isHermitian hf hA hB (n + 1) z)]
    rfl

/-- ★★★ **The pointers of the all-coupled flow.** At every level pointer `j`'s first angle
advances by `f_j'(ψ_j₂)` times the accumulated `−2⟨B_j⟩` along the carrier's orbit, and its
second angle is fixed. -/
theorem hamiltonianFlow_allCoupled_pointers (hB : ∀ j, (B j).IsHermitian)
    (hc : ∀ j, ContDiff ℝ ∞ (f j)) (t : ℝ) :
    ∀ (n : ℕ) (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (hA : A.IsHermitian) (z : Tower N n)
      (j : Fin (n + 1)),
      towerPointers N n ((towerForm_isSymplectic N n).hamiltonianFlow
          (contMDiff_allCoupledEnergy A B hf hc n) t z) j
        = ((towerPointers N n z j).1
            + (((hf j).deriv_periodic.lift (towerPointers N n z j).2 * ∫ u in (0 : ℝ)..t,
                schrodingerHamiltonian (B j)
                  (Matrix.schrodingerUnitary (allCoupledMatrix_isHermitian hf hA hB n z) u
                    • towerCarrier N n z) : ℝ) : AddCircle (1 : ℝ)),
          (towerPointers N n z j).2)
  | 0, A, hA, z, j => by
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact congrArg Prod.snd
      (hamiltonianFlow_coupledEnergy hA (hB 0) (hf 0) (hc 0) t (z : KSigma (N + 1)).1
        (z : KSigma (N + 1)).2)
  | n + 1, A, hA, z, j => by
    have h := hamiltonianFlow_allCoupled_succ (A := A) (B := B) hf hc t n
      (z : Tower N n × KTorus).1 (z : Tower N n × KTorus).2
    have hU := schrodingerUnitary_congr
      (allCoupledMatrix_add_smul A B hf (B (n + 1))
        ((hf (n + 1)).lift (z : Tower N n × KTorus).2.2) n (z : Tower N n × KTorus).1)
      (allCoupledMatrix_isHermitian hf (isHermitian_add_real_smul hA (hB (n + 1)) _) hB n
        (z : Tower N n × KTorus).1)
      (allCoupledMatrix_isHermitian hf hA hB (n + 1) z)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have h2 := congrArg (fun y : Tower N n × KTorus => y.2) h
      rw [towerPointers_last, towerPointers_last]
      refine h2.trans ?_
      have hint : ∀ u : ℝ, carrierEnergy (B (n + 1)) n
          ((towerForm_isSymplectic N n).hamiltonianFlow
            (contMDiff_allCoupledEnergy
              (A + (((hf (n + 1)).lift (z : Tower N n × KTorus).2.2 : ℝ) : ℂ) • B (n + 1))
              B hf hc n) u (z : Tower N n × KTorus).1)
          = schrodingerHamiltonian (B (n + 1))
            (Matrix.schrodingerUnitary (allCoupledMatrix_isHermitian hf hA hB (n + 1) z) u
              • towerCarrier N (n + 1) z) := fun u => by
        show schrodingerHamiltonian (B (n + 1)) (towerCarrier N n _) = _
        rw [hamiltonianFlow_allCoupled_carrier hf hB hc u n _
          (isHermitian_add_real_smul hA (hB (n + 1)) _) (z : Tower N n × KTorus).1, hU]
        rfl
      dsimp only
      simp only [hint]
      rfl
    · have h1 := congrArg (fun y : Tower N n × KTorus => towerPointers N n y.1 i) h
      rw [towerPointers_castSucc, towerPointers_castSucc]
      refine h1.trans ?_
      show towerPointers N n _ i = _
      rw [hamiltonianFlow_allCoupled_pointers hB hc t n _
        (isHermitian_add_real_smul hA (hB (n + 1)) _) (z : Tower N n × KTorus).1 i, hU]
      rfl

end

end LF4
end CSD
