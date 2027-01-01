/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.BellRecordAfterFlow
public import CsdLean4.RecordLayer.HamiltonianBinaryMeasurement
public import CsdLean4.RecordLayer.UnifiedReleasedTransit

/-!
# A record of a Bell outcome formed by a flow, on the pair's lattice arena

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), the open item 3 of
`specs/lorentzian-causality-programme.md` §24.4; BACKLOG #449, #445. Assumption UA-24 (the
detector's calibration); no new assumption.

**What was there.** The measurement programme (#445) has a smooth binary detector on any
arena `ℂℙᴺ × 𝕋²`: for a Hermitian projector `P`, the flow of one energy carries a fraction
`⟨P⟩` of the ready pointers into `Yes` (`binaryMeasurement_ramp`,
`RecordLayer/HamiltonianBinaryMeasurement.lean`). The Bell record of the corpus is formed by
the de-isolation flow on a sixteen-dimensional arena (`LF6/TwoWingRecord.lean`).
`RecordLayer/BellRecordAtTwoSites.lean` and `BellRecordAfterFlow.lean` read the singlet's
weights on the lattice as expectations of a ray, and say that no record is formed there.
The detector had not been put on the pair's arena.

**What is here.** The detector of #445 on the pair of carriers, with `P` the coincidence
projector of a Bell outcome.

* `reindex_isHermitian_of`, `reindex_mul_self_of`, ★★ `volume_binaryYes_of_ray` — **the
  detector on any index**: for a Hermitian projector `P` of an index `ν` relabelled as
  `Fin (N + 1)` and a ray `p`, the ready pointers that the flow carries into `Yes` have
  volume `⟨P⟩_p` times the volume of the ready ones;
* `coincidence_isHermitian`, `coincidence_mul_self`, `carried_isHermitian`,
  `carried_mul_self`, `carried_coincidence_isHermitian`, `carried_coincidence_mul_self`;
* ★★★ `bell_outcome_record_at_two_sites` — **the record of a Bell outcome, from a flow**:
  on the pair's arena with the singlet placed at `xA`, `xB`, the detector of the coincidence
  "first particle at `xA` with sign `s` along `a`, second at `xB` with sign `t` along `b`"
  carries into `Yes` a fraction `P_st a b s t = (1 − s t a·b)/4` of the ready pointers;
* ★★★ `bell_outcome_record_after_flow` — **after the pair's free flow**: on the torus, the
  detector of the carried coincidence, a matrix fixed before the run, carries into `Yes` the
  same fraction `P_st a b s t` from the flowed ray.

## What this establishes

On the pair's lattice arena a Bell outcome has a record formed by a flow of one energy,
with the singlet's weight as the volume of the starts that give it, before the pair's flow
and after it. The record is one pointer's, for the coincidence of both particles: one
record against both entities (UA-26).

## Exact scope

* **The weight is the detector's calibration (UA-24)**, as in #445: the fraction is `⟨P⟩`
  because the coupling, the profile, the flow time and the readout edge are matched. Posit
  1 is not discharged.
* **One detector for each outcome.** `P` is the projector of one of the four outcomes, and
  the pointer says `Yes` or `No` to it. A single detector with four outcomes is not built.
* **The detector is coupled to both sites at once**: its energy holds the coincidence
  projector. It is a coincidence detector, not two wing detectors, and nothing is said here
  about one wing's statistics under the other's setting. Two wing detectors are
  `RecordLayer/TwoWingDetectors.lean` (UD-566).
* **After the flow the detector is the carried one**: `(W A Wᴴ) ⊗ (W B Wᴴ)`, a projector
  fixed before the run and not confined to two regions. Cut to two regions it is within the
  cone's tail of this one (`abs_arenaObs_flowed_coincidence_torus_le`), but the cut matrix
  is not a projector and the detector's theorem is for projectors.
* **The pair's flow and the detector's flow are two flows in turn**, the second from the
  ray the first leaves; they are not one energy.
* **Volumes of pointer starts at a fixed carrier ray**, as in #445.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #445;
`specs/lorentzian-causality-programme.md` (§24.4, §25);
`specs/unified-record-spacetime-plan.md` (UA-24, UA-26, UD-549, UD-550, UD-561);
`specs/POSITS.md` (Posit 1);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`binaryMeasurement_ramp`, `binaryFlow`,
`binaryReady`, `rampF`); `RecordLayer/UnifiedReleasedTransit.lean`
(`expectation_reindex_eq`); `RecordLayer/BellRecordAtTwoSites.lean`
(`bell_weights_at_two_sites`, `latticeSinglet`, `atSite`);
`RecordLayer/BellRecordAfterFlow.lean` (`arenaObs_flowed_coincidence`,
`atSite_isHermitian`, `atSite_mul_atSite`); `LF6/TwoWingRecord.lean` (the record on the
sixteen-dimensional arena).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF3 CSD.LF4 Projectivization MeasureTheory Set Matrix NormedSpace
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Kronecker

namespace CSD.RecordLayer

/-! ### The detector on any index -/

section Generic

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {N : ℕ} (e : ν ≃ Fin (N + 1))

omit [Fintype ν] [DecidableEq ν] in
theorem reindex_isHermitian_of {P : Matrix ν ν ℂ} (hP : P.IsHermitian) :
    (Matrix.reindex e e P).IsHermitian := hP.submatrix e.symm

omit [DecidableEq ν] in
theorem reindex_mul_self_of {P : Matrix ν ν ℂ} (hPP : P * P = P) :
    Matrix.reindex e e P * Matrix.reindex e e P = Matrix.reindex e e P := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hPP]

omit [DecidableEq ν] in
/-- ★★ **The smooth binary detector on any index.** For a Hermitian projector `P` and a ray
`p`: the ready pointers carried into `Yes` have volume `⟨P⟩_p` times that of the ready
ones. -/
theorem volume_binaryYes_of_ray {P : Matrix ν ν ℂ} (hP : P.IsHermitian) (hPP : P * P = P)
    {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4) (p : GenArena ν) :
    volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow (Matrix.reindex e e P) rampF_periodic contDiff_rampF L
            (idxArenaEquiv e p, q)).2.1 ∈ Ioc (3 * L) (4 * L)}
      = ENNReal.ofReal (arenaObs P p) * volume (binaryReady L) := by
  have h := (binaryMeasurement_ramp (reindex_isHermitian_of e hP) (reindex_mul_self_of e hPP)
    hL0 hL).2.1 (idxArenaEquiv e p)
  rw [expectation_reindex_eq, Equiv.symm_apply_apply] at h
  exact h

end Generic

/-! ### The coincidence projector, and the carried one -/

section Projectors

variable {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]

omit [Fintype Q] [Fintype S] [DecidableEq S] in
theorem coincidence_isHermitian (xA xB : Q) {A B : Matrix S S ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (atSite xA A ⊗ₖ atSite xB B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (atSite_isHermitian xA hA).eq,
    (atSite_isHermitian xB hB).eq]

omit [DecidableEq S] in
theorem coincidence_mul_self (xA xB : Q) {A B : Matrix S S ℂ} (hAA : A * A = A)
    (hBB : B * B = B) :
    (atSite xA A ⊗ₖ atSite xB B) * (atSite xA A ⊗ₖ atSite xB B)
      = atSite xA A ⊗ₖ atSite xB B := by
  rw [← Matrix.mul_kronecker_mul, atSite_mul_atSite, atSite_mul_atSite, hAA, hBB]

end Projectors

section Carried

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

theorem carried_isHermitian (W : Matrix.unitaryGroup ν ℂ) {A : Matrix ν ν ℂ}
    (hA : A.IsHermitian) : (W.val * A * (W.val)ᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

theorem carried_mul_self (W : Matrix.unitaryGroup ν ℂ) {A : Matrix ν ν ℂ} (hAA : A * A = A) :
    (W.val * A * (W.val)ᴴ) * (W.val * A * (W.val)ᴴ) = W.val * A * (W.val)ᴴ := by
  have hW : (W.val)ᴴ * W.val = 1 := by
    have hmem := W.property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
  rw [show (W.val * A * (W.val)ᴴ) * (W.val * A * (W.val)ᴴ)
      = W.val * (A * ((W.val)ᴴ * W.val) * A) * (W.val)ᴴ by simp only [Matrix.mul_assoc],
    hW, Matrix.mul_one, hAA]

theorem carried_coincidence_isHermitian (W : Matrix.unitaryGroup ν ℂ) {A B : Matrix ν ν ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((W.val * A * (W.val)ᴴ) ⊗ₖ (W.val * B * (W.val)ᴴ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (carried_isHermitian W hA).eq,
    (carried_isHermitian W hB).eq]

theorem carried_coincidence_mul_self (W : Matrix.unitaryGroup ν ℂ) {A B : Matrix ν ν ℂ}
    (hAA : A * A = A) (hBB : B * B = B) :
    ((W.val * A * (W.val)ᴴ) ⊗ₖ (W.val * B * (W.val)ᴴ))
        * ((W.val * A * (W.val)ᴴ) ⊗ₖ (W.val * B * (W.val)ᴴ))
      = (W.val * A * (W.val)ᴴ) ⊗ₖ (W.val * B * (W.val)ᴴ) := by
  rw [← Matrix.mul_kronecker_mul, carried_mul_self W hAA, carried_mul_self W hBB]

end Carried

/-! ### The record of a Bell outcome -/

section Sites

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- ★★★ **The record of a Bell outcome, formed by a flow, at two sites.** The pair's arena
relabelled by `e`; the singlet placed at `xA`, `xB`; the detector of the coincidence of the
outcome `(s, t)` at the settings `(a, b)`. The ready pointers carried into `Yes` in the
flow time `L` have volume `P_st a b s t` times that of the ready ones. -/
theorem bell_outcome_record_at_two_sites {N : ℕ}
    (e : (Q × Fin 2) × (Q × Fin 2) ≃ Fin (N + 1)) (xA xB : Q) (s t : Sign)
    (a b : DetectorSetting) {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4) :
    volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow
            (Matrix.reindex e e (atSite xA (spinProj s a) ⊗ₖ atSite xB (spinProj t b)))
            rampF_periodic contDiff_rampF L
            (idxArenaEquiv e (latticeSinglet xA xB), q)).2.1 ∈ Ioc (3 * L) (4 * L)}
      = ENNReal.ofReal (P_st a b s t) * volume (binaryReady L) := by
  rw [volume_binaryYes_of_ray e
    (coincidence_isHermitian xA xB (spinProj_isHermitian s a) (spinProj_isHermitian t b))
    (coincidence_mul_self xA xB (spinProj_idem s a) (spinProj_idem t b)) hL0 hL,
    bell_weights_at_two_sites]

end Sites

section Torus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L' : ℕ} [NeZero L']
  {α : ι → Matrix (Fin 2) (Fin 2) ℂ} {β : Matrix (Fin 2) (Fin 2) ℂ}

/-- ★★★ **The record of a Bell outcome after the pair's free flow.** On the torus, with the
pair flowed for the time `t`: the detector of the carried coincidence carries into `Yes`
the fraction `P_st a b s s'` of the ready pointers, from the flowed ray. -/
theorem bell_outcome_record_after_flow (h : IsCliffordFamily α β) (J μ t : ℝ) {N : ℕ}
    (e : ((ι → ZMod L') × Fin 2) × ((ι → ZMod L') × Fin 2) ≃ Fin (N + 1))
    (xA xB : ι → ZMod L') (s s' : Sign) (a b : DetectorSetting) {L : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 4) :
    volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow
            (Matrix.reindex e e
              (((idxFreeU (latticeDiracHam_isHermitian (L := L') h J μ) t).val
                  * atSite xA (spinProj s a)
                  * ((idxFreeU (latticeDiracHam_isHermitian (L := L') h J μ) t).val)ᴴ)
                ⊗ₖ ((idxFreeU (latticeDiracHam_isHermitian (L := L') h J μ) t).val
                  * atSite xB (spinProj s' b)
                  * ((idxFreeU (latticeDiracHam_isHermitian (L := L') h J μ) t).val)ᴴ)))
            rampF_periodic contDiff_rampF L
            (idxArenaEquiv e
              (arenaKick (kronU (idxFreeU (latticeDiracHam_isHermitian (L := L') h J μ) t)
                (idxFreeU (latticeDiracHam_isHermitian (L := L') h J μ) t))
                (latticeSinglet xA xB)), q)).2.1 ∈ Ioc (3 * L) (4 * L)}
      = ENNReal.ofReal (P_st a b s s') * volume (binaryReady L) := by
  rw [volume_binaryYes_of_ray e
    (carried_coincidence_isHermitian _
      (atSite_isHermitian xA (spinProj_isHermitian s a))
      (atSite_isHermitian xB (spinProj_isHermitian s' b)))
    (carried_coincidence_mul_self _
      (by rw [atSite_mul_atSite, spinProj_idem]) (by rw [atSite_mul_atSite, spinProj_idem]))
    hL0 hL, arenaObs_flowed_coincidence, bell_weights_at_two_sites]

end Torus

end CSD.RecordLayer

end
