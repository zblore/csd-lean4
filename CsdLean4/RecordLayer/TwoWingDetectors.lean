/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.BellOutcomeRecordOnLattice
public import CsdLean4.RecordLayer.SelectThenChainOutside

/-!
# Two wing detectors, each with its own record

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), objective (4) with
records, the item left open by `specs/lorentzian-causality-programme.md` §25.1; BACKLOG
#449, #445. Assumption UA-24; UA-26 is what the result bears on. No new assumption.

**What was there.** No operation of the form `1 ⊗ V` changes an expectation of `A ⊗ 1`
(`arenaObs_remote_operation`, `RecordLayer/AdaptiveNoSignalling.lean`): expectations, no
records. The smooth binary detector conserves the expectation of its own projector
(`expectation_binaryFlow`) and of every Hermitian matrix that commutes with it
(`expectation_binaryFlow_of_commute`, `RecordLayer/SelectThenChainOutside.lean`, #445). Two runs on one system with a new pointer have a product law
(`joint_law_new_pointer`, `RecordLayer/OutcomeJointLaw.lean`). The coincidence detector of a
Bell outcome has the singlet's weight (`bell_outcome_record_at_two_sites`). Two detectors,
one on each wing of the pair, had not been run in turn.

**What is here.** Wing B's detector runs, with its own pointer; then wing A's, with its own.

* ★★★ `volume_binaryYes_after_commuting_detector` — **a second detector after a first that
  commutes with it**: from the carrier the first detector leaves, whatever its projector,
  its flow time and its pointer's start, the second detector's `Yes` volume is the
  expectation of its own projector at the carrier before the first ran;
* `pairWingA`, `pairWingB`, `pairWingA_commute_pairWingB`, `arenaObs_pairWingA_latticeSinglet`;
* ★★★ `pairWingA_record_after_pairWingB` — **no signalling, with records**: for the singlet placed at
  two sites, wing A's detector carries half of its ready pointers into `Yes`, after wing B's
  detector has run at any setting, for any time, from any pointer start;
* ★★★ `pairWingA_record_same_for_every_pairWingB_pointer` — **and the two records are not
  correlated**: wing A's `Yes` volume is the same from every start of wing B's pointer, so
  the same after a `Yes` of wing B as after a `No`;
* ★★ `half_ne_two_mul_P_st` — whereas the singlet gives `(1 − s t a·b)/2` for wing A after a
  given result at wing B, which is not `1/2` unless `a·b = 0`.

## What this establishes

With two wing detectors of #445's kind, each with its own pointer, no setting or action at
wing B changes wing A's record statistics: operational no-signalling holds for records.
But the two records are independent of each other, so the singlet's correlations are not
in them. The correlations are in the record of the coincidence, one record for both
particles (`bell_outcome_record_at_two_sites`). This is what UA-26 says: one record against
both entities, not two.

## Exact scope

* **The detectors of #445**, which move the carrier by a unitary that commutes with their
  projector and do not select a branch of it. A detector that left the carrier in the
  eigenstate it recorded would correlate the two records; none is in the corpus.
* **Wing B first, then wing A**, two flows in turn, with no flow of the pair between them.
* **The wings are the two factors of the pair's index**, with each particle's projector at
  its site; an apparatus at a place that acts on whichever particle is there is the bound
  of `RecordLayer/TwoParticleLatticeWings.lean`, not this identity.
* **The joint volume of the two records is not computed.** The statement is that wing A's
  volume is the same from every start of wing B's pointer.
* **UA-24**: the volumes are the detector's calibration.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #445;
`specs/lorentzian-causality-programme.md` (§25, §27);
`specs/unified-record-spacetime-plan.md` (UA-24, UA-26, UD-561, UD-566);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`binaryFlow`, `binaryMeasurement_ramp`,
`expectation_binaryFlow`); `RecordLayer/SelectThenChainOutside.lean`
(`expectation_binaryFlow_of_commute`);
`RecordLayer/BellOutcomeRecordOnLattice.lean` (`bell_outcome_record_at_two_sites`,
`reindex_isHermitian_of`, `reindex_mul_self_of`); `RecordLayer/AdaptiveNoSignalling.lean`
(`arenaObs_remote_operation`, `kronecker_one_mul_one_kronecker_comm`);
`RecordLayer/OutcomeJointLaw.lean` (`joint_law_new_pointer`);
`RecordLayer/BellRecordAtTwoSites.lean` (`latticeSinglet`, `pairPlace_first`,
`arenaObs_left_spinProj_singletSpinRay`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF3 CSD.LF4 Projectivization MeasureTheory Set Matrix NormedSpace
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Kronecker

namespace CSD.RecordLayer

/-! ### A detector after a detector that commutes with it -/

section General

variable {N : ℕ} {P A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- ★★★ **A second detector after a first that commutes with it.** The first detector, of
`P`, runs for the time `t` from the pointer start `θ`. From the carrier it leaves, the
detector of `A` carries into `Yes` a volume `⟨A⟩_x` times that of the ready pointers, `x`
the carrier before the first detector ran. -/
theorem volume_binaryYes_after_commuting_detector (hP : P.IsHermitian) (hA : A.IsHermitian)
    (hAA : A * A = A) (hAP : A * P = P * A) (t : ℝ) (x : CPN (N + 1)) (θ : KTorus) {L : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 4) :
    volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow A rampF_periodic contDiff_rampF L
            ((binaryFlow P rampF_periodic contDiff_rampF t (x, θ)).1, q)).2.1
          ∈ Ioc (3 * L) (4 * L)}
      = ENNReal.ofReal (expectation A x) * volume (binaryReady L) := by
  rw [(binaryMeasurement_ramp hA hAA hL0 hL).2.1
      (binaryFlow P rampF_periodic contDiff_rampF t (x, θ)).1,
    expectation_binaryFlow_of_commute hA hAP hP t x θ]

end General

/-! ### The two wings of the pair -/

section Wings

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **Wing A's projector**: the first particle at `xA` with the sign `s` along `a`. -/
def pairWingA (xA : Q) (s : Sign) (a : DetectorSetting) :
    Matrix ((Q × Fin 2) × (Q × Fin 2)) ((Q × Fin 2) × (Q × Fin 2)) ℂ :=
  atSite xA (spinProj s a) ⊗ₖ (1 : Matrix (Q × Fin 2) (Q × Fin 2) ℂ)

/-- **Wing B's projector**: the second particle at `xB` with the sign `t` along `b`. -/
def pairWingB (xB : Q) (t : Sign) (b : DetectorSetting) :
    Matrix ((Q × Fin 2) × (Q × Fin 2)) ((Q × Fin 2) × (Q × Fin 2)) ℂ :=
  (1 : Matrix (Q × Fin 2) (Q × Fin 2) ℂ) ⊗ₖ atSite xB (spinProj t b)

omit [Fintype Q] in
theorem pairWingA_isHermitian (xA : Q) (s : Sign) (a : DetectorSetting) :
    (pairWingA xA s a).IsHermitian := by
  rw [pairWingA, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
    (atSite_isHermitian xA (spinProj_isHermitian s a)).eq, Matrix.conjTranspose_one]

omit [Fintype Q] in
theorem pairWingB_isHermitian (xB : Q) (t : Sign) (b : DetectorSetting) :
    (pairWingB xB t b).IsHermitian := by
  rw [pairWingB, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
    (atSite_isHermitian xB (spinProj_isHermitian t b)).eq, Matrix.conjTranspose_one]

theorem pairWingA_mul_self (xA : Q) (s : Sign) (a : DetectorSetting) :
    pairWingA xA s a * pairWingA xA s a = pairWingA xA s a := by
  rw [pairWingA, ← Matrix.mul_kronecker_mul, atSite_mul_atSite, spinProj_idem, Matrix.mul_one]

theorem pairWingA_commute_pairWingB (xA xB : Q) (s t : Sign) (a b : DetectorSetting) :
    pairWingA xA s a * pairWingB xB t b = pairWingB xB t b * pairWingA xA s a :=
  kronecker_one_mul_one_kronecker_comm _ _

/-- Wing A's weight on the placed singlet: `1/2`. -/
theorem arenaObs_pairWingA_latticeSinglet (xA xB : Q) (s : Sign) (a : DetectorSetting) :
    arenaObs (pairWingA xA s a) (latticeSinglet xA xB) = 1 / 2 := by
  rw [pairWingA, latticeSinglet, placedPair,
    arenaObs_mk_isometry (pairPlace_isometry xA xB) _ singlet_ne_zero, pairPlace_first]
  exact arenaObs_left_spinProj_singletSpinRay s a

variable {N : ℕ} (e : (Q × Fin 2) × (Q × Fin 2) ≃ Fin (N + 1))

/-- ★★★ **No signalling, with records.** The singlet placed at `xA`, `xB`. Wing B's
detector, at the setting `b` and sign `t`, runs for any time `u` from any pointer start
`θ`. Then wing A's detector carries half of its ready pointers into `Yes`. -/
theorem pairWingA_record_after_pairWingB (xA xB : Q) (s t : Sign) (a b : DetectorSetting) (u : ℝ)
    (θ : KTorus) {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4) :
    volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow (Matrix.reindex e e (pairWingA xA s a)) rampF_periodic contDiff_rampF L
            ((binaryFlow (Matrix.reindex e e (pairWingB xB t b)) rampF_periodic contDiff_rampF u
              (idxArenaEquiv e (latticeSinglet xA xB), θ)).1, q)).2.1
          ∈ Ioc (3 * L) (4 * L)}
      = ENNReal.ofReal (1 / 2) * volume (binaryReady L) := by
  have hcomm : Matrix.reindex e e (pairWingA xA s a) * Matrix.reindex e e (pairWingB xB t b)
      = Matrix.reindex e e (pairWingB xB t b) * Matrix.reindex e e (pairWingA xA s a) := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, pairWingA_commute_pairWingB]
  rw [volume_binaryYes_after_commuting_detector
    (reindex_isHermitian_of e (pairWingB_isHermitian xB t b))
    (reindex_isHermitian_of e (pairWingA_isHermitian xA s a))
    (reindex_mul_self_of e (pairWingA_mul_self xA s a)) hcomm u _ θ hL0 hL,
    expectation_reindex_eq, Equiv.symm_apply_apply, arenaObs_pairWingA_latticeSinglet]

/-- ★★★ **The two records are not correlated.** Wing A's `Yes` volume is the same from any
two starts of wing B's pointer, so the same after a `Yes` of wing B as after a `No`. -/
theorem pairWingA_record_same_for_every_pairWingB_pointer (xA xB : Q) (s t : Sign)
    (a b : DetectorSetting) (u : ℝ) (θ θ' : KTorus) {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4) :
    volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow (Matrix.reindex e e (pairWingA xA s a)) rampF_periodic contDiff_rampF L
            ((binaryFlow (Matrix.reindex e e (pairWingB xB t b)) rampF_periodic contDiff_rampF u
              (idxArenaEquiv e (latticeSinglet xA xB), θ)).1, q)).2.1
          ∈ Ioc (3 * L) (4 * L)}
      = volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow (Matrix.reindex e e (pairWingA xA s a)) rampF_periodic contDiff_rampF L
            ((binaryFlow (Matrix.reindex e e (pairWingB xB t b)) rampF_periodic contDiff_rampF u
              (idxArenaEquiv e (latticeSinglet xA xB), θ')).1, q)).2.1
          ∈ Ioc (3 * L) (4 * L)} := by
  rw [pairWingA_record_after_pairWingB e xA xB s t a b u θ hL0 hL,
    pairWingA_record_after_pairWingB e xA xB s t a b u θ' hL0 hL]

end Wings

/-- ★★ **The singlet's weight for one wing after a given result at the other is not `1/2`**,
unless the two settings are orthogonal: `2 P_st = (1 − s t a·b)/2`. -/
theorem half_ne_two_mul_P_st {a b : DetectorSetting} (hab : dotR a b ≠ 0) (s t : Sign) :
    2 * P_st a b s t ≠ 1 / 2 := by
  intro h
  have hs : s.val * t.val ≠ 0 := by
    cases s <;> cases t <;> simp
  have h1 : s.val * t.val * dotR a b = 0 := by
    unfold P_st at h
    linarith
  exact hab ((mul_eq_zero.1 h1).resolve_left hs)

end CSD.RecordLayer

end
