/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.NoSignallingFramework
public import CsdLean4.RecordLayer.TwoWingDetectors

/-!
# Which interventions on the arena are remote, and which are local

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), task LC2;
BACKLOG #449; `specs/lorentzian-causality-programme.md` §32. No new assumption.

**What was there.** `RecordLayer/TwoWingDetectors.lean`: a detector whose projector
commutes with another's keeps that other's `Yes` volume
(`volume_binaryYes_after_commuting_detector`), on
`expectation_binaryFlow_of_commute`. `expectation_conserved_iff_commute`: a carrier flow
keeps the weight of what commutes with its energy. These are single statements about one
operation before one reading. **Not there:** the class of operations, closed under
sequence and choice.

**The laboratory.** A microstate is `(x, q, y)`: the carrier's ray `x`, one observer's
pointer `q`, and `y`, everything else (the other side's pointers, ancillas' registers,
memory, shared coordinates). `𝓑` is the set of matrices the other side may couple to the
carrier. `localAlg 𝓑` is the Hermitian matrices that commute with all of `𝓑`. The
observer's view `labView 𝓑` is the weight of every matrix of `localAlg 𝓑` on the carrier,
and the pointer `q`.

## Remote maps (each `IsRemoteFor (labView 𝓑)`)

* `remoteUnitary` — the carrier's flow by an energy of `𝓑` (hierarchy item 1);
* `remoteDetector` — the smooth binary detector with a projector of `𝓑`, on a pointer
  read out of `y` and written back (items 2, 3, 4: the coupling, the outcome discarded or
  retained, are one map; what differs is what is later done with `y`);
* `remoteMemory` — any change of `y` computed from the whole microstate (items 4, 6: a
  record copied, a register reset, a pointer set).
Ancillas (item 5) are factors of the carrier's index coupled by matrices of `𝓑`. Sequences
(item 7), choices by any function of the microstate (item 8, and more) and shared
coordinates (item 9) are `IsRemoteFor.comp`, `isRemoteFor_adaptive`, `isRemoteFor_shared`.

## Local maps (each `IsLocalFor (labView 𝓑)`)

* `localUnitary` — the carrier's flow by an energy of `localAlg 𝓑`;
* `localDetector` — the detector with a projector of `localAlg 𝓑` on the observer's pointer;
* `localPointerMap` — any map of the observer's pointer.

## Theorems

* `expectation_smul_conj`, `conj_mem_localAlg` — the weight after a flow is the weight of
  the conjugated matrix, which stays in `localAlg 𝓑` when the energy is in it.
* ★★★ `local_instrument_preserves_remote_records` — **after the other side's detector,
  with any projector of `𝓑`, for any time, on any pointer, the observer's detector leaves
  the observer's pointer at the same point of the torus as without it.**
* ★★★ `lab_protocol_pointer_eq` — **for any number of stages, one sequence of local maps
  and any two sequences of remote maps, the observer's pointer after every stage is at the
  same point.**
* ★★ `kron_left_mem_localAlg` — for a carrier of two factors and `𝓑` the matrices
  `1 ⊗ G`, every Hermitian `M ⊗ 1` is in `localAlg 𝓑`.

## What this establishes

For records formed by the detector's flow, no-signalling is not statistical: the
observer's record is the same function of the microstate whatever the other side does
from this class. No law of the microstate is used.

## Exact scope

* **No distance here**: the classes are defined by commutation. With distance and the
  cone's tail: `RecordLayer/RemoteProtocolOutsideCone.lean` (UD-572).
* **The detector is the smooth binary detector with the ramp** (#445). Its record is the
  pointer's place; the observer's pointer reads only weights of `localAlg 𝓑`.
* **A record formed against both entities at once** (UA-26: the coincidence projector
  `A ⊗ B`) is in neither class: its projector is not in `localAlg 𝓑` and not in `𝓑`. Its
  no-signalling is statistical and is `RecordLayer/NoSignallingFramework.lean`'s runs.
* **Excluded: a map that changes the carrier by a matrix outside `𝓑`**, and a local map
  whose choice reads `y` (`not_isLocalFor_of_reads_remote`).
* **Excluded: a reset of a carrier factor to a fixed ray.** For an entangled ray no ray
  with that factor fixed has the other factor's weights, so it is not a map of this
  class (this reason is stated, not proved here). The corpus's related no-go, for a
  pointer, is `RecordLayer/FreshPointer.lean` (`no_fresh_pointer_of_equiv`). A factor is
  renewed by exchange with an ancilla, a flow of `𝓑`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #445;
`specs/lorentzian-causality-programme.md` (§32);
`specs/unified-record-spacetime-plan.md` (UD-566, UD-571);
`RecordLayer/NoSignallingFramework.lean` (`IsRemoteFor`, `IsLocalFor`,
`adaptive_protocol_view_eq`); `RecordLayer/TwoWingDetectors.lean`;
`RecordLayer/SelectThenChainOutside.lean` (`expectation_binaryFlow_of_commute`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`binaryFlow_apply`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF3 CSD.LF4 Matrix MeasureTheory Set AddCircle Projectivization
open scoped Manifold ContDiff Matrix.Norms.L2Operator Kronecker

namespace CSD.RecordLayer

section Lab

variable {N : ℕ} {Y : Type*}

/-- The Hermitian matrices that commute with everything the other side may couple. -/
def localAlg (𝓑 : Set (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) :
    Set (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :=
  {M | M.IsHermitian ∧ ∀ G ∈ 𝓑, M * G = G * M}

/-- **The observer's view**: the weights of `localAlg 𝓑` on the carrier, and the pointer. -/
def labView (𝓑 : Set (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) (s : CPN (N + 1) × KTorus × Y) :
    (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ → ℝ) × KTorus :=
  ((localAlg 𝓑).indicator (fun M => expectation M s.1), s.2.1)

variable {𝓑 : Set (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)}

theorem labView_eq_of {s s' : CPN (N + 1) × KTorus × Y}
    (h : ∀ M ∈ localAlg 𝓑, expectation M s.1 = expectation M s'.1) (hq : s.2.1 = s'.2.1) :
    labView 𝓑 s = labView 𝓑 s' := by
  refine Prod.ext (funext fun M => ?_) hq
  by_cases hM : M ∈ localAlg 𝓑
  · simp only [labView, Set.indicator_of_mem hM]
    exact h M hM
  · simp only [labView, Set.indicator_of_notMem hM]

theorem expectation_eq_of_labView {s s' : CPN (N + 1) × KTorus × Y}
    (h : labView 𝓑 s = labView 𝓑 s') {M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hM : M ∈ localAlg 𝓑) : expectation M s.1 = expectation M s'.1 := by
  have h1 := congrFun (congrArg Prod.fst h) M
  simpa only [labView, Set.indicator_of_mem hM] using h1

theorem pointer_eq_of_labView {s s' : CPN (N + 1) × KTorus × Y}
    (h : labView 𝓑 s = labView 𝓑 s') : s.2.1 = s'.2.1 := congrArg Prod.snd h

/-- The weight after a unitary is the weight of the conjugated matrix. -/
theorem expectation_smul_conj (U : Matrix.unitaryGroup (Fin (N + 1)) ℂ)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (x : CPN (N + 1)) :
    expectation M (U • x) = expectation (star U.val * M * U.val) x := by
  rw [expectation_eq_arenaObs, expectation_eq_arenaObs, ← arenaKick_eq_smul',
    arenaObs_kick_conj]

/-- A matrix of `localAlg 𝓑`, conjugated by the flow of a Hermitian matrix that commutes
with all of `𝓑`, is in `localAlg 𝓑`. -/
theorem conj_mem_localAlg {K M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hK : K.IsHermitian)
    (hKB : ∀ G ∈ 𝓑, K * G = G * K) (hM : M ∈ localAlg 𝓑) (t : ℝ) :
    star (Matrix.schrodingerUnitary hK t).val * M * (Matrix.schrodingerUnitary hK t).val
      ∈ localAlg 𝓑 := by
  set U := (Matrix.schrodingerUnitary hK t).val with hU
  have hUU : star U * U = 1 := by
    have hmem := (Matrix.schrodingerUnitary hK t).property
    rwa [Matrix.mem_unitaryGroup_iff'] at hmem
  have hUU' : U * star U = 1 := by
    have hmem := (Matrix.schrodingerUnitary hK t).property
    rwa [Matrix.mem_unitaryGroup_iff] at hmem
  refine ⟨?_, fun G hG => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, hM.1.eq,
      Matrix.mul_assoc]
  · have hGU : G * U = U * G := by
      have hc : Commute G (t • ((-Complex.I) • K)) :=
        ((show Commute G K from (hKB G hG).symm).smul_right _).smul_right _
      rw [hU, schrodingerUnitary_val]
      exact hc.exp_right.eq
    have hGS : star U * G = G * star U := by
      calc star U * G = star U * G * (U * star U) := by rw [hUU', Matrix.mul_one]
        _ = star U * (G * U) * star U := by simp only [Matrix.mul_assoc]
        _ = star U * (U * G) * star U := by rw [hGU]
        _ = (star U * U) * G * star U := by simp only [Matrix.mul_assoc]
        _ = G * star U := by rw [hUU, Matrix.one_mul]
    calc star U * M * U * G = star U * M * (U * G) := by simp only [Matrix.mul_assoc]
      _ = star U * (M * G) * U := by rw [← hGU]; simp only [Matrix.mul_assoc]
      _ = (star U * G) * M * U := by rw [hM.2 G hG]; simp only [Matrix.mul_assoc]
      _ = G * (star U * M * U) := by rw [hGS]; simp only [Matrix.mul_assoc]

/-! ### The remote maps -/

/-- The carrier's flow by the energy `H`. -/
def remoteUnitary {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hH : H.IsHermitian) (t : ℝ)
    (s : CPN (N + 1) × KTorus × Y) : CPN (N + 1) × KTorus × Y :=
  (Matrix.schrodingerUnitary hH t • s.1, s.2.1, s.2.2)

theorem isRemoteFor_remoteUnitary {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hH : H.IsHermitian) (hHB : H ∈ 𝓑) (t : ℝ) :
    IsRemoteFor (labView (Y := Y) 𝓑) (remoteUnitary hH t) := fun s =>
  labView_eq_of (fun _ hM => (expectation_conserved_iff_commute hM.1 hH).2 (hM.2 H hHB) s.1 t)
    rfl

/-- The smooth binary detector with the projector `P`, run for the time `t` on a pointer
read out of `y` by `get` and written back by `put`. -/
def remoteDetector (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (t : ℝ) (get : Y → KTorus)
    (put : Y → KTorus → Y) (s : CPN (N + 1) × KTorus × Y) : CPN (N + 1) × KTorus × Y :=
  ((binaryFlow P rampF_periodic contDiff_rampF t (s.1, get s.2.2)).1, s.2.1,
    put s.2.2 (binaryFlow P rampF_periodic contDiff_rampF t (s.1, get s.2.2)).2)

theorem isRemoteFor_remoteDetector {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hP : P.IsHermitian) (hPB : P ∈ 𝓑) (t : ℝ) (get : Y → KTorus) (put : Y → KTorus → Y) :
    IsRemoteFor (labView 𝓑) (remoteDetector P t get put) := fun s =>
  labView_eq_of
    (fun _ hM => expectation_binaryFlow_of_commute hM.1 (hM.2 P hPB) hP t s.1 (get s.2.2)) rfl

/-- Any change of everything else, computed from the whole microstate. -/
def remoteMemory (g : CPN (N + 1) × KTorus × Y → Y) (s : CPN (N + 1) × KTorus × Y) :
    CPN (N + 1) × KTorus × Y := (s.1, s.2.1, g s)

theorem isRemoteFor_remoteMemory (g : CPN (N + 1) × KTorus × Y → Y) :
    IsRemoteFor (labView 𝓑) (remoteMemory g) := fun _ => rfl

/-! ### The local maps -/

/-- The carrier's flow by an energy of the observer's. -/
def localUnitary {K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hK : K.IsHermitian) (t : ℝ)
    (s : CPN (N + 1) × KTorus × Y) : CPN (N + 1) × KTorus × Y :=
  (Matrix.schrodingerUnitary hK t • s.1, s.2.1, s.2.2)

theorem isLocalFor_localUnitary {K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hK : K.IsHermitian) (hKB : ∀ G ∈ 𝓑, K * G = G * K) (t : ℝ) :
    IsLocalFor (labView (Y := Y) 𝓑) (localUnitary hK t) := fun s s' h =>
  labView_eq_of (fun M hM => by
    show expectation M (Matrix.schrodingerUnitary hK t • s.1)
      = expectation M (Matrix.schrodingerUnitary hK t • s'.1)
    rw [expectation_smul_conj, expectation_smul_conj]
    exact expectation_eq_of_labView h (conj_mem_localAlg hK hKB hM t))
    (pointer_eq_of_labView (𝓑 := 𝓑) h : s.2.1 = s'.2.1)

/-- The observer's detector with the projector `P`, run for the time `L` on the
observer's pointer. -/
def localDetector (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ)
    (s : CPN (N + 1) × KTorus × Y) : CPN (N + 1) × KTorus × Y :=
  ((binaryFlow P rampF_periodic contDiff_rampF L (s.1, s.2.1)).1,
    (binaryFlow P rampF_periodic contDiff_rampF L (s.1, s.2.1)).2, s.2.2)

theorem isLocalFor_localDetector {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hP : P ∈ localAlg 𝓑) (L : ℝ) : IsLocalFor (labView (Y := Y) 𝓑) (localDetector P L) := by
  intro s s' h
  have hq : s.2.1 = s'.2.1 := pointer_eq_of_labView h
  have hPe : expectation P s.1 = expectation P s'.1 := expectation_eq_of_labView h hP
  have hKB : ∀ G ∈ 𝓑, coupledMatrix 0 (binaryB P) rampF_periodic s.2.1.2 * G
      = G * coupledMatrix 0 (binaryB P) rampF_periodic s.2.1.2 := fun G hG => by
    simp only [coupledMatrix, binaryB, zero_add, mul_smul_comm, smul_mul_assoc, mul_add,
      add_mul, mul_one, one_mul, hP.2 G hG]
  refine labView_eq_of (fun M hM => ?_) ?_
  · show expectation M (binaryFlow P rampF_periodic contDiff_rampF L (s.1, s.2.1)).1
      = expectation M (binaryFlow P rampF_periodic contDiff_rampF L (s'.1, s'.2.1)).1
    rw [binaryFlow_apply hP.1, binaryFlow_apply hP.1, ← hq, expectation_smul_conj,
      expectation_smul_conj]
    exact expectation_eq_of_labView h (conj_mem_localAlg _ hKB hM L)
  · show (binaryFlow P rampF_periodic contDiff_rampF L (s.1, s.2.1)).2
      = (binaryFlow P rampF_periodic contDiff_rampF L (s'.1, s'.2.1)).2
    rw [binaryFlow_apply hP.1, binaryFlow_apply hP.1, ← hq, hPe]

/-- Any map of the observer's pointer. -/
def localPointerMap (g : KTorus → KTorus) (s : CPN (N + 1) × KTorus × Y) :
    CPN (N + 1) × KTorus × Y := (s.1, g s.2.1, s.2.2)

theorem isLocalFor_localPointerMap (g : KTorus → KTorus) :
    IsLocalFor (labView (Y := Y) 𝓑) (localPointerMap g) := fun _ _ h =>
  labView_eq_of (fun _ hM => expectation_eq_of_labView h hM)
    (congrArg g (pointer_eq_of_labView (𝓑 := 𝓑) h))

/-! ### The records -/

/-- ★★★ **A detector on the other side leaves the observer's record where it was.** -/
theorem local_instrument_preserves_remote_records
    {PB PA : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hPB : PB.IsHermitian) (hPBB : PB ∈ 𝓑)
    (hPA : PA ∈ localAlg 𝓑) (t L : ℝ) (get : Y → KTorus) (put : Y → KTorus → Y)
    (s : CPN (N + 1) × KTorus × Y) :
    (localDetector PA L (remoteDetector PB t get put s)).2.1 = (localDetector PA L s).2.1 :=
  pointer_eq_of_labView (𝓑 := 𝓑)
    (isLocalFor_localDetector hPA L _ _ (isRemoteFor_remoteDetector hPB hPBB t get put s))

/-- ★★★ **Any number of stages: the observer's pointer is at the same point after every
stage**, for one sequence of local maps and any two sequences of remote maps. -/
theorem lab_protocol_pointer_eq {D F F' : ℕ → CPN (N + 1) × KTorus × Y → CPN (N + 1) × KTorus × Y}
    (hD : ∀ k, IsLocalFor (labView 𝓑) (D k)) (hF : ∀ k, IsRemoteFor (labView 𝓑) (F k))
    (hF' : ∀ k, IsRemoteFor (labView 𝓑) (F' k)) (n : ℕ) (s : CPN (N + 1) × KTorus × Y) :
    (runProtocol D F n s).2.1 = (runProtocol D F' n s).2.1 :=
  pointer_eq_of_labView (adaptive_protocol_view_eq hD hF hF' n s)

end Lab

/-! ### The carrier of two factors -/

section Pair

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {N : ℕ}

/-- ★★ For a carrier of two factors and the other side's matrices `1 ⊗ G`, every Hermitian
`M ⊗ 1` is the observer's. -/
theorem kron_left_mem_localAlg (e : α × β ≃ Fin (N + 1)) {M : Matrix α α ℂ}
    (hM : M.IsHermitian) :
    Matrix.reindex e e (M ⊗ₖ (1 : Matrix β β ℂ))
      ∈ localAlg {G' | ∃ G : Matrix β β ℂ,
          G' = Matrix.reindex e e ((1 : Matrix α α ℂ) ⊗ₖ G)} := by
  refine ⟨?_, ?_⟩
  · refine Matrix.IsHermitian.reindex ?_ e
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hM.eq,
      Matrix.conjTranspose_one]
  · rintro G' ⟨G, rfl⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul]

end Pair

end CSD.RecordLayer

end
