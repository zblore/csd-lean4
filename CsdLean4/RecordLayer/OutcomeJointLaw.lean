/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FreshPointer

/-!
# RecordLayer/OutcomeJointLaw: the joint law of two outcomes

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the joint law. BACKLOG #445.

Two runs on the chain of `RegisterFromRecord.lean`, starting at
`(√(1−p)|0⟩ + √p|1⟩) ⊗ |1⟩ ⊗ |0⟩`. The first run must be outside its corridor, so that the second
run is calibrated. The second outcome is read from the second run's detector (`Yes = (3L, 4L]`,
`No = (2L, 3L]`). Write `V = L / 32` for the volume of the ready pairs.

**With a new pointer for the second run** the volume is counted over pairs of pointer pairs:

| first, second | volume                          |
|---------------|---------------------------------|
| `Yes`, `Yes`  | `(Lp − ε)/32 · p V`             |
| `Yes`, `No`   | `(Lp − ε)/32 · (1 − p) V`       |
| `No`, `Yes`   | `(L(1−p) − ε)/32 · p V`         |
| `No`, `No`    | `(L(1−p) − ε)/32 · (1 − p) V`   |

The law is a product. The first factor is the first run's weight less the corridor's share `ε`.

**With the reset pointer of `PointerReset.lean`** the volume is counted over one pointer pair:

| first, second | `p ≥ 1/2`           | `p ≤ 1/2`       |
|---------------|---------------------|-----------------|
| `Yes`, `Yes`  | `L(2p − 1)/32`      | `0`             |
| `No`, `Yes`   | `(L(1−p) − ε)/32`   | `(Lp − ε)/32`   |

In both columns the second `Yes` has total volume `(Lp − ε)/32`, as with a new pointer. The
joint law is not a product: for `p ≥ 1/2` the fraction of `Yes, Yes` is `2p − 1` in place of
`p²` (at `ε → 0`), the least that two events of weight `p` can share.

## Main results

* `binaryYesOutSet`, `binaryNoOutSet`, `volume_binaryYesOutSet`, `volume_binaryNoOutSet` — one
  run outside its corridor: `Yes` has volume `(L⟨P⟩ − ε)/32`, `No` has `(L(1−⟨P⟩) − ε)/32`.
* `jointSet`, `volume_jointSet`, `volume_jointSet_yes`, `volume_jointSet_no` — two runs with a
  new pointer, on any carrier: if the second weight is the same on every first branch point,
  the joint volume is the product.
* ★★★ `joint_law_new_pointer` — the first table.
* `yes_after_yes_iff_of_pointerReset`, `yes_after_no_iff_of_pointerReset` — with the reset
  pointer, the second outcome as a condition on the first pointer.
* ★★★ `joint_law_reset_pointer`, `joint_law_reset_pointer_of_le_half` — the second table.

## Exact scope

* Two runs only. The joint law of `n` runs with new pointers, and the volume of the lists of
  `n` pointer pairs with every run outside its corridor, are not computed here.
* The first run is restricted to outside its corridor. The second run is not: its outcome is
  the detector's region without a margin. Nothing is claimed for a first pointer in the corridor.
* The hypotheses `ε ≤ L p` and `ε ≤ L (1 − p)` say that the corridor fits inside each branch.
* The table for the reset pointer is for the reset of `PointerReset.lean` (the detector's flow
  run backwards). It is not a statement about every reset.
* Volumes are Haar volumes of pointer pairs at the fixed starting carrier. The carrier is not
  averaged.
* The detector's calibration (UA-24) is assumed throughout. The weight is not derived.

## References

`RecordLayer/RegisterFromRecord.lean` (`register_from_record_yes`, `register_from_record_no`);
`RecordLayer/PointerReset.lean` (`pointerReset_yes`, `pointerReset_no`,
`threeQubit_not_yes_after_yes`, `threeQubit_yes_after_no`);
`RecordLayer/BinaryPreparationGap.lean` (`binaryYesSet`, `binaryYesSet_eq`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`volume_binaryYes`, `volume_binaryNo`,
`rep_binaryFlow`); `specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section General

variable {N : ℕ} {P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-! ### One run outside its corridor -/

/-- The ready pointer pairs that the detector leaves in `(3L + ε, 4L]`: `Yes`, outside the
corridor. -/
def binaryYesOutSet (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ) (x : CPN (N + 1)) :
    Set KTorus :=
  {q | q ∈ binaryReady L
    ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 ∈ Ioc (3 * L + ε) (4 * L)}

/-- The ready pointer pairs that the detector leaves in `(2L, 3L − ε]`: `No`, outside the
corridor. -/
def binaryNoOutSet (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ) (x : CPN (N + 1)) :
    Set KTorus :=
  {q | q ∈ binaryReady L
    ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 ∈ Ioc (2 * L) (3 * L - ε)}

/-- The ready pointer pairs on which the detector says `No` for the carrier `x`. -/
def binaryNoSet (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) (x : CPN (N + 1)) :
    Set KTorus :=
  {q | q ∈ binaryReady L
    ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 ∈ Ioc (2 * L) (3 * L)}

theorem binaryNoSet_eq (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 4) (x : CPN (N + 1)) :
    binaryNoSet P L x = {q | q ∈ binaryReady L ∧ rep q.1 ≤ L * (1 - expectation P x)} := by
  ext q
  exact and_congr_right fun hq =>
    binaryFlow_mem_no_iff hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL x hq

theorem binaryYesOutSet_eq (hP : P.IsHermitian) (hPP : P * P = P) {L ε : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 4) (hε : 0 ≤ ε) (x : CPN (N + 1)) :
    binaryYesOutSet P L ε x
      = (rep ⁻¹' Ioc (L * (1 - expectation P x) + ε) L) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)) := by
  have h1 := expectation_le_one_of_idempotent hP hPP x
  have hL1 := mul_le_mul_of_nonneg_left h1 hL0.le
  ext q
  constructor
  · rintro ⟨hq, h⟩
    rw [rep_binaryFlow hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL x hq] at h
    exact ⟨⟨by linarith [h.1], hq.1.2⟩, hq.2⟩
  · rintro ⟨ha, hb⟩
    have hq : q ∈ binaryReady L := ⟨⟨by linarith [ha.1], ha.2⟩, hb⟩
    refine ⟨hq, ?_⟩
    rw [rep_binaryFlow hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL x hq]
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

theorem binaryNoOutSet_eq (hP : P.IsHermitian) (hPP : P * P = P) {L ε : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 4) (hε : 0 ≤ ε) (x : CPN (N + 1)) :
    binaryNoOutSet P L ε x
      = (rep ⁻¹' Ioc 0 (L * (1 - expectation P x) - ε)) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)) := by
  have h0 := expectation_nonneg_of_idempotent hP hPP x
  have hL0' := mul_nonneg hL0.le h0
  ext q
  constructor
  · rintro ⟨hq, h⟩
    rw [rep_binaryFlow hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL x hq] at h
    exact ⟨⟨hq.1.1, by linarith [h.2]⟩, hq.2⟩
  · rintro ⟨ha, hb⟩
    have hq : q ∈ binaryReady L := ⟨⟨ha.1, by linarith [ha.2]⟩, hb⟩
    refine ⟨hq, ?_⟩
    rw [rep_binaryFlow hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL x hq]
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

/-- `Yes` outside the corridor has volume `(L ⟨P⟩ − ε) / 32`. -/
theorem volume_binaryYesOutSet (hP : P.IsHermitian) (hPP : P * P = P) {L ε : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 4) (hε : 0 ≤ ε) (x : CPN (N + 1)) (hεe : ε ≤ L * expectation P x) :
    volume (binaryYesOutSet P L ε x) = ENNReal.ofReal ((L * expectation P x - ε) / 32) := by
  have h1 := expectation_le_one_of_idempotent hP hPP x
  have hL1 := mul_le_mul_of_nonneg_left h1 hL0.le
  rw [binaryYesOutSet_eq hP hPP hL0 hL hε x, Measure.volume_eq_prod, Measure.prod_prod,
    volume_repPreimage (by linarith) (by linarith) (by linarith),
    volume_repPreimage le_rfl (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-- `No` outside the corridor has volume `(L (1 − ⟨P⟩) − ε) / 32`. -/
theorem volume_binaryNoOutSet (hP : P.IsHermitian) (hPP : P * P = P) {L ε : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 4) (hε : 0 ≤ ε) (x : CPN (N + 1))
    (hεe : ε ≤ L * (1 - expectation P x)) :
    volume (binaryNoOutSet P L ε x)
      = ENNReal.ofReal ((L * (1 - expectation P x) - ε) / 32) := by
  have h0 := expectation_nonneg_of_idempotent hP hPP x
  have hL0' := mul_nonneg hL0.le h0
  rw [binaryNoOutSet_eq hP hPP hL0 hL hε x, Measure.volume_eq_prod, Measure.prod_prod,
    volume_repPreimage le_rfl (by linarith) (by linarith),
    volume_repPreimage le_rfl (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-! ### Two runs with a new pointer -/

/-- The pairs of pointer pairs with the first in `A` and the second in the set `B` that the
first one fixes. -/
def jointSet (A : Set KTorus) (B : KTorus → Set KTorus) : Set (KTorus × KTorus) :=
  {z | z.1 ∈ A ∧ z.2 ∈ B z.1}

/-- If the second set is the same for every first point, the joint volume is a product. -/
theorem volume_jointSet {A : Set KTorus} {B : KTorus → Set KTorus} {c : ℝ≥0∞}
    (hB : ∀ q ∈ A, ∀ q' ∈ A, B q = B q') (hc : ∀ q ∈ A, volume (B q) = c) :
    volume (jointSet A B) = volume A * c := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · have h : jointSet ∅ B = ∅ := by
      ext z
      simp [jointSet]
    rw [h]
    simp
  · have h : jointSet A B = A ×ˢ B q₀ := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        rw [hB _ h1 _ hq₀] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [hB _ h1 _ hq₀]
        exact h2
    rw [h, Measure.volume_eq_prod, Measure.prod_prod, hc q₀ hq₀]

variable {P₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- Second outcome `Yes` with a new pointer: if the second weight is `c` on every first branch
point, the joint volume is `vol(A) · c · vol(ready)`. -/
theorem volume_jointSet_yes (hP₂ : P₂.IsHermitian) (hPP₂ : P₂ * P₂ = P₂) {L : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 4) {A : Set KTorus} {F : KTorus → CPN (N + 1)} {c : ℝ}
    (he : ∀ q ∈ A, expectation P₂ (F q) = c) :
    volume (jointSet A fun q => binaryYesSet P₂ L (F q))
      = volume A * (ENNReal.ofReal c * volume (binaryReady L)) := by
  refine volume_jointSet (fun q hq q' hq' => ?_) (fun q hq => ?_)
  · rw [binaryYesSet_eq hP₂ hPP₂ hL0 hL, binaryYesSet_eq hP₂ hPP₂ hL0 hL, he q hq, he q' hq']
  · have h := volume_binaryYes hP₂ hPP₂ rampF_periodic contDiff_rampF rampF_hramp hL0 hL (F q)
    rw [he q hq] at h
    exact h

/-- Second outcome `No` with a new pointer. -/
theorem volume_jointSet_no (hP₂ : P₂.IsHermitian) (hPP₂ : P₂ * P₂ = P₂) {L : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 4) {A : Set KTorus} {F : KTorus → CPN (N + 1)} {c : ℝ}
    (he : ∀ q ∈ A, expectation P₂ (F q) = c) :
    volume (jointSet A fun q => binaryNoSet P₂ L (F q))
      = volume A * (ENNReal.ofReal (1 - c) * volume (binaryReady L)) := by
  refine volume_jointSet (fun q hq q' hq' => ?_) (fun q hq => ?_)
  · rw [binaryNoSet_eq hP₂ hPP₂ hL0 hL, binaryNoSet_eq hP₂ hPP₂ hL0 hL, he q hq, he q' hq']
  · have h := volume_binaryNo hP₂ hPP₂ rampF_periodic contDiff_rampF rampF_hramp hL0 hL (F q)
    rw [he q hq] at h
    exact h

/-! ### The reset pointer: the second outcome as a condition on the first pointer -/

/-- With the reset pointer after `Yes`, the second outcome is `Yes` exactly when the first
pointer started above `L (1 − p₂) + L (1 − p)`. -/
theorem yes_after_yes_iff_of_pointerReset (hP : P.IsHermitian) (hPP : P * P = P)
    (hSy : Sy.IsHermitian) (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian)
    (hcy : Sy * P * Sy * P = P * (Sy * P * Sy))
    (hP₂ : P₂.IsHermitian) (hPP₂ : P₂ * P₂ = P₂)
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1))
    {q : KTorus} (hq : q ∈ binaryReady L) (h1 : expectation (Sy * P * Sy) x = 1)
    (hyes : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (3 * L + ε) (4 * L)) :
    rep (binaryFlow P₂ rampF_periodic contDiff_rampF L
        (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q)))).2.1 ∈ Ioc (3 * L) (4 * L)
      ↔ L * (1 - expectation P₂ (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).1)
          + L * (1 - expectation P x) < rep q.1 := by
  obtain ⟨hr, hrep, -⟩ := pointerReset_yes hP hPP hSy hSyy hSn hcy hL0 hL hε0 hε x hq h1 hyes
  have key : rep (binaryFlow P₂ rampF_periodic contDiff_rampF L
        (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q)))).2.1 ∈ Ioc (3 * L) (4 * L)
      ↔ L * (1 - expectation P₂ (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).1)
        < rep (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).2.1 :=
    binaryFlow_mem_yes_iff hP₂ hPP₂ rampF_periodic contDiff_rampF rampF_hramp hL0
      (by linarith : L < 1 / 4) (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).1 hr
  rw [hrep] at key
  refine key.trans ?_
  constructor <;> intro h <;> linarith

/-- With the reset pointer after `No`, the second outcome is `Yes` exactly when the first
pointer started above `L (1 − p₂) − L p`. -/
theorem yes_after_no_iff_of_pointerReset (hP : P.IsHermitian) (hPP : P * P = P)
    (hSy : Sy.IsHermitian) (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (hcn : Sn * P * Sn * P = P * (Sn * P * Sn))
    (hP₂ : P₂.IsHermitian) (hPP₂ : P₂ * P₂ = P₂)
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1))
    {q : KTorus} (hq : q ∈ binaryReady L) (h0 : expectation (Sn * P * Sn) x = 0)
    (hno : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (2 * L) (3 * L - ε)) :
    rep (binaryFlow P₂ rampF_periodic contDiff_rampF L
        (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q)))).2.1 ∈ Ioc (3 * L) (4 * L)
      ↔ L * (1 - expectation P₂ (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).1)
          < rep q.1 + L * expectation P x := by
  obtain ⟨hr, hrep, -⟩ := pointerReset_no hP hPP hSy hSn hSnn hcn hL0 hL hε0 hε x hq h0 hno
  have key : rep (binaryFlow P₂ rampF_periodic contDiff_rampF L
        (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q)))).2.1 ∈ Ioc (3 * L) (4 * L)
      ↔ L * (1 - expectation P₂ (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).1)
        < rep (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).2.1 :=
    binaryFlow_mem_yes_iff hP₂ hPP₂ rampF_periodic contDiff_rampF rampF_hramp hL0
      (by linarith : L < 1 / 4) (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).1 hr
  rw [hrep] at key
  exact key

end General

/-! ### The chain: two runs -/

section ThreeQubit

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {L ε : ℝ}

/-- The carrier after the first run of the chain, from the pointer pair `q`. -/
def chainCarrier (L ε : ℝ) (q : KTorus) : CPN (7 + 1) :=
  (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ) L ε
    (regRay hp0 hp1, q)).1

/-- ★★★ **The joint law of two runs with a new pointer is a product.** The first factor is the
first run's weight less the corridor's share. -/
theorem joint_law_new_pointer (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (hεy : ε ≤ L * p) (hεn : ε ≤ L * (1 - p)) :
    volume (jointSet (binaryYesOutSet (bitProj sysYes) L ε (regRay hp0 hp1))
        fun q => binaryYesSet (bitProj regYYes) L (chainCarrier hp0 hp1 L ε q))
      = ENNReal.ofReal ((L * p - ε) / 32) * (ENNReal.ofReal p * volume (binaryReady L))
    ∧ volume (jointSet (binaryYesOutSet (bitProj sysYes) L ε (regRay hp0 hp1))
        fun q => binaryNoSet (bitProj regYYes) L (chainCarrier hp0 hp1 L ε q))
      = ENNReal.ofReal ((L * p - ε) / 32) * (ENNReal.ofReal (1 - p) * volume (binaryReady L))
    ∧ volume (jointSet (binaryNoOutSet (bitProj sysYes) L ε (regRay hp0 hp1))
        fun q => binaryYesSet (bitProj regNYes) L (chainCarrier hp0 hp1 L ε q))
      = ENNReal.ofReal ((L * (1 - p) - ε) / 32) * (ENNReal.ofReal p * volume (binaryReady L))
    ∧ volume (jointSet (binaryNoOutSet (bitProj sysYes) L ε (regRay hp0 hp1))
        fun q => binaryNoSet (bitProj regNYes) L (chainCarrier hp0 hp1 L ε q))
      = ENNReal.ofReal ((L * (1 - p) - ε) / 32)
        * (ENNReal.ofReal (1 - p) * volume (binaryReady L)) := by
  have hL4 : L < 1 / 4 := by linarith
  have hy : volume (binaryYesOutSet (bitProj sysYes) L ε (regRay hp0 hp1))
      = ENNReal.ofReal ((L * p - ε) / 32) := by
    rw [volume_binaryYesOutSet (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL4 hε0.le _
      (by rw [expectation_sysYes_regRay hp0 hp1]; exact hεy), expectation_sysYes_regRay hp0 hp1]
  have hn : volume (binaryNoOutSet (bitProj sysYes) L ε (regRay hp0 hp1))
      = ENNReal.ofReal ((L * (1 - p) - ε) / 32) := by
    rw [volume_binaryNoOutSet (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL4 hε0.le _
      (by rw [expectation_sysYes_regRay hp0 hp1]; exact hεn), expectation_sysYes_regRay hp0 hp1]
  have hey : ∀ q ∈ binaryYesOutSet (bitProj sysYes) L ε (regRay hp0 hp1),
      expectation (bitProj regYYes) (chainCarrier hp0 hp1 L ε q) = p := fun q hq =>
    (register_from_record_yes hp0 hp1 hL hε0 hε q hq.2).1
  have hen : ∀ q ∈ binaryNoOutSet (bitProj sysYes) L ε (regRay hp0 hp1),
      expectation (bitProj regNYes) (chainCarrier hp0 hp1 L ε q) = p := fun q hq =>
    (register_from_record_no hp0 hp1 hL hε0 hε q hq.2).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [volume_jointSet_yes (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL4 hey, hy]
  · rw [volume_jointSet_no (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL4 hey, hy]
  · rw [volume_jointSet_yes (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL4 hen, hn]
  · rw [volume_jointSet_no (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL4 hen, hn]

/-- On the chain, with the reset pointer after `Yes`, the second outcome is `Yes` exactly when
the first pointer started above `2L (1 − p)`. -/
theorem threeQubit_yes_after_yes_iff (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    {q : KTorus} (hq : q ∈ binaryReady L)
    (hyes : rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
      (regRay hp0 hp1, q)).2.1 ∈ Ioc (3 * L + ε) (4 * L)) :
    rep (binaryFlow (bitProj regYYes) rampF_periodic contDiff_rampF L
        (pointerReset (bitProj sysYes) L (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ)
          (swapSN.permMatrix ℂ) L ε (regRay hp0 hp1, q)))).2.1 ∈ Ioc (3 * L) (4 * L)
      ↔ 2 * L * (1 - p) < rep q.1 := by
  refine (yes_after_yes_iff_of_pointerReset (bitProj_isHermitian _) (bitProj_mul_self _)
    (permMatrix_isHermitian swapSY_swapSY) (permMatrix_mul_self swapSY_swapSY)
    (permMatrix_isHermitian swapSN_swapSN)
    (by rw [permMatrix_mul_bitProj_mul swapSY_swapSY swapSY_mem_sysYes]
        exact bitProj_mul_comm _ _)
    (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL hε0 hε _ hq
    (expectation_swapSY_regRay hp0 hp1) hyes).trans ?_
  rw [expectation_pointerReset_of_commute (bitProj_isHermitian _) (bitProj_mul_comm _ _)
    (bitProj_isHermitian _), (register_from_record_yes hp0 hp1 hL hε0 hε q hyes).1,
    expectation_sysYes_regRay hp0 hp1]
  constructor <;> intro h <;> linarith

/-- On the chain, with the reset pointer after `No`, the second outcome is `Yes` exactly when
the first pointer started above `L (1 − 2p)`. -/
theorem threeQubit_yes_after_no_iff (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    {q : KTorus} (hq : q ∈ binaryReady L)
    (hno : rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
      (regRay hp0 hp1, q)).2.1 ∈ Ioc (2 * L) (3 * L - ε)) :
    rep (binaryFlow (bitProj regNYes) rampF_periodic contDiff_rampF L
        (pointerReset (bitProj sysYes) L (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ)
          (swapSN.permMatrix ℂ) L ε (regRay hp0 hp1, q)))).2.1 ∈ Ioc (3 * L) (4 * L)
      ↔ L * (1 - 2 * p) < rep q.1 := by
  refine (yes_after_no_iff_of_pointerReset (bitProj_isHermitian _) (bitProj_mul_self _)
    (permMatrix_isHermitian swapSY_swapSY) (permMatrix_isHermitian swapSN_swapSN)
    (permMatrix_mul_self swapSN_swapSN)
    (by rw [permMatrix_mul_bitProj_mul swapSN_swapSN swapSN_mem_sysYes]
        exact bitProj_mul_comm _ _)
    (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL hε0 hε _ hq
    (expectation_swapSN_regRay hp0 hp1) hno).trans ?_
  rw [expectation_pointerReset_of_commute (bitProj_isHermitian _) (bitProj_mul_comm _ _)
    (bitProj_isHermitian _), (register_from_record_no hp0 hp1 hL hε0 hε q hno).1,
    expectation_sysYes_regRay hp0 hp1]
  constructor <;> intro h <;> linarith

/-- The pointer pairs with first outcome `Yes` outside the corridor and second outcome `Yes`
with the reset pointer. -/
def resetYesYesSet (L ε : ℝ) : Set KTorus :=
  {q | q ∈ binaryYesOutSet (bitProj sysYes) L ε (regRay hp0 hp1)
    ∧ rep (binaryFlow (bitProj regYYes) rampF_periodic contDiff_rampF L
        (pointerReset (bitProj sysYes) L (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ)
          (swapSN.permMatrix ℂ) L ε (regRay hp0 hp1, q)))).2.1 ∈ Ioc (3 * L) (4 * L)}

/-- The pointer pairs with first outcome `No` outside the corridor and second outcome `Yes`
with the reset pointer. -/
def resetNoYesSet (L ε : ℝ) : Set KTorus :=
  {q | q ∈ binaryNoOutSet (bitProj sysYes) L ε (regRay hp0 hp1)
    ∧ rep (binaryFlow (bitProj regNYes) rampF_periodic contDiff_rampF L
        (pointerReset (bitProj sysYes) L (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ)
          (swapSN.permMatrix ℂ) L ε (regRay hp0 hp1, q)))).2.1 ∈ Ioc (3 * L) (4 * L)}

/-- ★★★ **The joint law with the reset pointer, `p ≥ 1/2`.** `Yes, Yes` has volume
`L (2p − 1) / 32` and `No, Yes` has volume `(L (1 − p) − ε) / 32`: every `No` is followed by a
`Yes`. -/
theorem joint_law_reset_pointer (hp : 1 / 2 ≤ p) (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε < L) (hεn : ε ≤ L * (1 - p)) :
    volume (resetYesYesSet hp0 hp1 L ε) = ENNReal.ofReal (L * (2 * p - 1) / 32)
    ∧ volume (resetNoYesSet hp0 hp1 L ε) = ENNReal.ofReal ((L * (1 - p) - ε) / 32) := by
  have hL4 : L < 1 / 4 := by linarith
  have hLp : L * (1 / 2) ≤ L * p := mul_le_mul_of_nonneg_left hp hL0.le
  have hLp1 : L * p ≤ L * 1 := mul_le_mul_of_nonneg_left hp1 hL0.le
  have hH := bitProj_isHermitian (N := 7) sysYes
  have hI := bitProj_mul_self (N := 7) sysYes
  constructor
  · have hset : resetYesYesSet hp0 hp1 L ε
        = (rep ⁻¹' Ioc (2 * L * (1 - p)) L) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)) := by
      ext q
      constructor
      · rintro ⟨⟨hq, hy⟩, h2⟩
        exact ⟨⟨(threeQubit_yes_after_yes_iff hp0 hp1 hL0 hL hε0 hε hq hy).1 h2, hq.1.2⟩, hq.2⟩
      · rintro ⟨ha, hb⟩
        have hq : q ∈ binaryReady L := ⟨⟨by linarith [ha.1], ha.2⟩, hb⟩
        have hy : rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
            (regRay hp0 hp1, q)).2.1 ∈ Ioc (3 * L + ε) (4 * L) := by
          rw [rep_binaryFlow hH hI rampF_periodic contDiff_rampF rampF_hramp hL0 hL4 _ hq,
            expectation_sysYes_regRay hp0 hp1]
          exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
        exact ⟨⟨hq, hy⟩, (threeQubit_yes_after_yes_iff hp0 hp1 hL0 hL hε0 hε hq hy).2 ha.1⟩
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod,
      volume_repPreimage (by linarith) (by linarith) (by linarith),
      volume_repPreimage le_rfl (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  · have hset : resetNoYesSet hp0 hp1 L ε
        = binaryNoOutSet (bitProj sysYes) L ε (regRay hp0 hp1) := by
      ext q
      constructor
      · rintro ⟨h, -⟩
        exact h
      · rintro ⟨hq, hno⟩
        exact ⟨⟨hq, hno⟩, threeQubit_yes_after_no hp0 hp1 hp hL0 hL hε0 hε hq hno⟩
    rw [hset, volume_binaryNoOutSet hH hI hL0 hL4 hε0.le _
      (by rw [expectation_sysYes_regRay hp0 hp1]; exact hεn), expectation_sysYes_regRay hp0 hp1]

/-- ★★★ **The joint law with the reset pointer, `p ≤ 1/2`.** `Yes, Yes` has volume `0` and
`No, Yes` has volume `(L p − ε) / 32`. -/
theorem joint_law_reset_pointer_of_le_half (hp : p ≤ 1 / 2) (hL0 : 0 < L) (hL : L < 1 / 8)
    (hε0 : 0 < ε) (hε : ε < L) (hεy : ε ≤ L * p) :
    volume (resetYesYesSet hp0 hp1 L ε) = 0
    ∧ volume (resetNoYesSet hp0 hp1 L ε) = ENNReal.ofReal ((L * p - ε) / 32) := by
  have hL4 : L < 1 / 4 := by linarith
  have hLp : L * p ≤ L * (1 / 2) := mul_le_mul_of_nonneg_left hp hL0.le
  have hLp0 : 0 ≤ L * p := mul_nonneg hL0.le hp0
  have hH := bitProj_isHermitian (N := 7) sysYes
  have hI := bitProj_mul_self (N := 7) sysYes
  constructor
  · have hset : resetYesYesSet hp0 hp1 L ε = ∅ := by
      ext q
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨⟨hq, hy⟩, h2⟩
      exact threeQubit_not_yes_after_yes hp0 hp1 hp hL0 hL hε0 hε hq hy h2
    rw [hset, measure_empty]
  · have hset : resetNoYesSet hp0 hp1 L ε
        = (rep ⁻¹' Ioc (L * (1 - 2 * p)) (L * (1 - p) - ε))
          ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)) := by
      ext q
      constructor
      · rintro ⟨⟨hq, hno⟩, h2⟩
        have h3 := hno
        rw [rep_binaryFlow hH hI rampF_periodic contDiff_rampF rampF_hramp hL0 hL4 _ hq,
          expectation_sysYes_regRay hp0 hp1] at h3
        exact ⟨⟨(threeQubit_yes_after_no_iff hp0 hp1 hL0 hL hε0 hε hq hno).1 h2,
          by linarith [h3.2]⟩, hq.2⟩
      · rintro ⟨ha, hb⟩
        have hq : q ∈ binaryReady L := ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, hb⟩
        have hno : rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
            (regRay hp0 hp1, q)).2.1 ∈ Ioc (2 * L) (3 * L - ε) := by
          rw [rep_binaryFlow hH hI rampF_periodic contDiff_rampF rampF_hramp hL0 hL4 _ hq,
            expectation_sysYes_regRay hp0 hp1]
          exact ⟨by linarith [hq.1.1], by linarith [ha.2]⟩
        exact ⟨⟨hq, hno⟩, (threeQubit_yes_after_no_iff hp0 hp1 hL0 hL hε0 hε hq hno).2 ha.1⟩
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod,
      volume_repPreimage (by linarith) (by linarith) (by linarith),
      volume_repPreimage le_rfl (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring

end ThreeQubit

end CSD.RecordLayer

end
