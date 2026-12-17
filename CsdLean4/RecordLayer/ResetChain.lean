/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.PointerReset
public import CsdLean4.RecordLayer.ChainHistories

/-!
# RecordLayer/ResetChain: the joint law of `n` runs with the reset pointer

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the reset. BACKLOG #445.

`ChainHistories.lean` gives the joint law of `n` runs when each run has a new pointer: a
product. `PointerReset.lean` builds a reset that reads the record and shows that the reset
pointer still holds it. Here the one pointer is reset after every run and used again, and the
joint law of `n` runs is computed.

**One run and its reset turn the pointer.** On a calibrated carrier whose measured factor holds
the weight `p`, a run outside its corridor followed by the reset leaves the carrier calibrated,
leaves the pointer's second angle where it was, and moves the first angle `θ₁ ∈ (0, L]` to

  `θ₁ + L p − L` after `Yes`,  `θ₁ + L p` after `No`

(`resetRun_spec`). That is the turn by `L p` of the circle of length `L`, and the outcome is
`Yes` exactly when the turn wraps.

**The joint law.** So the outcomes of `n` runs are fixed by the first angle alone: the history
`b` is realised exactly when the first angle lies in the set `resetAngles n b`, which is cut
out by `n` intervals (`resetHistory_iff`), and its volume is the length of that set over `32`
(`volume_resetHistory`). It is not a product: two `Yes` in a row have volume
`(L (2p − 1) − ε) / 32`, which is `0` for `p ≤ 1/2` (`volume_resetHistory_yes_yes`).

**The count of `Yes` is within `1` of `n p`, for every start.** After `n` runs the angle is
`θ₁ + n L p − L · #Yes`, still in `(0, L]` (`resetAngles_final`). Hence
`|#Yes − n p| < 1` for every realised history (`resetHistory_yesCount`): with the reset pointer
the relative frequency of `Yes` is the weight to within `1/n`, without exception and without
fluctuation.

**How many starts.** At least the fraction `1 − 2 n ε / L` of the ready pointers have all `n`
runs outside their corridors (`volume_resetOutside_ge`).

## Main results

* `resetRun`, ★★ `resetRun_spec`.
* `resetHistory`, `resetAngles`, `measurableSet_resetAngles`, `resetAngles_subset`,
  ★★★ `resetHistory_iff`.
* `yesCount`, `resetAngles_final`, ★★★ `resetHistory_yesCount`.
* ★★★ `volume_resetHistory`, ★★ `volume_resetHistory_yes_yes`.
* `goodAngles`, `mem_goodAngles_iff`, ★★ `volume_goodAngles_ge`,
  ★★★ `volume_resetOutside_ge`.
* `threeQubit_resetHistory_yesCount`.

## Exact scope

* **Every run outside its corridor.** A history counts only if each run's first pointer is
  outside the corridor; the histories with a run in its corridor are not described.
* **The carrier is calibrated at the start**: the measured factor holds `p`, the register of
  `1` holds `1`, the register of `0` holds `0`. The reset of `PointerReset.lean` needs this.
* **The count statement is about realised histories.** Their volume is bounded below: at least
  `(L − 2 n ε) / 32` of the `L / 32` of ready pointers have all `n` runs outside their
  corridors (`volume_resetOutside_ge`), because in the turned angle each run removes at most
  the two ends of the circle. The bound is empty for `n ≥ L / (2ε)`. The exact volume, and
  whether any start survives for larger `n`, depend on the arithmetic of `p` and are not
  computed.
* **The weight is the detector's.** The turn `L p` comes from the detector's calibration
  (UA-24), which is assumed. The weight is not derived.
* The joint law is given as the length of a set cut out by `n` intervals. Its value is computed
  for two `Yes` only.
* The same joint law holds with no reset at all, when each run is turned to where the pointer
  sits: `RecordLayer/ReusedPointer.lean`.
* Three qubits, `N = 7`.

## References

`RecordLayer/PointerReset.lean` (`pointerReset`, `pointerReset_snd`,
`expectation_pointerReset_of_commute`); `RecordLayer/ChainHistories.lean` (`branchSet`,
`chainBranch`, `chainBranch_eq`, `volume_chainHistory`); `RecordLayer/FirstLink.lean`
(`ChainHolds`, `chainHolds_chainStep`); `RecordLayer/RegisterChain.lean` (`chainStep`,
`chainPointer`); `RecordLayer/CircleFibre.lean` (`volume_rep_preimage`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section Reset

variable {p L ε : ℝ}

/-! ### One run and its reset -/

/-- **One run and its reset**: the protocol with the roles of `s`, then the detector's flow run
backwards for the time `L`. The result is the next state of the chain and the reset pointer. -/
def resetRun (L ε : ℝ) (s : ChainState) (q : KTorus) : ChainState × KTorus :=
  (((chainStep L ε s q).1,
      (pointerReset (bitProj (factorYes (s.1 0))) L
        (repeatProtocol (bitProj (factorYes (s.1 0)))
          ((factorSwap (s.1 0) (s.1 1)).permMatrix ℂ)
          ((factorSwap (s.1 0) (s.1 2)).permMatrix ℂ) L ε (s.2, q))).1),
    (pointerReset (bitProj (factorYes (s.1 0))) L
      (repeatProtocol (bitProj (factorYes (s.1 0)))
        ((factorSwap (s.1 0) (s.1 1)).permMatrix ℂ)
        ((factorSwap (s.1 0) (s.1 2)).permMatrix ℂ) L ε (s.2, q))).2)

/-- ★★ **One run and its reset turn the pointer by `L p`.** On a calibrated carrier, from a
pointer in the branch set of the outcome `b`: the next state is calibrated, the pointer's second
angle is unchanged, and its first angle is `θ₁ + L p − L` after `Yes` and `θ₁ + L p` after
`No`. -/
theorem resetRun_spec (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (s : ChainState) (h : ChainHolds ![p, 1, 0] s) {q : KTorus} {b : Bool}
    (hq : q ∈ chainBranch L ε s b) :
    ChainHolds ![p, 1, 0] (resetRun L ε s q).1
      ∧ (resetRun L ε s q).2.2 = q.2
      ∧ rep (resetRun L ε s q).2.1 = rep q.1 + L * p - cond b L 0 := by
  have hP := bitProj_isHermitian (N := 7) (factorYes (s.1 0))
  have hPP := bitProj_mul_self (N := 7) (factorYes (s.1 0))
  have hSy := permMatrix_isHermitian (factorSwap_factorSwap (s.1 0) (s.1 1))
  have hSyy := permMatrix_mul_self (factorSwap_factorSwap (s.1 0) (s.1 1))
  have hSn := permMatrix_isHermitian (factorSwap_factorSwap (s.1 0) (s.1 2))
  have hSnn := permMatrix_mul_self (factorSwap_factorSwap (s.1 0) (s.1 2))
  have hw0 : expectation (bitProj (factorYes (s.1 0))) s.2 = p := h.1
  have hw1 : expectation (bitProj (factorYes (s.1 1))) s.2 = 1 := h.2.1
  have hw2 : expectation (bitProj (factorYes (s.1 2))) s.2 = 0 := h.2.2
  have hstep := chainHolds_chainStep hL hε0 hε s q h (chainPointer_of_mem_chainBranch hq)
  have hcal : ChainHolds ![p, 1, 0] (resetRun L ε s q).1 := by
    obtain ⟨c0, c1, c2⟩ := hstep
    refine ⟨?_, ?_, ?_⟩
    · exact (expectation_pointerReset_of_commute (bitProj_isHermitian _)
        (bitProj_mul_comm _ _) hP L _).trans c0
    · exact (expectation_pointerReset_of_commute (bitProj_isHermitian _)
        (bitProj_mul_comm _ _) hP L _).trans c1
    · exact (expectation_pointerReset_of_commute (bitProj_isHermitian _)
        (bitProj_mul_comm _ _) hP L _).trans c2
  refine ⟨hcal, ?_⟩
  cases b
  · have hq' : q ∈ binaryNoOutSet (bitProj (factorYes (s.1 0))) L ε s.2 := hq
    obtain ⟨hready, hno⟩ := hq'
    have hSPS : (factorSwap (s.1 0) (s.1 2)).permMatrix ℂ * bitProj (factorYes (s.1 0))
        * (factorSwap (s.1 0) (s.1 2)).permMatrix ℂ = bitProj (factorYes (s.1 2)) :=
      permMatrix_mul_bitProj_mul (factorSwap_factorSwap _ _) (factorSwap_mem_factorYes _ _)
    have he : expectation (bitProj (factorYes (s.1 0)))
        (repeatProtocol (bitProj (factorYes (s.1 0)))
          ((factorSwap (s.1 0) (s.1 1)).permMatrix ℂ)
          ((factorSwap (s.1 0) (s.1 2)).permMatrix ℂ) L ε (s.2, q)).1 = 0 := by
      rw [expectation_repeatProtocol_no_of_commute hP hP hSy hSn hSnn
        (by rw [hSPS]; exact bitProj_mul_comm _ _) hL hε0 hε s.2 q hno, hSPS, hw2]
    obtain ⟨hrep, h2⟩ := pointerReset_snd hP hPP hL0 (by linarith : L < 1 / 4) s.2 hready
      (repeatProtocol_snd hSy hSn hL hε0 hε s.2 q (Or.inr hno)) he
      (by linarith [hno.1]) (by linarith [hno.2])
    refine ⟨h2, ?_⟩
    show rep (pointerReset (bitProj (factorYes (s.1 0))) L _).2.1 = rep q.1 + L * p - 0
    rw [hrep, hw0]
    ring
  · have hq' : q ∈ binaryYesOutSet (bitProj (factorYes (s.1 0))) L ε s.2 := hq
    obtain ⟨hready, hyes⟩ := hq'
    have hSPS : (factorSwap (s.1 0) (s.1 1)).permMatrix ℂ * bitProj (factorYes (s.1 0))
        * (factorSwap (s.1 0) (s.1 1)).permMatrix ℂ = bitProj (factorYes (s.1 1)) :=
      permMatrix_mul_bitProj_mul (factorSwap_factorSwap _ _) (factorSwap_mem_factorYes _ _)
    have he : expectation (bitProj (factorYes (s.1 0)))
        (repeatProtocol (bitProj (factorYes (s.1 0)))
          ((factorSwap (s.1 0) (s.1 1)).permMatrix ℂ)
          ((factorSwap (s.1 0) (s.1 2)).permMatrix ℂ) L ε (s.2, q)).1 = 1 := by
      rw [expectation_repeatProtocol_yes_of_commute hP hP hSy hSyy hSn
        (by rw [hSPS]; exact bitProj_mul_comm _ _) hL hε0 hε s.2 q hyes, hSPS, hw1]
    obtain ⟨hrep, h2⟩ := pointerReset_snd hP hPP hL0 (by linarith : L < 1 / 4) s.2 hready
      (repeatProtocol_snd hSy hSn hL hε0 hε s.2 q (Or.inl hyes)) he
      (by linarith [hyes.1]) (by linarith [hyes.2])
    refine ⟨h2, ?_⟩
    show rep (pointerReset (bitProj (factorYes (s.1 0))) L _).2.1 = rep q.1 + L * p - L
    rw [hrep, hw0]
    ring

/-! ### The histories with the reset pointer -/

/-- **A realised history with the reset pointer**: from the state `s` and the pointer `q`, the
outcomes are `b`, each run outside its corridor, the one pointer reset after every run. -/
def resetHistory (L ε : ℝ) : (n : ℕ) → ChainState → KTorus → (Fin n → Bool) → Prop
  | 0, _, _, _ => True
  | n + 1, s, q, b => q ∈ chainBranch L ε s (b 0)
      ∧ resetHistory L ε n (resetRun L ε s q).1 (resetRun L ε s q).2 (Fin.tail b)

/-- **The first angles that realise the outcomes `b`** when the measured weight is `p`: the
angle is in the interval of the first outcome, and the turned angle realises the rest. -/
def resetAngles (L ε p : ℝ) : (n : ℕ) → (Fin n → Bool) → Set ℝ
  | 0, _ => Set.univ
  | n + 1, b => {θ | θ ∈ cond (b 0) (Ioc (L * (1 - p) + ε) L) (Ioc 0 (L * (1 - p) - ε))
      ∧ θ + L * p - cond (b 0) L 0 ∈ resetAngles L ε p n (Fin.tail b)}

theorem measurableSet_resetAngles (L ε p : ℝ) :
    ∀ (n : ℕ) (b : Fin n → Bool), MeasurableSet (resetAngles L ε p n b)
  | 0, _ => MeasurableSet.univ
  | n + 1, b => by
    have h1 : MeasurableSet (cond (b 0) (Ioc (L * (1 - p) + ε) L) (Ioc 0 (L * (1 - p) - ε))) := by
      cases b 0 <;> exact measurableSet_Ioc
    have h2 : Measurable fun θ : ℝ => θ + L * p - cond (b 0) L 0 :=
      (measurable_id.add_const _).sub_const _
    exact h1.inter (h2 (measurableSet_resetAngles L ε p n (Fin.tail b)))

/-- The angles that realise at least one outcome are ready: in `(0, L]`. -/
theorem resetAngles_subset (hL0 : 0 < L) (hε0 : 0 < ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (b : Fin (n + 1) → Bool) : resetAngles L ε p (n + 1) b ⊆ Ioc 0 L := by
  rintro θ ⟨hθ, -⟩
  have h1 : 0 ≤ L * (1 - p) := mul_nonneg hL0.le (sub_nonneg.2 hp1)
  have h2 : L * (1 - p) ≤ L := by nlinarith
  cases hb : b 0 <;> rw [hb] at hθ
  · exact ⟨hθ.1, by linarith [hθ.2]⟩
  · exact ⟨by linarith [hθ.1], hθ.2⟩

/-- ★★★ **The outcomes with the reset pointer are fixed by the first angle.** On a calibrated
carrier with measured weight `p`, the pointer `q` realises the outcomes `b` exactly when its
first angle is in `resetAngles n b` and, if there is a run, its second angle is ready. -/
theorem resetHistory_iff (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) :
    ∀ (n : ℕ) (s : ChainState) (q : KTorus) (b : Fin n → Bool), ChainHolds ![p, 1, 0] s →
      (resetHistory L ε n s q b
        ↔ rep q.1 ∈ resetAngles L ε p n b ∧ (0 < n → rep q.2 ∈ Ioc (0 : ℝ) (1 / 32)))
  | 0, _, _, _, _ => ⟨fun _ => ⟨trivial, fun h => absurd h (lt_irrefl 0)⟩, fun _ => trivial⟩
  | n + 1, s, q, b, h => by
    have hbr : q ∈ chainBranch L ε s (b 0)
        ↔ rep q.1 ∈ cond (b 0) (Ioc (L * (1 - p) + ε) L) (Ioc 0 (L * (1 - p) - ε))
          ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32) := by
      rw [chainBranch_eq hL0 (by linarith) hε0.le s h (b 0)]
      show q ∈ branchSet L ε p (b 0) ↔ _
      cases b 0 <;> exact Iff.rfl
    show (q ∈ chainBranch L ε s (b 0)
        ∧ resetHistory L ε n (resetRun L ε s q).1 (resetRun L ε s q).2 (Fin.tail b))
      ↔ (rep q.1 ∈ cond (b 0) (Ioc (L * (1 - p) + ε) L) (Ioc 0 (L * (1 - p) - ε))
          ∧ rep q.1 + L * p - cond (b 0) L 0 ∈ resetAngles L ε p n (Fin.tail b))
        ∧ (0 < n + 1 → rep q.2 ∈ Ioc (0 : ℝ) (1 / 32))
    constructor
    · rintro ⟨hq, hrest⟩
      obtain ⟨hcal, h2, h1⟩ := resetRun_spec hL0 hL hε0 hε s h hq
      have ih := (resetHistory_iff hL0 hL hε0 hε n _ _ (Fin.tail b) hcal).1 hrest
      rw [h1] at ih
      exact ⟨⟨(hbr.1 hq).1, ih.1⟩, fun _ => (hbr.1 hq).2⟩
    · rintro ⟨⟨hθ, hrest⟩, hθ2⟩
      have hq : q ∈ chainBranch L ε s (b 0) := hbr.2 ⟨hθ, hθ2 (Nat.succ_pos n)⟩
      obtain ⟨hcal, h2, h1⟩ := resetRun_spec hL0 hL hε0 hε s h hq
      refine ⟨hq, (resetHistory_iff hL0 hL hε0 hε n _ _ (Fin.tail b) hcal).2 ⟨?_, fun _ => ?_⟩⟩
      · rw [h1]
        exact hrest
      · rw [h2]
        exact hθ2 (Nat.succ_pos n)

/-! ### The count of `Yes` -/

/-- The number of `Yes` among the outcomes `b`. -/
def yesCount {n : ℕ} (b : Fin n → Bool) : ℝ := ∑ i, cond (b i) (1 : ℝ) 0

theorem yesCount_succ {n : ℕ} (b : Fin (n + 1) → Bool) :
    yesCount b = cond (b 0) (1 : ℝ) 0 + yesCount (Fin.tail b) :=
  Fin.sum_univ_succ _

/-- **After `n` runs the angle is `θ + n L p − L · #Yes`, and it is still ready.** -/
theorem resetAngles_final (hL0 : 0 < L) (hε0 : 0 < ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (n : ℕ) (b : Fin n → Bool) (θ : ℝ), θ ∈ Ioc 0 L → θ ∈ resetAngles L ε p n b →
      θ + n * (L * p) - L * yesCount b ∈ Ioc 0 L
  | 0, _, θ, hθ, _ => by
    simpa [yesCount] using hθ
  | n + 1, b, θ, _, ⟨hθ, hrest⟩ => by
    have h1 : 0 ≤ L * (1 - p) := mul_nonneg hL0.le (sub_nonneg.2 hp1)
    have h2 : 0 ≤ L * p := mul_nonneg hL0.le hp0
    have h3 : L * p ≤ L := by nlinarith
    have hnext : θ + L * p - cond (b 0) L 0 ∈ Ioc 0 L := by
      cases hb : b 0
      · rw [hb] at hθ
        have hθ' : θ ∈ Ioc 0 (L * (1 - p) - ε) := hθ
        show θ + L * p - 0 ∈ Ioc 0 L
        exact ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩
      · rw [hb] at hθ
        have hθ' : θ ∈ Ioc (L * (1 - p) + ε) L := hθ
        show θ + L * p - L ∈ Ioc 0 L
        exact ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩
    have ih := resetAngles_final hL0 hε0 hp0 hp1 n (Fin.tail b) _ hnext hrest
    rw [yesCount_succ]
    have he : θ + ((n + 1 : ℕ) : ℝ) * (L * p) - L * (cond (b 0) (1 : ℝ) 0 + yesCount (Fin.tail b))
        = θ + L * p - cond (b 0) L 0 + n * (L * p) - L * yesCount (Fin.tail b) := by
      push_cast
      cases b 0 <;> simp <;> ring
    rw [he]
    exact ih

/-- ★★★ **With the reset pointer the count of `Yes` is within `1` of `n p`, for every realised
history.** -/
theorem resetHistory_yesCount (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (s : ChainState) (q : KTorus) (b : Fin n → Bool)
    (h : ChainHolds ![p, 1, 0] s) (hb : resetHistory L ε n s q b) :
    |yesCount b - n * p| < 1 := by
  cases n with
  | zero => simp [yesCount]
  | succ n =>
    have hθ := ((resetHistory_iff hL0 hL hε0 hε (n + 1) s q b h).1 hb).1
    have h0 := resetAngles_subset hL0 hε0 hp0 hp1 n b hθ
    have hf := resetAngles_final hL0 hε0 hp0 hp1 (n + 1) b _ h0 hθ
    obtain ⟨a1, a2⟩ := h0
    obtain ⟨c1, c2⟩ := hf
    rw [abs_lt]
    constructor
    · by_contra hcon
      rw [not_lt] at hcon
      nlinarith
    · by_contra hcon
      rw [not_lt] at hcon
      nlinarith

/-! ### The volume of a history -/

/-- ★★★ **The joint law of `n + 1` runs with the reset pointer.** The pointers that realise the
outcomes `b` have volume the length of `resetAngles (n + 1) b` times `1/32`. -/
theorem volume_resetHistory (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (s : ChainState) (h : ChainHolds ![p, 1, 0] s)
    (b : Fin (n + 1) → Bool) :
    volume {q : KTorus | resetHistory L ε (n + 1) s q b}
      = volume (resetAngles L ε p (n + 1) b) * ENNReal.ofReal (1 / 32) := by
  have hset : {q : KTorus | resetHistory L ε (n + 1) s q b}
      = (rep ⁻¹' resetAngles L ε p (n + 1) b) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)) := by
    ext q
    show resetHistory L ε (n + 1) s q b ↔ _
    rw [resetHistory_iff hL0 hL hε0 hε (n + 1) s q b h]
    exact ⟨fun hq => ⟨hq.1, hq.2 (Nat.succ_pos n)⟩, fun hq => ⟨hq.1, fun _ => hq.2⟩⟩
  have hsub : resetAngles L ε p (n + 1) b ⊆ Ioc (0 : ℝ) 1 := fun θ hθ => by
    have h0 := resetAngles_subset hL0 hε0 hp0 hp1 n b hθ
    exact ⟨h0.1, by linarith [h0.2]⟩
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod,
    volume_rep_preimage (measurableSet_resetAngles L ε p (n + 1) b),
    Set.inter_eq_self_of_subset_left hsub,
    volume_rep_preimage_Ioc le_rfl (by norm_num : (1 / 32 : ℝ) ≤ 1), sub_zero]

/-- ★★ **Two `Yes` in a row with the reset pointer** have volume `(L (2p − 1) − ε) / 32`: none
for `p ≤ 1/2`. With a new pointer for the second run the volume is the product
`((L p − ε) / 32)²` (`volume_chainHistory`). -/
theorem volume_resetHistory_yes_yes (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ChainState) (h : ChainHolds ![p, 1, 0] s) :
    volume {q : KTorus | resetHistory L ε 2 s q fun _ => true}
      = ENNReal.ofReal ((L * (2 * p - 1) - ε) / 32) := by
  have h1 : 0 ≤ L * (1 - p) := mul_nonneg hL0.le (sub_nonneg.2 hp1)
  have hA : resetAngles L ε p 2 (fun _ => true) = Ioc (2 * (L * (1 - p)) + ε) L := by
    ext θ
    show (θ ∈ Ioc (L * (1 - p) + ε) L
        ∧ (θ + L * p - L ∈ Ioc (L * (1 - p) + ε) L ∧ θ + L * p - L + L * p - L ∈ Set.univ))
      ↔ θ ∈ Ioc (2 * (L * (1 - p)) + ε) L
    constructor
    · rintro ⟨a, b, -⟩
      exact ⟨by nlinarith [b.1], a.2⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨by linarith, b⟩, ⟨by nlinarith, by nlinarith⟩, trivial⟩
  rw [volume_resetHistory hL0 hL hε0 hε hp0 hp1 1 s h, hA, Real.volume_Ioc, mul_comm,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-! ### The starts whose runs all avoid their corridors -/

/-- **The first angles from which `n` runs with the reset pointer are all outside their
corridors**, when the measured weight is `p`. -/
def goodAngles (L ε p : ℝ) : ℕ → Set ℝ
  | 0 => Ioc 0 L
  | n + 1 => {θ | (θ ∈ Ioc (L * (1 - p) + ε) L ∧ θ + L * p - L ∈ goodAngles L ε p n)
      ∨ (θ ∈ Ioc 0 (L * (1 - p) - ε) ∧ θ + L * p ∈ goodAngles L ε p n)}

theorem goodAngles_subset (hL0 : 0 < L) (hε0 : 0 < ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n, goodAngles L ε p n ⊆ Ioc 0 L
  | 0 => subset_rfl
  | n + 1 => by
    have h1 : 0 ≤ L * (1 - p) := mul_nonneg hL0.le (sub_nonneg.2 hp1)
    have h2 : L * (1 - p) ≤ L := by nlinarith
    rintro θ (⟨hy, -⟩ | ⟨hn, -⟩)
    · exact ⟨by linarith [hy.1], hy.2⟩
    · exact ⟨hn.1, by linarith [hn.2]⟩

theorem measurableSet_goodAngles (L ε p : ℝ) : ∀ n, MeasurableSet (goodAngles L ε p n)
  | 0 => measurableSet_Ioc
  | n + 1 => by
    have hf : Measurable fun θ : ℝ => θ + L * p - L := (measurable_id.add_const _).sub_const _
    have hg : Measurable fun θ : ℝ => θ + L * p := measurable_id.add_const _
    exact (measurableSet_Ioc.inter (hf (measurableSet_goodAngles L ε p n))).union
      (measurableSet_Ioc.inter (hg (measurableSet_goodAngles L ε p n)))

/-- The angles from which `n` runs are all outside their corridors are the ready angles that
realise some list of outcomes. -/
theorem mem_goodAngles_iff (hL0 : 0 < L) (hε0 : 0 < ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (n : ℕ) (θ : ℝ), θ ∈ goodAngles L ε p n
      ↔ θ ∈ Ioc 0 L ∧ ∃ b : Fin n → Bool, θ ∈ resetAngles L ε p n b
  | 0, θ => ⟨fun h => ⟨h, fun i => i.elim0, trivial⟩, And.left⟩
  | n + 1, θ => by
    have h1 : 0 ≤ L * (1 - p) := mul_nonneg hL0.le (sub_nonneg.2 hp1)
    have h2 : 0 ≤ L * p := mul_nonneg hL0.le hp0
    have h3 : L * p ≤ L := by nlinarith
    constructor
    · intro hθ
      refine ⟨goodAngles_subset hL0 hε0 hp0 hp1 (n + 1) hθ, ?_⟩
      rcases hθ with ⟨hy, hr⟩ | ⟨hn, hr⟩
      · obtain ⟨-, b', hb'⟩ := (mem_goodAngles_iff hL0 hε0 hp0 hp1 n _).1 hr
        have h0 : (Fin.cons (α := fun _ => Bool) true b' : Fin (n + 1) → Bool) 0 = true := rfl
        have ht : Fin.tail (Fin.cons (α := fun _ => Bool) true b' : Fin (n + 1) → Bool) = b' :=
          Fin.tail_cons _ _
        refine ⟨Fin.cons (α := fun _ => Bool) true b', ?_, ?_⟩
        · rw [h0]
          exact hy
        · rw [h0, ht]
          exact hb'
      · obtain ⟨-, b', hb'⟩ := (mem_goodAngles_iff hL0 hε0 hp0 hp1 n _).1 hr
        have h0 : (Fin.cons (α := fun _ => Bool) false b' : Fin (n + 1) → Bool) 0 = false := rfl
        have ht : Fin.tail (Fin.cons (α := fun _ => Bool) false b' : Fin (n + 1) → Bool) = b' :=
          Fin.tail_cons _ _
        refine ⟨Fin.cons (α := fun _ => Bool) false b', ?_, ?_⟩
        · rw [h0]
          exact hn
        · rw [h0, ht]
          show θ + L * p - 0 ∈ resetAngles L ε p n b'
          rw [sub_zero]
          exact hb'
    · rintro ⟨-, b, hb1, hb2⟩
      cases hb : b 0
      · rw [hb] at hb1 hb2
        have hb1' : θ ∈ Ioc 0 (L * (1 - p) - ε) := hb1
        have hb2' : θ + L * p ∈ resetAngles L ε p n (Fin.tail b) := by
          have h : θ + L * p - 0 ∈ resetAngles L ε p n (Fin.tail b) := hb2
          rwa [sub_zero] at h
        exact Or.inr ⟨hb1', (mem_goodAngles_iff hL0 hε0 hp0 hp1 n _).2
          ⟨⟨by linarith [hb1'.1], by linarith [hb1'.2]⟩, Fin.tail b, hb2'⟩⟩
      · rw [hb] at hb1 hb2
        have hb1' : θ ∈ Ioc (L * (1 - p) + ε) L := hb1
        have hb2' : θ + L * p - L ∈ resetAngles L ε p n (Fin.tail b) := hb2
        exact Or.inl ⟨hb1', (mem_goodAngles_iff hL0 hε0 hp0 hp1 n _).2
          ⟨⟨by linarith [hb1'.1], by linarith [hb1'.2]⟩, Fin.tail b, hb2'⟩⟩

/-- ★★ **Each run removes at most the two ends of the circle.** In the turned angle the
corridor is at the seam: the angles that survive one more run are, up to a translation, the
surviving angles that are not within `ε` of an end of `(0, L]`. So their length is at least
`L − 2 n ε`. -/
theorem volume_goodAngles_ge (hL0 : 0 < L) (hε0 : 0 < ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n : ℕ, ENNReal.ofReal (L - 2 * n * ε) ≤ volume (goodAngles L ε p n)
  | 0 => by
    show ENNReal.ofReal (L - 2 * ((0 : ℕ) : ℝ) * ε) ≤ volume (Ioc 0 L)
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_le_ofReal (by simp)
  | n + 1 => by
    have ih := volume_goodAngles_ge hL0 hε0 hp0 hp1 n
    have hGm := measurableSet_goodAngles L ε p n
    have hGs := goodAngles_subset hL0 hε0 hp0 hp1 n
    have hYm : MeasurableSet ((fun θ : ℝ => θ + (L * p - L)) ⁻¹'
        (goodAngles L ε p n ∩ Ioc ε (L * p))) :=
      (measurable_id.add_const _) (hGm.inter measurableSet_Ioc)
    have hNm : MeasurableSet ((fun θ : ℝ => θ + L * p) ⁻¹'
        (goodAngles L ε p n ∩ Ioc (L * p) (L - ε))) :=
      (measurable_id.add_const _) (hGm.inter measurableSet_Ioc)
    have hsub : ((fun θ : ℝ => θ + (L * p - L)) ⁻¹' (goodAngles L ε p n ∩ Ioc ε (L * p)))
        ∪ ((fun θ : ℝ => θ + L * p) ⁻¹' (goodAngles L ε p n ∩ Ioc (L * p) (L - ε)))
        ⊆ goodAngles L ε p (n + 1) := by
      rintro θ (⟨hG, hI⟩ | ⟨hG, hI⟩)
      · have hG' : θ + (L * p - L) ∈ goodAngles L ε p n := hG
        have hI' : θ + (L * p - L) ∈ Ioc ε (L * p) := hI
        refine Or.inl ⟨⟨by linarith [hI'.1], by linarith [hI'.2]⟩, ?_⟩
        rw [show θ + L * p - L = θ + (L * p - L) by ring]
        exact hG'
      · have hG' : θ + L * p ∈ goodAngles L ε p n := hG
        have hI' : θ + L * p ∈ Ioc (L * p) (L - ε) := hI
        exact Or.inr ⟨⟨by linarith [hI'.1], by linarith [hI'.2]⟩, hG'⟩
    have hdisj : Disjoint
        ((fun θ : ℝ => θ + (L * p - L)) ⁻¹' (goodAngles L ε p n ∩ Ioc ε (L * p)))
        ((fun θ : ℝ => θ + L * p) ⁻¹' (goodAngles L ε p n ∩ Ioc (L * p) (L - ε))) :=
      Set.disjoint_left.2 fun θ hy hn => by
        have h1 : ε < θ + (L * p - L) := hy.2.1
        have h2 : θ + L * p ≤ L - ε := hn.2.2
        linarith
    have hcover : goodAngles L ε p n ∩ Ioc ε (L - ε)
        ⊆ (goodAngles L ε p n ∩ Ioc ε (L * p))
          ∪ (goodAngles L ε p n ∩ Ioc (L * p) (L - ε)) := by
      rintro θ ⟨hG, hI⟩
      rcases le_or_gt θ (L * p) with h | h
      · exact Or.inl ⟨hG, hI.1, h⟩
      · exact Or.inr ⟨hG, h, hI.2⟩
    have hrest : goodAngles L ε p n \ Ioc ε (L - ε) ⊆ Ioc 0 ε ∪ Ioc (L - ε) L := by
      rintro θ ⟨hG, hI⟩
      have h0 := hGs hG
      rcases le_or_gt θ ε with h | h
      · exact Or.inl ⟨h0.1, h⟩
      · exact Or.inr ⟨lt_of_not_ge fun hle => hI ⟨h, hle⟩, h0.2⟩
    have hvrest : volume (goodAngles L ε p n \ Ioc ε (L - ε)) ≤ ENNReal.ofReal (2 * ε) := by
      refine (measure_mono hrest).trans ((measure_union_le _ _).trans ?_)
      rw [Real.volume_Ioc, Real.volume_Ioc, show (2 : ℝ) * ε = ε + ε by ring,
        ENNReal.ofReal_add hε0.le hε0.le]
      refine add_le_add (ENNReal.ofReal_le_ofReal (by linarith))
        (ENNReal.ofReal_le_ofReal (by linarith))
    have hstep : volume (goodAngles L ε p n ∩ Ioc ε (L - ε))
        ≤ volume (goodAngles L ε p (n + 1)) := by
      refine le_trans ?_ (measure_mono hsub)
      rw [measure_union hdisj hNm, measure_preimage_add_right, measure_preimage_add_right]
      exact (measure_mono hcover).trans (measure_union_le _ _)
    have hsplit := measure_inter_add_sdiff (μ := (volume : Measure ℝ)) (goodAngles L ε p n)
      (measurableSet_Ioc (a := ε) (b := L - ε))
    have hle : volume (goodAngles L ε p n)
        ≤ volume (goodAngles L ε p (n + 1)) + ENNReal.ofReal (2 * ε) := by
      rw [← hsplit]
      exact add_le_add hstep hvrest
    rw [show L - 2 * ((n + 1 : ℕ) : ℝ) * ε = L - 2 * n * ε - 2 * ε by push_cast; ring,
      ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 2 * ε), tsub_le_iff_right]
    exact ih.trans hle

/-- ★★★ **At least the fraction `1 − 2 n ε / L` of the ready pointers have all `n` runs with
the reset pointer outside their corridors.** The pointers that realise some list of `n + 1`
outcomes have volume at least `(L − 2 (n + 1) ε) / 32`; the ready pointers have volume
`L / 32`. -/
theorem volume_resetOutside_ge (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (s : ChainState) (h : ChainHolds ![p, 1, 0] s) :
    ENNReal.ofReal ((L - 2 * ((n + 1 : ℕ) : ℝ) * ε) / 32)
      ≤ volume {q : KTorus | ∃ b, resetHistory L ε (n + 1) s q b} := by
  have hset : {q : KTorus | ∃ b, resetHistory L ε (n + 1) s q b}
      = (rep ⁻¹' goodAngles L ε p (n + 1)) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)) := by
    ext q
    show (∃ b, resetHistory L ε (n + 1) s q b)
      ↔ rep q.1 ∈ goodAngles L ε p (n + 1) ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32)
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨hθ, h2⟩ := (resetHistory_iff hL0 hL hε0 hε (n + 1) s q b h).1 hb
      exact ⟨(mem_goodAngles_iff hL0 hε0 hp0 hp1 (n + 1) _).2
        ⟨resetAngles_subset hL0 hε0 hp0 hp1 n b hθ, b, hθ⟩, h2 (Nat.succ_pos n)⟩
    · rintro ⟨hθ, h2⟩
      obtain ⟨-, b, hb⟩ := (mem_goodAngles_iff hL0 hε0 hp0 hp1 (n + 1) _).1 hθ
      exact ⟨b, (resetHistory_iff hL0 hL hε0 hε (n + 1) s q b h).2 ⟨hb, fun _ => h2⟩⟩
  have hsub : goodAngles L ε p (n + 1) ⊆ Ioc (0 : ℝ) 1 := fun θ hθ => by
    have h0 := goodAngles_subset hL0 hε0 hp0 hp1 (n + 1) hθ
    exact ⟨h0.1, by linarith [h0.2]⟩
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod,
    volume_rep_preimage (measurableSet_goodAngles L ε p (n + 1)),
    Set.inter_eq_self_of_subset_left hsub,
    volume_rep_preimage_Ioc le_rfl (by norm_num : (1 / 32 : ℝ) ≤ 1), sub_zero,
    show (L - 2 * ((n + 1 : ℕ) : ℝ) * ε) / 32 = (L - 2 * ((n + 1 : ℕ) : ℝ) * ε) * (1 / 32) by
      ring,
    ENNReal.ofReal_mul' (by norm_num : (0 : ℝ) ≤ 1 / 32)]
  exact mul_le_mul_left (volume_goodAngles_ge hL0 hε0 hp0 hp1 (n + 1)) _

end Reset

/-! ### The three-qubit start -/

/-- **From `(√(1−p)|0⟩ + √p|1⟩) ⊗ |1⟩ ⊗ |0⟩`, with the reset pointer, the count of `Yes` in `n`
runs is within `1` of `n p`**, for every realised history. -/
theorem threeQubit_resetHistory_yesCount {p L ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL0 : 0 < L)
    (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (n : ℕ) (q : KTorus) (b : Fin n → Bool)
    (hb : resetHistory L ε n ((1 : Equiv.Perm (Fin 3)), regRay hp0 hp1) q b) :
    |yesCount b - n * p| < 1 :=
  resetHistory_yesCount hL0 hL hε0 hε hp0 hp1 n _ q b (chainCalibrated_regRay hp0 hp1) hb

end CSD.RecordLayer

end
