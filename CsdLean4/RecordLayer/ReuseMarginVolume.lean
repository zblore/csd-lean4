/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ReuseEnergies
public import CsdLean4.LF4.TowerVolume

/-!
# The reused pointer over `n` runs: the pointers that keep the second margin, and carriers near
a calibrated one

**Category:** 7-SigmaLayer (the record layer). BACKLOG #445 (RS3, task 2; the first missing
link of `Owed for RS3`). The detector's calibration UA-24 is assumed, as in
`RecordLayer/ReuseEnergies.lean`. No new assumption.

`RecordLayer/ReuseEnergies.lean` builds three energies, fixed in advance, whose flows do every
run of the reused pointer (`autoRun_iterate`), for pointers that realise a history with a
second margin (`autoHistory`). It computes the volume of those pointers for one run and says
nothing about carriers that are not exactly calibrated. This module does both for `n` runs.

* `marginAngles`, ★★ `autoHistory_iff` — **the outcomes of `n` runs with the second margin are
  fixed by the first angle**: the pointer realises `b` exactly when its first angle, read from
  the turn, is in `marginAngles n b` and its second angle is ready;
* `marginGood`, `mem_marginGood_iff`, ★★ `volume_marginGood_ge` — **each run removes at most
  `4 ε`**: the first angles from which `n` runs all keep both margins have length at least
  `L − 4 n ε`;
* ★★★ `volume_autoHistory_ge` — **the pointers that realise some history of `n + 1` runs with
  the second margin have volume at least `(L − 4 (n + 1) ε)/32`**, against `L/32` for the
  ready pointers; ★ `volume_autoHistory_le_one` — and each history has at most the volume of
  its first run;
* `continuous_autoRun`, ★★ `autoRun_iterate_stable` — **carriers near a calibrated one**: for
  every open set `W` of the arena that contains the result of `n` runs from a calibrated
  carrier, there is an open set of starts around that carrier and pointer, of non-zero volume,
  from which `n` applications of the same three flows end in `W`.

## Exact scope

* **A lower bound, exact for one run.** For `n = 1` the bound `(L − 4ε)/32` is the value
  (`volume_autoHistory_one`, summed over the two outcomes). For more runs the removed
  intervals can overlap, by an amount that depends on the arithmetic of `p`; the exact volume
  is not computed.
* **Carriers near a calibrated one: continuity, with no rate.** The three flows are
  continuous, so the result of `n` runs changes little when the carrier and the pointer
  change little. The open set of starts is not quantified, and nothing is said about a
  carrier far from every calibrated one. The calibrated carriers themselves are a set of
  volume `0` (`FirstLink.lean`); the open set around one of them is not.
* **`W` is any open set of the arena.** Taking it to be a set of pointers that display the
  count of `Yes` gives the same records from every start of the open set; that the pointer of
  the calibrated run is inside such a set is `reusedFinal_mem` of `ReusedPointer.lean`.
* `L < 1/8`, `0 < ε < L`, `0 ≤ p ≤ 1`; three qubits for the last two statements.

References: `specs/BACKLOG.md` #445; `RecordLayer/ReuseEnergies.lean` (`autoHistory`,
`autoAngles`, `autoHistory_one_iff`, `volume_autoHistory_one`, `autoRun`,
`autoRun_iterate`); `RecordLayer/ReusedPointer.lean` (`reusedRun_spec`,
`reusedHistory_iff`); `RecordLayer/ResetChain.lean` (`goodAngles`, `volume_goodAngles_ge`:
the same argument without the second margin); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section Margin

variable {L ε p : ℝ}

/-- **The first angles that realise the outcomes `b` with the second margin**, when the
measured weight is `p`. -/
def marginAngles (L ε p : ℝ) : (n : ℕ) → (Fin n → Bool) → Set ℝ
  | 0, _ => Set.univ
  | n + 1, b => {θ | θ ∈ autoAngles L ε p (b 0)
      ∧ θ + L * p - cond (b 0) L 0 ∈ marginAngles L ε p n (Fin.tail b)}

/-- ★★ **With the second margin the outcomes are fixed by the first angle.** On a calibrated
carrier with measured weight `p`, the pointer `q` at the turn `a` realises the outcomes `b`
with the second margin exactly when `θ₁ − a` is in `marginAngles n b` and, if there is a run,
its second angle is ready. -/
theorem autoHistory_iff (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (n : ℕ) (a : ℝ) (s : ChainState) (q : KTorus) (b : Fin n → Bool),
      ChainHolds ![p, 1, 0] s →
      (autoHistory L ε n a s q b
        ↔ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ marginAngles L ε p n b
          ∧ (0 < n → rep q.2 ∈ Ioc (0 : ℝ) (1 / 32)))
  | 0, _, _, _, _, _ => ⟨fun _ => ⟨trivial, fun h => absurd h (lt_irrefl 0)⟩, fun _ => trivial⟩
  | n + 1, a, s, q, b, h => by
    have h1 := autoHistory_one_iff hL0 (by linarith) hε0 hp0 hp1 a s h q (fun _ => b 0)
    have hone : ((q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) ∈ chainBranch L ε s (b 0)
          ∧ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ Icc ε (L - ε))
        ↔ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ autoAngles L ε p (b 0)
          ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32) :=
      ⟨fun hx => h1.1 ⟨hx.1, hx.2, trivial⟩, fun hx => ⟨(h1.2 hx).1, (h1.2 hx).2.1⟩⟩
    show ((q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) ∈ chainBranch L ε s (b 0)
        ∧ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ Icc ε (L - ε)
        ∧ autoHistory L ε n (a + 2 * L + cond (b 0) L 0) (reusedStep L ε a s q)
          (reusedPointer L ε a s q) (Fin.tail b))
      ↔ (rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ autoAngles L ε p (b 0)
          ∧ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) + L * p - cond (b 0) L 0
            ∈ marginAngles L ε p n (Fin.tail b))
        ∧ (0 < n + 1 → rep q.2 ∈ Ioc (0 : ℝ) (1 / 32))
    constructor
    · rintro ⟨hq, hm, hrest⟩
      obtain ⟨hcal, h2, -, h3⟩ := reusedRun_spec hL0 hL hε0 hε a s h hq
      have ih := (autoHistory_iff hL0 hL hε0 hε hp0 hp1 n _ _ _ (Fin.tail b) hcal).1 hrest
      rw [h3] at ih
      exact ⟨⟨(hone.1 ⟨hq, hm⟩).1, ih.1⟩, fun _ => (hone.1 ⟨hq, hm⟩).2⟩
    · rintro ⟨⟨hθ, hrest⟩, hθ2⟩
      obtain ⟨hq, hm⟩ := hone.2 ⟨hθ, hθ2 (Nat.succ_pos n)⟩
      obtain ⟨hcal, h2, -, h3⟩ := reusedRun_spec hL0 hL hε0 hε a s h hq
      refine ⟨hq, hm, (autoHistory_iff hL0 hL hε0 hε hp0 hp1 n _ _ _ (Fin.tail b) hcal).2
        ⟨?_, fun _ => ?_⟩⟩
      · rw [h3]
        exact hrest
      · rw [h2]
        exact hθ2 (Nat.succ_pos n)

/-- **The first angles from which `n` runs all keep both margins**, when the measured weight is
`p`. -/
def marginGood (L ε p : ℝ) : ℕ → Set ℝ
  | 0 => Ioc 0 L
  | n + 1 => {θ | (θ ∈ Ioc (L * (1 - p) + ε) (L - ε) ∧ θ + L * p - L ∈ marginGood L ε p n)
      ∨ (θ ∈ Icc ε (L * (1 - p) - ε) ∧ θ + L * p ∈ marginGood L ε p n)}

theorem marginGood_subset (hL0 : 0 < L) (hε0 : 0 < ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n, marginGood L ε p n ⊆ Ioc 0 L
  | 0 => subset_rfl
  | n + 1 => by
    have h1 : 0 ≤ L * (1 - p) := mul_nonneg hL0.le (sub_nonneg.2 hp1)
    have h2 : L * (1 - p) ≤ L := by nlinarith
    rintro θ (⟨hy, -⟩ | ⟨hn, -⟩)
    · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · exact ⟨by linarith [hn.1], by linarith [hn.2]⟩

theorem measurableSet_marginGood (L ε p : ℝ) : ∀ n, MeasurableSet (marginGood L ε p n)
  | 0 => measurableSet_Ioc
  | n + 1 => by
    have hf : Measurable fun θ : ℝ => θ + L * p - L := (measurable_id.add_const _).sub_const _
    have hg : Measurable fun θ : ℝ => θ + L * p := measurable_id.add_const _
    exact (measurableSet_Ioc.inter (hf (measurableSet_marginGood L ε p n))).union
      (measurableSet_Icc.inter (hg (measurableSet_marginGood L ε p n)))

/-- The angles from which `n` runs all keep both margins are the ready angles that realise
some list of outcomes with the second margin. -/
theorem mem_marginGood_iff (hL0 : 0 < L) (hε0 : 0 < ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (n : ℕ) (θ : ℝ), θ ∈ marginGood L ε p n
      ↔ θ ∈ Ioc 0 L ∧ ∃ b : Fin n → Bool, θ ∈ marginAngles L ε p n b
  | 0, θ => ⟨fun h => ⟨h, fun i => i.elim0, trivial⟩, And.left⟩
  | n + 1, θ => by
    have h1 : 0 ≤ L * (1 - p) := mul_nonneg hL0.le (sub_nonneg.2 hp1)
    have h2 : 0 ≤ L * p := mul_nonneg hL0.le hp0
    have h3 : L * p ≤ L := by nlinarith
    constructor
    · intro hθ
      refine ⟨marginGood_subset hL0 hε0 hp0 hp1 (n + 1) hθ, ?_⟩
      rcases hθ with ⟨hy, hr⟩ | ⟨hn, hr⟩
      · obtain ⟨-, b', hb'⟩ := (mem_marginGood_iff hL0 hε0 hp0 hp1 n _).1 hr
        have h0 : (Fin.cons (α := fun _ => Bool) true b' : Fin (n + 1) → Bool) 0 = true := rfl
        have ht : Fin.tail (Fin.cons (α := fun _ => Bool) true b' : Fin (n + 1) → Bool) = b' :=
          Fin.tail_cons _ _
        refine ⟨Fin.cons (α := fun _ => Bool) true b', ?_, ?_⟩
        · rw [h0]
          exact hy
        · rw [h0, ht]
          exact hb'
      · obtain ⟨-, b', hb'⟩ := (mem_marginGood_iff hL0 hε0 hp0 hp1 n _).1 hr
        have h0 : (Fin.cons (α := fun _ => Bool) false b' : Fin (n + 1) → Bool) 0 = false := rfl
        have ht : Fin.tail (Fin.cons (α := fun _ => Bool) false b' : Fin (n + 1) → Bool) = b' :=
          Fin.tail_cons _ _
        refine ⟨Fin.cons (α := fun _ => Bool) false b', ?_, ?_⟩
        · rw [h0]
          exact hn
        · rw [h0, ht]
          show θ + L * p - 0 ∈ marginAngles L ε p n b'
          rw [sub_zero]
          exact hb'
    · rintro ⟨-, b, hb1, hb2⟩
      cases hb : b 0
      · rw [hb] at hb1 hb2
        have hb1' : θ ∈ Icc ε (L * (1 - p) - ε) := hb1
        have hb2' : θ + L * p ∈ marginAngles L ε p n (Fin.tail b) := by
          have h : θ + L * p - 0 ∈ marginAngles L ε p n (Fin.tail b) := hb2
          rwa [sub_zero] at h
        exact Or.inr ⟨hb1', (mem_marginGood_iff hL0 hε0 hp0 hp1 n _).2
          ⟨⟨by linarith [hb1'.1], by linarith [hb1'.2]⟩, Fin.tail b, hb2'⟩⟩
      · rw [hb] at hb1 hb2
        have hb1' : θ ∈ Ioc (L * (1 - p) + ε) (L - ε) := hb1
        have hb2' : θ + L * p - L ∈ marginAngles L ε p n (Fin.tail b) := hb2
        exact Or.inl ⟨hb1', (mem_marginGood_iff hL0 hε0 hp0 hp1 n _).2
          ⟨⟨by linarith [hb1'.1], by linarith [hb1'.2]⟩, Fin.tail b, hb2'⟩⟩

/-- ★★ **Each run removes at most `4 ε`.** In the turned angle the angles that survive one more
run are, up to a translation, the surviving angles that are not within `ε` of an end of
`(0, L]` and not within `ε` of the seam `L p`. So their length is at least `L − 4 n ε`. -/
theorem volume_marginGood_ge (hL0 : 0 < L) (hε0 : 0 < ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n : ℕ, ENNReal.ofReal (L - 4 * n * ε) ≤ volume (marginGood L ε p n)
  | 0 => by
    show ENNReal.ofReal (L - 4 * ((0 : ℕ) : ℝ) * ε) ≤ volume (Ioc 0 L)
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_le_ofReal (by simp)
  | n + 1 => by
    have ih := volume_marginGood_ge hL0 hε0 hp0 hp1 n
    have hGm := measurableSet_marginGood L ε p n
    have hGs := marginGood_subset hL0 hε0 hp0 hp1 n
    have hAm : MeasurableSet (Ioc ε (L * p - ε) ∪ Icc (L * p + ε) (L - ε)) :=
      measurableSet_Ioc.union measurableSet_Icc
    have hNm : MeasurableSet ((fun θ : ℝ => θ + L * p) ⁻¹'
        (marginGood L ε p n ∩ Icc (L * p + ε) (L - ε))) :=
      (measurable_id.add_const _) (hGm.inter measurableSet_Icc)
    have hsub : ((fun θ : ℝ => θ + (L * p - L)) ⁻¹' (marginGood L ε p n ∩ Ioc ε (L * p - ε)))
        ∪ ((fun θ : ℝ => θ + L * p) ⁻¹' (marginGood L ε p n ∩ Icc (L * p + ε) (L - ε)))
        ⊆ marginGood L ε p (n + 1) := by
      rintro θ (⟨hG, hI⟩ | ⟨hG, hI⟩)
      · have hG' : θ + (L * p - L) ∈ marginGood L ε p n := hG
        have hI' : θ + (L * p - L) ∈ Ioc ε (L * p - ε) := hI
        refine Or.inl ⟨⟨by linarith [hI'.1], by linarith [hI'.2]⟩, ?_⟩
        rw [show θ + L * p - L = θ + (L * p - L) by ring]
        exact hG'
      · have hG' : θ + L * p ∈ marginGood L ε p n := hG
        have hI' : θ + L * p ∈ Icc (L * p + ε) (L - ε) := hI
        exact Or.inr ⟨⟨by linarith [hI'.1], by linarith [hI'.2]⟩, hG'⟩
    have hdisj : Disjoint
        ((fun θ : ℝ => θ + (L * p - L)) ⁻¹' (marginGood L ε p n ∩ Ioc ε (L * p - ε)))
        ((fun θ : ℝ => θ + L * p) ⁻¹' (marginGood L ε p n ∩ Icc (L * p + ε) (L - ε))) :=
      Set.disjoint_left.2 fun θ hy hn => by
        have h1 : ε < θ + (L * p - L) := hy.2.1
        have h2 : θ + L * p ≤ L - ε := hn.2.2
        linarith
    have hcover : marginGood L ε p n ∩ (Ioc ε (L * p - ε) ∪ Icc (L * p + ε) (L - ε))
        ⊆ (marginGood L ε p n ∩ Ioc ε (L * p - ε))
          ∪ (marginGood L ε p n ∩ Icc (L * p + ε) (L - ε)) := by
      rintro θ ⟨hG, hI | hI⟩
      · exact Or.inl ⟨hG, hI⟩
      · exact Or.inr ⟨hG, hI⟩
    have hrest : marginGood L ε p n \ (Ioc ε (L * p - ε) ∪ Icc (L * p + ε) (L - ε))
        ⊆ Ioc 0 ε ∪ (Ioc (L * p - ε) (L * p + ε) ∪ Ioc (L - ε) L) := by
      rintro θ ⟨hG, hI⟩
      have h0 := hGs hG
      rcases le_or_gt θ ε with h | h
      · exact Or.inl ⟨h0.1, h⟩
      · rcases le_or_gt θ (L * p - ε) with h' | h'
        · exact absurd (Or.inl ⟨h, h'⟩) hI
        · rcases lt_or_ge θ (L * p + ε) with h'' | h''
          · exact Or.inr (Or.inl ⟨h', h''.le⟩)
          · rcases le_or_gt θ (L - ε) with h3 | h3
            · exact absurd (Or.inr ⟨h'', h3⟩) hI
            · exact Or.inr (Or.inr ⟨h3, h0.2⟩)
    have hvrest : volume (marginGood L ε p n \ (Ioc ε (L * p - ε) ∪ Icc (L * p + ε) (L - ε)))
        ≤ ENNReal.ofReal (4 * ε) := by
      refine (measure_mono hrest).trans ((measure_union_le _ _).trans ?_)
      refine (add_le_add le_rfl (measure_union_le _ _)).trans ?_
      rw [Real.volume_Ioc, Real.volume_Ioc, Real.volume_Ioc,
        show (4 : ℝ) * ε = ε + (2 * ε + ε) by ring,
        ENNReal.ofReal_add hε0.le (by linarith), ENNReal.ofReal_add (by linarith) hε0.le]
      refine add_le_add (ENNReal.ofReal_le_ofReal (by linarith))
        (add_le_add (ENNReal.ofReal_le_ofReal (by linarith))
          (ENNReal.ofReal_le_ofReal (by linarith)))
    have hstep : volume (marginGood L ε p n
          ∩ (Ioc ε (L * p - ε) ∪ Icc (L * p + ε) (L - ε)))
        ≤ volume (marginGood L ε p (n + 1)) := by
      refine le_trans ?_ (measure_mono hsub)
      rw [measure_union hdisj hNm, measure_preimage_add_right, measure_preimage_add_right]
      exact (measure_mono hcover).trans (measure_union_le _ _)
    have hsplit := measure_inter_add_sdiff (μ := (volume : Measure ℝ)) (marginGood L ε p n) hAm
    have hle : volume (marginGood L ε p n)
        ≤ volume (marginGood L ε p (n + 1)) + ENNReal.ofReal (4 * ε) := by
      rw [← hsplit]
      exact add_le_add hstep hvrest
    rw [show L - 4 * ((n + 1 : ℕ) : ℝ) * ε = L - 4 * n * ε - 4 * ε by push_cast; ring,
      ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 4 * ε), tsub_le_iff_right]
    exact ih.trans hle

/-- ★★★ **At least the fraction `1 − 4 (n + 1) ε / L` of the ready pointers realise a history
of `n + 1` runs with the second margin.** The pointers that realise some list of `n + 1`
outcomes with the second margin, at the turn `a`, have volume at least
`(L − 4 (n + 1) ε) / 32`; the ready pointers have volume `L / 32`. -/
theorem volume_autoHistory_ge (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (a : ℝ) (s : ChainState)
    (h : ChainHolds ![p, 1, 0] s) :
    ENNReal.ofReal ((L - 4 * ((n + 1 : ℕ) : ℝ) * ε) / 32)
      ≤ volume {q : KTorus | ∃ b, autoHistory L ε (n + 1) a s q b} := by
  have hset : {q : KTorus | ∃ b, autoHistory L ε (n + 1) a s q b}
      = (fun q : KTorus => q + ((-((a : ℝ) : AddCircle (1 : ℝ)), 0) : KTorus))
        ⁻¹' ((rep ⁻¹' marginGood L ε p (n + 1)) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32))) := by
    ext q
    have e : q + ((-((a : ℝ) : AddCircle (1 : ℝ)), 0) : KTorus)
        = (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) :=
      Prod.ext (sub_eq_add_neg _ _).symm (add_zero _)
    show (∃ b, autoHistory L ε (n + 1) a s q b)
      ↔ q + ((-((a : ℝ) : AddCircle (1 : ℝ)), 0) : KTorus)
        ∈ (rep ⁻¹' marginGood L ε p (n + 1)) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32))
    rw [e]
    show (∃ b, autoHistory L ε (n + 1) a s q b)
      ↔ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ marginGood L ε p (n + 1)
        ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32)
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨hθ, h2⟩ := (autoHistory_iff hL0 hL hε0 hε hp0 hp1 (n + 1) a s q b h).1 hb
      refine ⟨(mem_marginGood_iff hL0 hε0 hp0 hp1 (n + 1) _).2 ⟨?_, b, hθ⟩, h2 (Nat.succ_pos n)⟩
      have hA := hθ.1
      have h1 : 0 ≤ L * (1 - p) := mul_nonneg hL0.le (sub_nonneg.2 hp1)
      have h2' : L * (1 - p) ≤ L := by nlinarith
      unfold autoAngles at hA
      cases hb0 : b 0 <;> rw [hb0] at hA
      · exact ⟨by linarith [hA.1], by linarith [hA.2]⟩
      · exact ⟨by linarith [hA.1], by linarith [hA.2]⟩
    · rintro ⟨hθ, h2⟩
      obtain ⟨-, b, hb⟩ := (mem_marginGood_iff hL0 hε0 hp0 hp1 (n + 1) _).1 hθ
      exact ⟨b, (autoHistory_iff hL0 hL hε0 hε hp0 hp1 (n + 1) a s q b h).2 ⟨hb, fun _ => h2⟩⟩
  have hsub : marginGood L ε p (n + 1) ⊆ Ioc (0 : ℝ) 1 := fun θ hθ => by
    have h0 := marginGood_subset hL0 hε0 hp0 hp1 (n + 1) hθ
    exact ⟨h0.1, by linarith [h0.2]⟩
  rw [hset, measure_preimage_add_right, Measure.volume_eq_prod, Measure.prod_prod,
    volume_rep_preimage (measurableSet_marginGood L ε p (n + 1)),
    Set.inter_eq_self_of_subset_left hsub,
    volume_rep_preimage_Ioc le_rfl (by norm_num : (1 / 32 : ℝ) ≤ 1), sub_zero,
    show (L - 4 * ((n + 1 : ℕ) : ℝ) * ε) / 32 = (L - 4 * ((n + 1 : ℕ) : ℝ) * ε) * (1 / 32) by
      ring,
    ENNReal.ofReal_mul' (by norm_num : (0 : ℝ) ≤ 1 / 32)]
  exact mul_le_mul_left (volume_marginGood_ge hL0 hε0 hp0 hp1 (n + 1)) _

/-- ★ **A history of `n + 1` runs has at most the volume of its first run**:
`(L p − 2ε)/32` after `Yes` and `(L (1 − p) − 2ε)/32` after `No`. -/
theorem volume_autoHistory_le_one (hL0 : 0 < L) (hL : L < 1 / 4) (hε0 : 0 < ε) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (n : ℕ) (a : ℝ) (s : ChainState) (h : ChainHolds ![p, 1, 0] s)
    (b : Fin (n + 1) → Bool) :
    volume {q : KTorus | autoHistory L ε (n + 1) a s q b}
      ≤ ENNReal.ofReal (cond (b 0) (L * p) (L * (1 - p)) - 2 * ε)
        * ENNReal.ofReal (1 / 32) := by
  rw [← volume_autoHistory_one hL0 hL hε0 hp0 hp1 a s h (fun _ => b 0)]
  exact measure_mono fun q hq => ⟨hq.1, hq.2.1, trivial⟩

end Margin

/-! ### Carriers near a calibrated one -/

section Stable

/-- The run with the three fixed energies is continuous on the arena. -/
theorem continuous_autoRun (M : ℕ) (a₀ ε δ : ℝ) : Continuous (autoRun M a₀ ε δ) :=
  ((arenaForm_isSymplectic 7).continuous_hamiltonianFlow _ _).comp
    (((arenaForm_isSymplectic 7).continuous_hamiltonianFlow _ _).comp
      (continuous_binaryFlow rampF_periodic contDiff_rampF _))

/-- ★★ **Carriers near a calibrated one.** From a calibrated state with `δ < p < 1 − δ` and a
pointer that realises the outcomes `b` with the second margin: for every open set `W` that
contains the carrier and the pointer after `n` runs, there is an open set `U` of starts around
that carrier and pointer, of non-zero symplectic volume, from which `n` applications of the
same three flows end in `W`. -/
theorem autoRun_iterate_stable {M : ℕ} (hM : 8 < M) {ε δ p : ℝ} (hε0 : 0 < ε) (hδ : 0 < δ)
    (hpδ : δ < p) (hp1 : p < 1 - δ) (a₀ : ℝ) (n : ℕ) (j : ℤ) (s : ChainState) (q : KTorus)
    (b : Fin n → Bool) (h : ChainHolds ![p, 1, 0] s)
    (hb : autoHistory (1 / (M : ℝ)) ε n (a₀ + j * (1 / (M : ℝ))) s q b)
    {W : Set (KSigma (7 + 1))} (hW : IsOpen W)
    (hin : ((reusedState (1 / (M : ℝ)) ε n (a₀ + j * (1 / (M : ℝ))) s q b).2,
      reusedFinal (1 / (M : ℝ)) ε n (a₀ + j * (1 / (M : ℝ))) s q b) ∈ W) :
    ∃ U : Set (KSigma (7 + 1)), IsOpen U ∧ (s.2, q) ∈ U ∧ 0 < arenaVolume 7 U
      ∧ ∀ z ∈ U, (autoRun M a₀ ε δ)^[n] z ∈ W := by
  have hU : IsOpen ((autoRun M a₀ ε δ)^[n] ⁻¹' W) :=
    hW.preimage ((continuous_autoRun M a₀ ε δ).iterate n)
  have hmem : (s.2, q) ∈ (autoRun M a₀ ε δ)^[n] ⁻¹' W := by
    show (autoRun M a₀ ε δ)^[n] (s.2, q) ∈ W
    rw [autoRun_iterate hM hε0 hδ hpδ hp1 a₀ n j s q b h hb]
    exact hin
  have hpos : 0 < towerVolume 7 0 ((autoRun M a₀ ε δ)^[n] ⁻¹' W) :=
    IsOpen.measure_pos (μ := towerVolume 7 0) hU ⟨_, hmem⟩
  exact ⟨_, hU, hmem, hpos, fun _ hz => hz⟩

end Stable

end CSD.RecordLayer

end
