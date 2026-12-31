/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.OnticInfluence
public import CsdLean4.RecordLayer.ChainHistories
public import CsdLean4.RecordLayer.ResetChain
public import CsdLean4.SigmaLayer.Equivariance

/-!
# What a record tells about the fibre point, and when that is a signal

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP0; BACKLOG #448, item (3);
`specs/operational-spacetime-architecture.md` §9, §11.2. Assumption used by the last
theorem's reading: UA-28 (the author's decision, 2026-12-31).

`RecordLayer/OnticInfluence.lean` (UD-502) shows that with the fibre coordinate known the
singlet's record rule signals, so no-signalling rests on the law of the fibre point. The row
owed "a theorem that no admissible operation prepares or learns the fibre point". **That
statement is false as worded, and this module proves what is true in its place.**

A record is a function of the fibre point, so it tells where the fibre point is: in the arc
of that outcome. Whether this can be used depends on one thing, the fibre point of the next
record.

* `cdfSingletModel_wingA_plus_iff` — wing A reads `+` exactly at fibre coordinates
  `u ≤ 1/2`, whatever the two settings. So an earlier `+` at wing A on a fibre coordinate
  uniform on `(0, 1]` leaves it uniform on `(0, 1/2]`.
* `cdfSingletModel_wingB_plus_inter` — on that arc wing B reads `+` exactly on
  `(0, P₊₊(a, b)]`.
* ★★★ `cdfSingletModel_signals_of_prior_record` — **the same fibre coordinate read again:
  the rule signals.** With the law of the fibre coordinate the volume on `(0, 1/2]`, wing
  B's weight of `+` is `P₊₊(a, b) = (1 − a·b)/4` out of `1/2`, which changes with wing A's
  setting whenever `a·b ≠ a'·b`.
* ★★★ `no_signalling_of_new_fibre_point` — **a new fibre point: no earlier record helps.** If
  the fibre point of this record is independent of everything earlier (the product law
  `ν ⊗ μ`), then for every event `E` of the earlier records, on which the wings may choose
  their settings, each wing's statistics do not change with the other's setting.
* ★★★ `no_signalling_of_pairs_fibre_point` — **the unknown microstate comes with the pair
  (UA-28).** The apparatus's state `ω` is whatever its earlier records left, with any law;
  the rule of this record `S ω` and both wings' settings may depend on it. If the pair's
  fibre point is independent of `ω` and each rule `S ω` does not signal under its law,
  then on every event of the apparatus's state neither wing's statistics change with the
  other's choice of setting.
* ★★★ `record_knowledge_of_fibre_point` — these with the corpus's own statements on
  the two cases: the isolated flow leaves the fibre point's law alone
  (`epistemicMeasure_equivariant`); runs with a new pointer each have a product law
  (`volume_chainHistory`); runs with the one pointer reset are fixed by its first angle, two
  `Yes` in a row having volume `(L(2p − 1) − ε)/32` (`volume_resetHistory_yes_yes`), and the
  count of `Yes` within `1` of `n p` (`resetHistory_yesCount`); with the coordinate known
  exactly the rule signals (`cdfSingletModel_signals_of_dirac`).

## What this establishes

1. **A record does give knowledge of the fibre point**: the arc of its outcome. Nothing
   forbids that, and the corpus's reset and reused pointers show it in the dynamics: the
   later outcomes are fixed by the first angle.
2. **Independence is sufficient for no-signalling with earlier records** (second and third
   theorems), **and one dependent law signals** (first theorem: the same coordinate read
   again). **No equivalence is proved, and none holds as stated**: what no-signalling on
   every event of the earlier records needs is that the conditional law of the fibre
   point, given those records, does not signal; independence is one way to have that.
   That characterisation is `history_rect_eq_iff_conditional` of
   `RecordLayer/PreparationIndependence.lean` (UD-545), with a correlated preparation
   that does not signal (`correlated_preparation_no_signalling`). An earlier version of this header said "equivalent"; that was stronger than the
   theorems.
3. So what protects causality here is a condition on the law of the fibre point of the
   record being formed, not a limit on operations. The corpus has both kinds of run: new
   pointers, with a product law (`ChainHistories.lean`), and the reset or reused pointer
   of the author's direction of 2026-12-17 (`ReusedPointer.lean`), whose runs on one
   system are related. The author's decisions below say which applies where.

## Exact scope

* **The first theorem is on the real coordinate `u` of `cdfSingletModel`**, for the earlier
  record "wing A read `+`" and the same coordinate read again. A pointer that has been reset
  or reused has its angle turned by a known amount between runs; the four-outcome rule for a
  turned angle is not computed. The two-outcome case is `ResetChain.lean`.
* **The second theorem assumes the product law.** It does not say when the dynamics gives
  one. That is the open question below.
* **Not shown: that a Bell record read by a reused pointer signals in a flow of the
  corpus.** The two-wing arena of `LF6` has one measurement on each wing and no second run.
  The first theorem says what the record rule gives if the coordinate is read again.
* **The third theorem asks that the two events compared are measurable**, and it assumes
  the independence of the pair's fibre point from the apparatus (UA-28). It does not
  derive that from a flow.

## The author's decisions (2026-12-31)

1. **A second reading with the same apparatus reads the same record again.** The earlier
   microstate is known from the earlier measurement; the apparatus has changed a little;
   the result is probably the same, because the underlying microstate is not changing. So
   the fibre points of repeat readings of one system are related, and independence is not
   asked of them. This is the reused pointer of 2026-12-17.
2. **For a new entangled pair read with a used apparatus, the unknown microstate that
   fixes the outcome comes with the pair (UA-28).** Then the third theorem applies: what
   the earlier records tell about the apparatus is no signal. The first theorem is the
   case UA-28 excludes: the pair's outcome fixed by a coordinate already read.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #445;
`specs/operational-spacetime-architecture.md` (§9, §11.2);
`specs/lorentzian-causality-programme.md` (§6);
`specs/unified-record-spacetime-plan.md` (UA-24, UA-26, UA-28, UD-502, UD-542, UD-543);
`RecordLayer/OnticInfluence.lean` (`cdfSingletModel`, `cdfSingletModel_signals_of_dirac`);
`RecordLayer/ChainHistories.lean` (`volume_chainHistory`); `RecordLayer/ResetChain.lean`
(`volume_resetHistory_yes_yes`, `resetHistory_yesCount`); `RecordLayer/ReusedPointer.lean`;
`SigmaLayer/Equivariance.lean` (`epistemicMeasure_equivariant`);
`LF3/OperationalNoSignalling.lean` (`OperationalNoSignalling`).
-/

@[expose] public section

noncomputable section

open CSD.LF3 MeasureTheory Set

namespace CSD.RecordLayer

/-! ### The same fibre coordinate read again -/

/-- Wing A reads `+` exactly at fibre coordinates `u ≤ 1/2`, whatever the settings. -/
theorem cdfSingletModel_wingA_plus_iff (a b : DetectorSetting) (u : ℝ) :
    (cdfSingletModel.F ⟨a, b⟩ u).1 = Sign.plus ↔ u ≤ 1 / 2 := by
  have h1 : 0 ≤ singletWeights ⟨a, b⟩ 1 := by
    simpa [singletWeights] using P_st_nonneg a b Sign.plus Sign.minus
  have h := cdfReadout_fst (w := singletWeights ⟨a, b⟩) (u := u) h1
  rw [singletWeights_marginalA] at h
  exact h

/-- On the arc `(0, 1/2]` wing B reads `+` exactly on `(0, P₊₊(a, b)]`. -/
theorem cdfSingletModel_wingB_plus_inter (a b : DetectorSetting) :
    {u : ℝ | cdfSingletModel.wingB ⟨a, b⟩ u = Sign.plus} ∩ Ioc 0 (1 / 2)
      = Ioc 0 (P_st a b Sign.plus Sign.plus) := by
  have hm := singletWeights_marginalA ⟨a, b⟩
  have h1 : 0 ≤ singletWeights ⟨a, b⟩ 1 := by
    simpa [singletWeights] using P_st_nonneg a b Sign.plus Sign.minus
  have e0 : singletWeights ⟨a, b⟩ 0 = P_st a b Sign.plus Sign.plus := rfl
  ext u
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc]
  constructor
  · rintro ⟨hB, h0, hu⟩
    refine ⟨h0, ?_⟩
    by_contra hlt
    have hlt' : singletWeights ⟨a, b⟩ 0 < u := by rw [e0]; exact not_le.1 hlt
    have hpm : cdfReadout (singletWeights ⟨a, b⟩) u = (Sign.plus, Sign.minus) :=
      cdfReadout_eq_pm.2 ⟨hlt', by rw [hm]; exact hu⟩
    have hB' : (cdfReadout (singletWeights ⟨a, b⟩) u).2 = Sign.plus := hB
    rw [hpm] at hB'
    exact absurd hB' (by decide)
  · rintro ⟨h0, hu⟩
    have hpp : cdfReadout (singletWeights ⟨a, b⟩) u = (Sign.plus, Sign.plus) :=
      cdfReadout_eq_pp.2 (by rw [e0]; exact hu)
    refine ⟨?_, h0, by linarith⟩
    show (cdfReadout (singletWeights ⟨a, b⟩) u).2 = Sign.plus
    rw [hpp]

/-- ★★★ **The same fibre coordinate read again: the rule signals.** Let the fibre coordinate
have the law it has after an earlier record "wing A read `+`": the volume on `(0, 1/2]`
(`cdfSingletModel_wingA_plus_iff`). Then wing B's weight of `+` is `(1 − a·b)/4`, and it
changes with wing A's setting. -/
theorem cdfSingletModel_signals_of_prior_record {a a' b : DetectorSetting}
    (h : dotR a b ≠ dotR a' b) :
    ¬ OperationalNoSignalling ((volume : Measure ℝ).restrict (Ioc 0 (1 / 2)))
      cdfSingletModel := by
  intro hns
  have h3 := hns.2 a a' b Sign.plus
  rw [Measure.restrict_apply' measurableSet_Ioc, Measure.restrict_apply' measurableSet_Ioc,
    cdfSingletModel_wingB_plus_inter, cdfSingletModel_wingB_plus_inter, Real.volume_Ioc,
    Real.volume_Ioc, sub_zero, sub_zero,
    ENNReal.ofReal_eq_ofReal_iff (P_st_nonneg a b Sign.plus Sign.plus)
      (P_st_nonneg a' b Sign.plus Sign.plus)] at h3
  simp only [P_st, Sign.val_plus] at h3
  exact h (by linarith)

/-! ### A new fibre point -/

/-- ★★★ **A new fibre point: no earlier record helps.** `Ω` holds whatever was recorded
before, with any law `ν`; the fibre point of this record has the law `μ` and is independent
of it. If the rule does not signal under `μ`, then on every event `E` of the earlier
records each wing's statistics are the same for both settings of the other wing. The
settings may be chosen from `E`. -/
theorem no_signalling_of_new_fibre_point {Ω Λ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Λ] (ν : Measure Ω) (μ : Measure Λ) [SFinite μ]
    {S : SharedContextOutcomeMaps Λ} (h : OperationalNoSignalling μ S) (E : Set Ω) :
    (∀ (a : DetectorSetting) (b b' : DetectorSetting) (s : Sign),
        (ν.prod μ) (E ×ˢ {l | S.wingA ⟨a, b⟩ l = s})
          = (ν.prod μ) (E ×ˢ {l | S.wingA ⟨a, b'⟩ l = s}))
      ∧ ∀ (a a' : DetectorSetting) (b : DetectorSetting) (t : Sign),
        (ν.prod μ) (E ×ˢ {l | S.wingB ⟨a, b⟩ l = t})
          = (ν.prod μ) (E ×ˢ {l | S.wingB ⟨a', b⟩ l = t}) := by
  refine ⟨fun a b b' s => ?_, fun a a' b t => ?_⟩
  · rw [Measure.prod_prod, Measure.prod_prod, h.1 a b b' s]
  · rw [Measure.prod_prod, Measure.prod_prod, h.2 a a' b t]

/-! ### The unknown microstate comes with the pair -/

/-- ★★★ **The unknown microstate comes with the pair (UA-28): a used apparatus gives no
signal.** `Ω` holds the apparatus's state, whatever its earlier records left, with any law
`ν`. The rule of this record `S ω` and the settings of both wings may depend on that state.
The pair's fibre point has the law `μ` and is independent of the apparatus. If each rule
`S ω` does not signal under `μ`, then on every event `E` of the apparatus's state each
wing's statistics are the same for both ways the other wing may choose its setting. The two
events compared are assumed measurable. -/
theorem no_signalling_of_pairs_fibre_point {Ω Λ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Λ] (ν : Measure Ω) (μ : Measure Λ) [SFinite μ]
    (S : Ω → SharedContextOutcomeMaps Λ) (h : ∀ ω, OperationalNoSignalling μ (S ω))
    (E : Set Ω) :
    (∀ (a b b' : Ω → DetectorSetting) (s : Sign),
        MeasurableSet {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingA ⟨a p.1, b p.1⟩ p.2 = s} →
        MeasurableSet {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingA ⟨a p.1, b' p.1⟩ p.2 = s} →
        (ν.prod μ) {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingA ⟨a p.1, b p.1⟩ p.2 = s}
          = (ν.prod μ) {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingA ⟨a p.1, b' p.1⟩ p.2 = s})
      ∧ ∀ (a a' b : Ω → DetectorSetting) (t : Sign),
        MeasurableSet {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingB ⟨a p.1, b p.1⟩ p.2 = t} →
        MeasurableSet {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingB ⟨a' p.1, b p.1⟩ p.2 = t} →
        (ν.prod μ) {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingB ⟨a p.1, b p.1⟩ p.2 = t}
          = (ν.prod μ) {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingB ⟨a' p.1, b p.1⟩ p.2 = t} := by
  have key : ∀ (P : Ω → Λ → Prop) (ω : Ω), ω ∈ E →
      Prod.mk ω ⁻¹' {p : Ω × Λ | p.1 ∈ E ∧ P p.1 p.2} = {l | P ω l} := by
    intro P ω hω
    ext l
    exact ⟨fun hl => hl.2, fun hl => ⟨hω, hl⟩⟩
  have key0 : ∀ (P : Ω → Λ → Prop) (ω : Ω), ω ∉ E →
      Prod.mk ω ⁻¹' {p : Ω × Λ | p.1 ∈ E ∧ P p.1 p.2} = ∅ := by
    intro P ω hω
    ext l
    exact ⟨fun hl => absurd hl.1 hω, fun hl => absurd hl (notMem_empty l)⟩
  refine ⟨fun a b b' s hm hm' => ?_, fun a a' b t hm hm' => ?_⟩
  · rw [Measure.prod_apply hm, Measure.prod_apply hm']
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ E
    · rw [key (fun ω l => (S ω).wingA ⟨a ω, b ω⟩ l = s) ω hω,
        key (fun ω l => (S ω).wingA ⟨a ω, b' ω⟩ l = s) ω hω]
      exact (h ω).1 (a ω) (b ω) (b' ω) s
    · rw [key0 (fun ω l => (S ω).wingA ⟨a ω, b ω⟩ l = s) ω hω,
        key0 (fun ω l => (S ω).wingA ⟨a ω, b' ω⟩ l = s) ω hω]
  · rw [Measure.prod_apply hm, Measure.prod_apply hm']
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ E
    · rw [key (fun ω l => (S ω).wingB ⟨a ω, b ω⟩ l = t) ω hω,
        key (fun ω l => (S ω).wingB ⟨a' ω, b ω⟩ l = t) ω hω]
      exact (h ω).2 (a ω) (a' ω) (b ω) t
    · rw [key0 (fun ω l => (S ω).wingB ⟨a ω, b ω⟩ l = t) ω hω,
        key0 (fun ω l => (S ω).wingB ⟨a' ω, b ω⟩ l = t) ω hω]

/-! ### The assembly -/

/-- ★★★ **What a record tells about the fibre point, and when that is a signal.** Each
conjunct is the statement of the theorem named in the header, taken as it stands. -/
theorem record_knowledge_of_fibre_point :
    (type_of% @cdfSingletModel_wingA_plus_iff)
    ∧ (type_of% @cdfSingletModel_signals_of_prior_record)
    ∧ (type_of% @cdfSingletModel_signals_of_dirac)
    ∧ (type_of% @no_signalling_of_new_fibre_point)
    ∧ (type_of% @no_signalling_of_pairs_fibre_point)
    ∧ (type_of% @CSD.SigmaLayer.epistemicMeasure_equivariant)
    ∧ (type_of% @volume_chainHistory)
    ∧ (type_of% @volume_resetHistory_yes_yes)
    ∧ (type_of% @resetHistory_yesCount) :=
  ⟨@cdfSingletModel_wingA_plus_iff,
    @cdfSingletModel_signals_of_prior_record,
    @cdfSingletModel_signals_of_dirac,
    @no_signalling_of_new_fibre_point,
    @no_signalling_of_pairs_fibre_point,
    @CSD.SigmaLayer.epistemicMeasure_equivariant,
    @volume_chainHistory,
    @volume_resetHistory_yes_yes,
    @resetHistory_yesCount⟩

end CSD.RecordLayer

end
