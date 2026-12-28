/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.BellLocalityBoundary

/-!
# Which wing's record changes with the remote setting, and where

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP0.4 and SP0.5 (does changing a local
setting change the remote single record; does it change the remote statistics);
`specs/operational-spacetime-architecture.md` §9. No new assumption.

`RecordLayer/BellLocalityBoundary.lean` (UD-494) shows that not both wings' records are
functions of their own setting and the state. The corpus's record rule cuts the fibre
circle into arcs in a fixed order, with the outcomes' weights as lengths
(`RecordLayer/CircleFibre.lean`, `circleCell`). For the four joint outcomes of two wings
that rule is computed here, for the two orders that keep each wing's outcomes together.

* `cdfReadout` — the outcome at the fibre coordinate `u`, order `(+,+), (+,−), (−,+), (−,−)`;
* `cdfReadout_eq_pp`, `_pm`, `_mp`, `_mm` — the four arcs, with the weights as lengths;
* ★★ `cdfReadout_fst_eq` — **in this order wing A's record depends only on wing A's
  marginal weight**;
* `cdfSingletModel`; ★★★ `cdfSingletModel_onticParamIndepA` — **for the singlet, wing A's
  record at a state does not change with wing B's setting**;
* ★★★ `cdfSingletModel_wingB_changes` — **wing B's record does change with wing A's
  setting**: at every `u` in `(P₊₊(a,b), P₊₊(a',b)]` wing B
  reads `−` under `a` and `+` under `a'`; the arc has length `P₊₊(a',b) − P₊₊(a,b)`,
  that is `(a·b − a'·b)/4`;
* `cdfReadoutSwap`, `cdfSingletModelSwap`, ★★★ `cdfSingletModelSwap_onticParamIndepB` —
  **in the other order the roles are exchanged**: wing B's record does not change with
  wing A's setting;
* `seqReadout`, `seqReadout_fst`, ★★★ `cdfReadout_singlet_eq_seqReadout` — **the order that
  keeps wing A's outcomes together is the record formed in two stages, wing A's
  measurement first** (UA-26);
* ★★★ `cdfSingletModel_signals_of_dirac` — **with the fibre coordinate known, the same rule
  signals**: no-signalling belongs to the law of the fibre point.

## What this establishes

1. Changing a local setting **does** change the remote single record, on a set of states of
   positive volume, for one of the two wings.
2. It **does not** change the remote statistics (UD-494).
3. **Which wing is the dependent one is fixed by the order of the arcs.** Both orders give
   the same table and the same statistics, so no record distinguishes them. The order is a
   structure of the record rule that nothing in the corpus fixes. It is the place where a
   preferred order between the two wings' measurements enters the description of the
   single state.

## One record against both (UA-26)

The author's statement (2026-12-27): the underlying record formed on `Σ` when one of two
entangled, physically separate entities is measured is one record against both, not two.
So the two components above are two readings of one record, and the order of the arcs is
not a free convention: `cdfReadout_singlet_eq_seqReadout` shows that the order which keeps
wing A's outcomes together is the record formed in two stages with wing A's measurement
first (`seqReadout`). The first stage reads the fibre coordinate alone; the second cuts
the arc so chosen by wing B's weights given wing A's outcome. Statement 3 above is then:
the wing whose reading depends on the other's setting is the wing measured second.

The author's second statement (2026-12-27): the order is irrelevant; as soon as one is
measured the other is known, so when it is measured it reads the outcome from the record.
What the theorems support: (i) along one axis the second reading is fixed by the first
(`P_st_same_axis`); (ii) for every pair of settings the one record, the fibre point, fixes
both readings (the model is deterministic); (iii) no weight and no statistic depends on the
order. What they qualify: along different axes the second reading is fixed by the record
and the second setting together, not by the first reading alone; and the two orders of the
arcs, though equal in every weight, assign different single outcomes at some states
(`cdfReadout_ne_cdfReadoutSwap`). That is no choice left open: the author's rule is one
rule, "whichever is measured first forms the record and the other reads it", and the two
orders of the arcs are its two cases. Their difference at one fibre point compares the
same state under the other order of measurement, which no single trajectory realises.
For separated measurements "first" is first along the trajectory on `Σ`, not in any
observer's time; nothing a record shows depends on it.

## Is the failure of parameter independence for the single state a problem?

Not for any record: the statistics never change (UD-494, UD-498). It is forced on every
deterministic model with one measure that has the singlet's table (`locality_of_table`).
The one way it would show is through knowledge of the fibre point:
`cdfSingletModel_signals_of_dirac` proves that with the fibre coordinate known the same
rule signals. So no-signalling is a property of the law of the fibre point (Haar, the
volume of compatible preparations, `epistemicMeasure`), not of the rule alone. The same
volume that gives the weights is what keeps the dependence on the other setting from being
a signal.

## Exact scope

* **The rule is computed on the real line coordinate `u`**, with the arcs `(lo, lo + w]` of
  `circleCell`. That `basinModel` (UD-494) with a given reindexing is this model is not
  proved: it needs the order induced by the reindexing and the dilated vector's weights.
* Two orders out of the 24. In an order that interleaves a wing's outcomes both wings'
  records can depend on the remote setting; that is not worked out.
* Statement 3 is a property of the record rule as the corpus has it. Whether the dynamics
  that forms the record fixes the order is open (BACKLOG #448).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448;
`specs/operational-spacetime-architecture.md` (§9);
`specs/unified-record-spacetime-plan.md` (UA-26, UD-493, UD-494, UD-495, UD-496);
`RecordLayer/BellLocalityBoundary.lean` (`localChain_bell_locality`);
`RecordLayer/LocalityClassification.lean` (`OnticParamIndepA`, `OnticParamIndepB`);
`RecordLayer/CircleFibre.lean` (`circleCell`); `LF3/Singlet/Kernel.lean` (`P_st`,
`marginal_a_eq_half`, `marginal_b_eq_half`).
-/

@[expose] public section

noncomputable section

open CSD.LF3

namespace CSD.RecordLayer

/-- **The outcome at the fibre coordinate `u`**, for weights `w` in the order
`(+,+), (+,−), (−,+), (−,−)`. -/
def cdfReadout (w : Fin 4 → ℝ) (u : ℝ) : Sign × Sign :=
  if u ≤ w 0 then (Sign.plus, Sign.plus)
  else if u ≤ w 0 + w 1 then (Sign.plus, Sign.minus)
  else if u ≤ w 0 + w 1 + w 2 then (Sign.minus, Sign.plus)
  else (Sign.minus, Sign.minus)

theorem cdfReadout_eq_pp {w : Fin 4 → ℝ} {u : ℝ} :
    cdfReadout w u = (Sign.plus, Sign.plus) ↔ u ≤ w 0 := by
  unfold cdfReadout
  split_ifs <;> simp <;> linarith

theorem cdfReadout_eq_pm {w : Fin 4 → ℝ} {u : ℝ} :
    cdfReadout w u = (Sign.plus, Sign.minus) ↔ w 0 < u ∧ u ≤ w 0 + w 1 := by
  unfold cdfReadout
  split_ifs <;> simp <;> first | (intros; linarith) | (constructor <;> linarith)

theorem cdfReadout_eq_mp {w : Fin 4 → ℝ} {u : ℝ} (h1 : 0 ≤ w 1) :
    cdfReadout w u = (Sign.minus, Sign.plus) ↔ w 0 + w 1 < u ∧ u ≤ w 0 + w 1 + w 2 := by
  unfold cdfReadout
  split_ifs <;> simp <;> first | (intros; linarith) | (constructor <;> linarith)

theorem cdfReadout_eq_mm {w : Fin 4 → ℝ} {u : ℝ} (h1 : 0 ≤ w 1) (h2 : 0 ≤ w 2) :
    cdfReadout w u = (Sign.minus, Sign.minus) ↔ w 0 + w 1 + w 2 < u := by
  unfold cdfReadout
  split_ifs <;> simp <;> linarith

/-- Wing A reads `+` exactly below its marginal weight. -/
theorem cdfReadout_fst {w : Fin 4 → ℝ} {u : ℝ} (h1 : 0 ≤ w 1) :
    (cdfReadout w u).1 = Sign.plus ↔ u ≤ w 0 + w 1 := by
  unfold cdfReadout
  split_ifs <;> simp <;> linarith

/-- ★★ **Wing A's record depends only on wing A's marginal weight.** -/
theorem cdfReadout_fst_eq {w w' : Fin 4 → ℝ} (u : ℝ) (h1 : 0 ≤ w 1) (h1' : 0 ≤ w' 1)
    (h : w 0 + w 1 = w' 0 + w' 1) : (cdfReadout w u).1 = (cdfReadout w' u).1 := by
  have a := cdfReadout_fst (w := w) (u := u) h1
  have b := cdfReadout_fst (w := w') (u := u) h1'
  rw [h] at a
  have key := a.trans b.symm
  cases h3 : (cdfReadout w u).1 <;> cases h4 : (cdfReadout w' u).1 <;>
    first | rfl | (rw [h3, h4] at key; simp at key)

/-- Wing B reads `−` on the second arc and `+` on the first. -/
theorem cdfReadout_snd_changes {w w' : Fin 4 → ℝ} {u : ℝ} (hu : w 0 < u) (hu' : u ≤ w' 0)
    (hle : u ≤ w 0 + w 1) :
    (cdfReadout w u).2 = Sign.minus ∧ (cdfReadout w' u).2 = Sign.plus := by
  constructor
  · simp [cdfReadout, not_le.2 hu, hle]
  · simp [cdfReadout, hu']

/-- The singlet's weights at a pair of settings, in the order `(+,+), (+,−), (−,+), (−,−)`. -/
def singletWeights (C : MeasurementContext) : Fin 4 → ℝ :=
  ![P_st C.a C.b Sign.plus Sign.plus, P_st C.a C.b Sign.plus Sign.minus,
    P_st C.a C.b Sign.minus Sign.plus, P_st C.a C.b Sign.minus Sign.minus]

/-- **The singlet read by the arcs in the order that keeps wing A's outcomes together.** -/
def cdfSingletModel : SharedContextOutcomeMaps ℝ :=
  ⟨fun C u => cdfReadout (singletWeights C) u⟩

theorem singletWeights_marginalA (C : MeasurementContext) :
    singletWeights C 0 + singletWeights C 1 = 1 / 2 := by
  have h := marginal_a_eq_half C.a C.b Sign.plus
  rw [Sign.sum_univ] at h
  simpa [singletWeights] using h

/-- ★★★ **For the singlet, in this order, wing A's record at a state does not change with
wing B's setting.** -/
theorem cdfSingletModel_onticParamIndepA : OnticParamIndepA cdfSingletModel := by
  intro a b b' u
  refine cdfReadout_fst_eq u ?_ ?_ ?_
  · simpa [singletWeights] using P_st_nonneg a b Sign.plus Sign.minus
  · simpa [singletWeights] using P_st_nonneg a b' Sign.plus Sign.minus
  · rw [singletWeights_marginalA, singletWeights_marginalA]

/-- ★★★ **Wing B's record does change with wing A's setting**, on an arc of length
`P₊₊(a',b) − P₊₊(a,b)`. -/
theorem cdfSingletModel_wingB_changes {a a' b : DetectorSetting} {u : ℝ}
    (hu : P_st a b Sign.plus Sign.plus < u) (hu' : u ≤ P_st a' b Sign.plus Sign.plus) :
    (cdfSingletModel.F ⟨a, b⟩ u).2 = Sign.minus
      ∧ (cdfSingletModel.F ⟨a', b⟩ u).2 = Sign.plus := by
  have hm := singletWeights_marginalA ⟨a, b⟩
  have hm' := singletWeights_marginalA ⟨a', b⟩
  have hn : 0 ≤ singletWeights ⟨a', b⟩ 1 := by
    simpa [singletWeights] using P_st_nonneg a' b Sign.plus Sign.minus
  have e0 : singletWeights ⟨a, b⟩ 0 = P_st a b Sign.plus Sign.plus := rfl
  have e0' : singletWeights ⟨a', b⟩ 0 = P_st a' b Sign.plus Sign.plus := rfl
  refine cdfReadout_snd_changes (w := singletWeights ⟨a, b⟩) (w' := singletWeights ⟨a', b⟩)
    (by rw [e0]; exact hu) (by rw [e0']; exact hu') ?_
  rw [hm]
  linarith

/-- The length of that arc: a quarter of the change of `a · b`. -/
theorem P_st_pp_sub (a a' b : DetectorSetting) :
    P_st a' b Sign.plus Sign.plus - P_st a b Sign.plus Sign.plus
      = (dotR a b - dotR a' b) / 4 := by
  simp only [P_st, Sign.val_plus]
  ring

/-- **The other order**: `(+,+), (−,+), (+,−), (−,−)`, which keeps wing B's outcomes
together. The weights are still given in the order `(+,+), (+,−), (−,+), (−,−)`. -/
def cdfReadoutSwap (w : Fin 4 → ℝ) (u : ℝ) : Sign × Sign :=
  if u ≤ w 0 then (Sign.plus, Sign.plus)
  else if u ≤ w 0 + w 2 then (Sign.minus, Sign.plus)
  else if u ≤ w 0 + w 2 + w 1 then (Sign.plus, Sign.minus)
  else (Sign.minus, Sign.minus)

theorem cdfReadoutSwap_snd {w : Fin 4 → ℝ} {u : ℝ} (h2 : 0 ≤ w 2) :
    (cdfReadoutSwap w u).2 = Sign.plus ↔ u ≤ w 0 + w 2 := by
  unfold cdfReadoutSwap
  split_ifs <;> simp <;> linarith

/-- **The singlet read by the arcs in the order that keeps wing B's outcomes together.** -/
def cdfSingletModelSwap : SharedContextOutcomeMaps ℝ :=
  ⟨fun C u => cdfReadoutSwap (singletWeights C) u⟩

theorem singletWeights_marginalB (C : MeasurementContext) :
    singletWeights C 0 + singletWeights C 2 = 1 / 2 := by
  have h := marginal_b_eq_half C.a C.b Sign.plus
  rw [Sign.sum_univ] at h
  simpa [singletWeights] using h

/-- ★★★ **In the other order the roles are exchanged**: wing B's record at a state does not
change with wing A's setting. -/
theorem cdfSingletModelSwap_onticParamIndepB : OnticParamIndepB cdfSingletModelSwap := by
  intro a a' b u
  have h2 : 0 ≤ singletWeights ⟨a, b⟩ 2 := by
    simpa [singletWeights] using P_st_nonneg a b Sign.minus Sign.plus
  have h2' : 0 ≤ singletWeights ⟨a', b⟩ 2 := by
    simpa [singletWeights] using P_st_nonneg a' b Sign.minus Sign.plus
  have p := cdfReadoutSwap_snd (w := singletWeights ⟨a, b⟩) (u := u) h2
  have q := cdfReadoutSwap_snd (w := singletWeights ⟨a', b⟩) (u := u) h2'
  rw [singletWeights_marginalB] at p q
  have key := p.trans q.symm
  show (cdfReadoutSwap (singletWeights ⟨a, b⟩) u).2
    = (cdfReadoutSwap (singletWeights ⟨a', b⟩) u).2
  cases h3 : (cdfReadoutSwap (singletWeights ⟨a, b⟩) u).2 <;>
    cases h4 : (cdfReadoutSwap (singletWeights ⟨a', b⟩) u).2 <;>
    first | rfl | (rw [h3, h4] at key; simp at key)

/-! ### One record against both: the order of the arcs is the order of formation (UA-26) -/

/-- **The record formed in two stages, wing A's measurement first.** The first stage cuts the
fibre coordinate by wing A's weights `1/2, 1/2`, which involve no setting of wing B. The
second stage cuts the arc so chosen by wing B's weights given wing A's outcome,
`2 P(s, +)` and `2 P(s, −)`. -/
def seqReadout (a b : DetectorSetting) (u : ℝ) : Sign × Sign :=
  if u ≤ 1 / 2 then
    (Sign.plus, if 2 * u ≤ 2 * P_st a b Sign.plus Sign.plus then Sign.plus else Sign.minus)
  else
    (Sign.minus,
      if 2 * (u - 1 / 2) ≤ 2 * P_st a b Sign.minus Sign.plus then Sign.plus else Sign.minus)

/-- The first stage reads the fibre coordinate alone. -/
theorem seqReadout_fst (a b : DetectorSetting) (u : ℝ) :
    (seqReadout a b u).1 = if u ≤ 1 / 2 then Sign.plus else Sign.minus := by
  unfold seqReadout
  split_ifs <;> rfl

/-- ★★★ **The arcs in the order that keeps wing A's outcomes together are the record formed
in two stages with wing A's measurement first.** -/
theorem cdfReadout_singlet_eq_seqReadout (a b : DetectorSetting) (u : ℝ) :
    cdfReadout (singletWeights ⟨a, b⟩) u = seqReadout a b u := by
  have hm := singletWeights_marginalA ⟨a, b⟩
  have h1 : 0 ≤ singletWeights ⟨a, b⟩ 1 := by
    simpa [singletWeights] using P_st_nonneg a b Sign.plus Sign.minus
  have e0 : singletWeights ⟨a, b⟩ 0 = P_st a b Sign.plus Sign.plus := rfl
  have e2 : singletWeights ⟨a, b⟩ 2 = P_st a b Sign.minus Sign.plus := rfl
  unfold cdfReadout seqReadout
  rw [← e0, ← e2]
  split_ifs <;> first | rfl | (exfalso; linarith)

/-- ★★ **The two orders give the same weights and different single outcomes.** At a fibre
coordinate above the first arc and inside both second arcs, the order that keeps wing A's
outcomes together reads `(+, −)` and the other order reads `(−, +)`. -/
theorem cdfReadout_ne_cdfReadoutSwap {w : Fin 4 → ℝ} {u : ℝ} (h0 : w 0 < u)
    (h1 : u ≤ w 0 + w 1) (h2 : u ≤ w 0 + w 2) :
    cdfReadout w u = (Sign.plus, Sign.minus) ∧ cdfReadoutSwap w u = (Sign.minus, Sign.plus) := by
  constructor
  · simp [cdfReadout, not_le.2 h0, h1]
  · simp [cdfReadoutSwap, not_le.2 h0, h2]

/-- ★★ **Measured along one axis the second reading is fixed by the first**: the weights of
equal outcomes vanish, so the record is `(+, −)` or `(−, +)`. -/
theorem P_st_same_axis (a : DetectorSetting) (s : Sign) : P_st a a s s = 0 := by
  have h : dotR a a = 1 := by
    have := a.sum_sq_components_eq_one
    simpa [dotR, pow_two, Fin.sum_univ_three] using this
  cases s <;> simp [P_st, Sign.val_plus, Sign.val_minus, h]

/-- ★★★ **No-signalling belongs to the law of the fibre point, not to the rule alone.** If
the fibre coordinate were known to be `u`, in the arc where wing B's reading changes with
wing A's setting, wing B's statistics would change with wing A's setting: the model would
signal. -/
theorem cdfSingletModel_signals_of_dirac {a a' b : DetectorSetting} {u : ℝ}
    (hu : P_st a b Sign.plus Sign.plus < u) (hu' : u ≤ P_st a' b Sign.plus Sign.plus) :
    ¬ OperationalNoSignalling (MeasureTheory.Measure.dirac u) cdfSingletModel := by
  intro h
  obtain ⟨h1, h2⟩ := cdfSingletModel_wingB_changes hu hu'
  have h3 := h.2 a a' b Sign.plus
  have m1 : u ∉ {l : ℝ | cdfSingletModel.wingB ⟨a, b⟩ l = Sign.plus} := by
    intro hm
    have hm' : (cdfSingletModel.F ⟨a, b⟩ u).2 = Sign.plus := hm
    rw [h1] at hm'
    exact absurd hm' (by decide)
  have m2 : u ∈ {l : ℝ | cdfSingletModel.wingB ⟨a', b⟩ l = Sign.plus} := h2
  rw [MeasureTheory.Measure.dirac_apply, MeasureTheory.Measure.dirac_apply,
    Set.indicator_of_notMem m1, Set.indicator_of_mem m2] at h3
  simp at h3

end CSD.RecordLayer

end
