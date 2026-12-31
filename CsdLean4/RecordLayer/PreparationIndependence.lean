/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FibrePointKnowledge
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Independence of an incoming pair from the apparatus's history: what it needs and gives

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), task LC1; BACKLOG
#449; `specs/lorentzian-causality-programme.md` §6, M7, §9. Assumption examined: UA-28 (the
unknown microstate comes with the pair). No new assumption.

`Ω` is everything a later record can be conditioned on or chosen from: the apparatus, the
environment's accessible part, the earlier records and the devices that choose the
settings. `Λ` is the incoming pair's fibre point. A preparation is a joint law on `Ω × Λ`,
written `ν ⊗ₘ κ`: `ν` the law of the history, `κ ω` the conditional law of the fibre point
given the history `ω`. No law is added at each measurement: `ν ⊗ₘ κ` is the law of one
initial microstate carried by the flow.

## Independence, as a statement about events

* `PrepIndependent π` — for all measurable `E ⊆ Ω`, `A ⊆ Λ`:
  `π (E × A) · π(all) = π (E × Λ) · π (Ω × A)`; `prepIndependent_prod` (a product law has
  it), `PrepIndependent.eq_prod` (a probability law that has it is the product of its
  marginals).

## What the dynamics gives

* ★★★ `prepared_pair_independent_of_history` — **a product law stays a product law** when
  the history moves by any measurable map of its own and the fibre point moves by a map
  that may depend on the history and preserves the fibre's law for almost every history.
* ★★ `turned_fibre_independent_of_history` — in particular a fibre point with an invariant
  law, turned by an amount read off the history, stays independent of the history.
* ★★ `refreshed_fibre_independent_of_read_coordinate` — a coordinate that has been read,
  with any joint law with the history, added to an unread invariant coordinate: the sum is
  independent of the history and of the coordinate that was read.
* ★★★ `fibre_function_of_history_zero_one` — **the limit of that.** If the fibre point is a
  function of the history and is independent of it, every event of the fibre point has
  probability `0` or `1`. A deterministic flow cannot make a coordinate new again out of
  what the history already holds.

## What no-signalling needs

* ★★★ `conditional_fibre_law_no_signalling` — **the sufficient condition, in its weakest
  form**: if for almost every history the conditional law of the fibre point does not
  signal for the rule in force at that history, then on every event of the history, with
  the settings chosen from the history, neither wing's statistics change with the other's
  choice.
* ★★★ `history_rect_eq_iff_conditional` — **and it is necessary**: for two outcome events
  `A`, `A'`, the joint law gives `E × A` and `E × A'` equal weight for every event `E` of
  the history exactly when the conditional law gives `A` and `A'` equal weight for almost
  every history.
* ★★★ `signalling_advantage_le_preparation_error` — **stability**: if the conditional law
  is within `ε` of a law that does not tell `A` from `A'`, on those two events, then the
  weights of `E × A` and `E × A'` differ by at most `2 ε ν(E)`.

## Independence is not necessary

* `windowLaw c` — the volume on `(c, 1 − c]`; ★★ `cdfSingletModel_noSignalling_window` —
  for `c ≤ 1/2` the singlet's rule does not signal under it. `c = 0` is the law of
  `FibrePointKnowledge.lean`.
* ★★★ `correlated_preparation_no_signalling` — **a correlated preparation that does not
  signal.** The earlier record is a bit; the fibre coordinate has the law `windowLaw 0`
  after one value and `windowLaw (1/4)` after the other. The joint law is not independent,
  each conditional law does not signal, and so no event of the earlier record gives a
  signal, for all settings.

## The same coordinate read again, as a preparation

* ★★★ `reused_fibre_signalling_obstruction` — the joint law in which the new pair's fibre
  coordinate **is** the earlier pair's (uniform on `(0, 1]`, on the diagonal), with the
  event "wing A read `+` in the earlier run": wing B's weight of `+` on that event is
  `(1 − a·b)/4`, so it changes with wing A's setting.
* ★★★ `preparation_independence_status` — the assembly.

## The position of UA-28 (the report of LC1)

* **Not derived** from the existing assumptions alone. It follows from two things that are
  assumptions: one initial law of product form between the history and the coordinate the
  pair will carry (UA-2 gives the product of the base's and the fibre's laws for one
  preparation; a product across the history and a later pair is a further statement), and
  that the history does not read that coordinate before the measurement. Given those,
  `prepared_pair_independent_of_history` gives UA-28 at the time of measurement.
* **Sufficient** as a physical principle (`no_signalling_of_pairs_fibre_point`; it is the
  case of `conditional_fibre_law_no_signalling` with a constant conditional law).
* **Stronger than necessary.** The exact condition is on the conditional law
  (`history_rect_eq_iff_conditional`); `correlated_preparation_no_signalling` is a
  preparation that fails independence and meets it.
* **Not insufficient**, for the rules treated: with it, no event of the history signals.
* **Not contradicted by a construction of the corpus.** The reset and reused pointers
  (`ResetChain.lean`, `ReusedPointer.lean`) reuse the apparatus's own pointer angle on
  successive carriers; they have no Bell record and no second wing, and the coordinate
  reused is the apparatus's, which UA-28 leaves free. `reused_fibre_signalling_obstruction`
  is the preparation UA-28 excludes.

## Exact scope

* **The stability bound is for two events and a pointwise `ε`.** It is not a bound in total
  variation integrated over the history, and `ε` is the same for every history.
* **`history_rect_eq_iff_conditional` is for fixed outcome events.** For each pair of
  settings the exceptional set of histories has measure zero; over uncountably many
  settings no single exceptional set is produced.
* **The correlated preparation keeps no-signalling, not the singlet's table.** Under
  `windowLaw (1/4)` wing B's weight of `+` is `1/4` of a total `1/2` for every setting, but
  the joint table is not the singlet's. Which conditional laws keep the table is not
  treated.
* **The dynamics statements are about laws and maps, not about a flow of the corpus.** No
  energy is exhibited that prepares a pair from an unread coordinate; "the history does not
  read the coordinate" is the hypothesis that the history's map is of the history alone.
* **Approximate independence from mixing is not derived.** What is proved is exact
  independence from an unread invariant coordinate, and the stability bound that turns a
  closeness `ε`, however obtained, into a bound on the advantage.
* **`fibre_function_of_history_zero_one` is for the complete history.** A coordinate that
  is a function of the history and of something the history does not hold is covered by
  `refreshed_fibre_independent_of_read_coordinate` instead.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #448,
#445; `specs/lorentzian-causality-programme.md` (§6, §7 M7, §9);
`specs/unified-record-spacetime-plan.md` (UA-2, UA-26, UA-28, UD-542, UD-543, UD-545);
`RecordLayer/FibrePointKnowledge.lean` (`no_signalling_of_pairs_fibre_point`,
`cdfSingletModel_signals_of_prior_record`); `RecordLayer/OnticInfluence.lean`
(`cdfSingletModel`, `cdfReadout`); `RecordLayer/ChainHistories.lean`
(`volume_chainHistory`); `RecordLayer/ResetChain.lean` (`resetHistory_yesCount`);
`RecordLayer/ReusedPointer.lean`; `SigmaLayer/Equivariance.lean`
(`epistemicMeasure_equivariant`); `LF3/OperationalNoSignalling.lean`.
-/

@[expose] public section

noncomputable section

open CSD.LF3 MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CSD.RecordLayer

/-! ### Independence, as a statement about events -/

section Independence

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]

/-- **The history and the fibre point are independent under `π`**: every rectangle's weight,
times the total, is the product of the weights of its sides. For a probability law this is
`π (E × A) = π (E × Λ) · π (Ω × A)`. -/
def PrepIndependent (π : Measure (Ω × Λ)) : Prop :=
  ∀ (E : Set Ω) (A : Set Λ), MeasurableSet E → MeasurableSet A →
    π (E ×ˢ A) * π univ = π (E ×ˢ univ) * π (univ ×ˢ A)

theorem prepIndependent_prod (ν : Measure Ω) (μ : Measure Λ) [SFinite μ] :
    PrepIndependent (ν.prod μ) := by
  intro E A _ _
  rw [← univ_prod_univ]
  simp only [Measure.prod_prod]
  ring

/-- A probability law with independent sides is the product of its marginals. -/
theorem PrepIndependent.eq_prod {π : Measure (Ω × Λ)} [IsProbabilityMeasure π]
    (h : PrepIndependent π) : π.fst.prod π.snd = π := by
  refine Measure.prod_eq fun s t hs ht => ?_
  have h1 := h s t hs ht
  rw [measure_univ, mul_one] at h1
  rw [Measure.fst_apply hs, Measure.snd_apply ht, ← prod_univ, ← univ_prod]
  exact h1

end Independence

/-! ### What the dynamics gives -/

section Dynamics

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]

/-- ★★★ **A product law stays a product law.** The history moves by a map `f` of the
history alone. The fibre point moves by `g ω`, which may depend on the history, and which
carries the fibre's law `μ` to `μ'` for almost every history. Then the law after the motion
is the product of the history's new law and `μ'`. -/
theorem prepared_pair_independent_of_history {Ω' Λ' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace Λ'] (ν : Measure Ω) (μ : Measure Λ) (μ' : Measure Λ') [SFinite ν]
    [SFinite μ] {f : Ω → Ω'} (hf : Measurable f) {g : Ω → Λ → Λ'}
    (hg : Measurable (Function.uncurry g)) (hpres : ∀ᵐ ω ∂ν, μ.map (g ω) = μ') :
    (ν.prod μ).map (fun p : Ω × Λ => (f p.1, g p.1 p.2)) = (ν.map f).prod μ' :=
  ((hf.measurePreserving ν).skew_product hg hpres).map_eq

/-- ★★ **A fibre point turned by an amount read off the history stays independent of it**,
when its law is invariant under turning. -/
theorem turned_fibre_independent_of_history {G : Type*} [MeasurableSpace G] [AddGroup G]
    [MeasurableAdd₂ G] (ν : Measure Ω) [SFinite ν] (μ : Measure G) [SFinite μ]
    [μ.IsAddRightInvariant] {s : Ω → G} (hs : Measurable s) :
    (ν.prod μ).map (fun p : Ω × G => (p.1, p.2 + s p.1)) = ν.prod μ := by
  have h := prepared_pair_independent_of_history ν μ μ (f := id) measurable_id
    (g := fun ω l => l + s ω) (measurable_snd.add (hs.comp measurable_fst))
    (Filter.Eventually.of_forall fun ω => map_add_right_eq_self μ (s ω))
  rwa [Measure.map_id] at h

/-- ★★ **An unread coordinate makes a read one new.** `ρ` is any joint law of the history
and a coordinate that has been read. An unread coordinate with an invariant law `μ`,
independent of both, is added to it. The sum is independent of the history and of the
coordinate that was read, with the law `μ`. -/
theorem refreshed_fibre_independent_of_read_coordinate {G : Type*} [MeasurableSpace G]
    [AddGroup G] [MeasurableAdd₂ G] (ρ : Measure (Ω × G)) [SFinite ρ] (μ : Measure G)
    [SFinite μ] [μ.IsAddRightInvariant] :
    (ρ.prod μ).map (fun p : (Ω × G) × G => (p.1, p.2 + p.1.2)) = ρ.prod μ :=
  turned_fibre_independent_of_history ρ μ measurable_snd

/-- ★★★ **A function of the history that is independent of the history is fixed.** If the
fibre point is `h ω` and the joint law of the history and the fibre point has independent
sides, every event of the fibre point has probability `0` or `1`. -/
theorem fibre_function_of_history_zero_one (ν : Measure Ω) [IsProbabilityMeasure ν]
    {h : Ω → Λ} (hh : Measurable h)
    (hind : PrepIndependent (ν.map fun ω => (ω, h ω))) {A : Set Λ} (hA : MeasurableSet A) :
    ν (h ⁻¹' A) = 0 ∨ ν (h ⁻¹' A) = 1 := by
  have hm : Measurable fun ω => (ω, h ω) := measurable_id.prodMk hh
  have key := hind (h ⁻¹' A) A (hh hA) hA
  rw [Measure.map_apply hm ((hh hA).prod hA), Measure.map_apply hm MeasurableSet.univ,
    Measure.map_apply hm ((hh hA).prod MeasurableSet.univ),
    Measure.map_apply hm (MeasurableSet.univ.prod hA)] at key
  have e1 : (fun ω => (ω, h ω)) ⁻¹' ((h ⁻¹' A) ×ˢ A) = h ⁻¹' A := by
    ext ω
    exact ⟨fun hω => hω.1, fun hω => ⟨hω, hω⟩⟩
  have e2 : (fun ω => (ω, h ω)) ⁻¹' ((h ⁻¹' A) ×ˢ (univ : Set Λ)) = h ⁻¹' A := by
    ext ω
    exact ⟨fun hω => hω.1, fun hω => ⟨hω, mem_univ _⟩⟩
  have e3 : (fun ω => (ω, h ω)) ⁻¹' ((univ : Set Ω) ×ˢ A) = h ⁻¹' A := by
    ext ω
    exact ⟨fun hω => hω.2, fun hω => ⟨mem_univ _, hω⟩⟩
  rw [e1, e2, e3, preimage_univ, measure_univ, mul_one] at key
  have hle : ν (h ⁻¹' A) ≤ 1 := prob_le_one
  have htop : ν (h ⁻¹' A) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hr := congrArg ENNReal.toReal key
  rw [ENNReal.toReal_mul] at hr
  have hz : (ν (h ⁻¹' A)).toReal * ((ν (h ⁻¹' A)).toReal - 1) = 0 := by linarith
  rcases mul_eq_zero.1 hz with h0 | h1
  · exact Or.inl (((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right htop)
  · exact Or.inr ((ENNReal.toReal_eq_one_iff _).1 (by linarith))

end Dynamics

/-! ### What no-signalling needs -/

section Conditional

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]

/-- ★★★ **The conditional law decides.** `ν` is the law of the history and `κ ω` the
conditional law of the incoming fibre point given the history `ω`. The rule `S ω` and both
wings' settings may depend on the history. If for almost every history `S ω` does not
signal under `κ ω`, then on every event `E` of the history each wing's statistics are the
same for both ways the other wing may choose its setting. The events compared are assumed
measurable. -/
theorem conditional_fibre_law_no_signalling (ν : Measure Ω) [SFinite ν] (κ : Kernel Ω Λ)
    [IsSFiniteKernel κ] (S : Ω → SharedContextOutcomeMaps Λ)
    (h : ∀ᵐ ω ∂ν, OperationalNoSignalling (κ ω) (S ω)) (E : Set Ω) :
    (∀ (a b b' : Ω → DetectorSetting) (s : Sign),
        MeasurableSet {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingA ⟨a p.1, b p.1⟩ p.2 = s} →
        MeasurableSet {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingA ⟨a p.1, b' p.1⟩ p.2 = s} →
        (ν ⊗ₘ κ) {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingA ⟨a p.1, b p.1⟩ p.2 = s}
          = (ν ⊗ₘ κ) {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingA ⟨a p.1, b' p.1⟩ p.2 = s})
      ∧ ∀ (a a' b : Ω → DetectorSetting) (t : Sign),
        MeasurableSet {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingB ⟨a p.1, b p.1⟩ p.2 = t} →
        MeasurableSet {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingB ⟨a' p.1, b p.1⟩ p.2 = t} →
        (ν ⊗ₘ κ) {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingB ⟨a p.1, b p.1⟩ p.2 = t}
          = (ν ⊗ₘ κ) {p : Ω × Λ | p.1 ∈ E ∧ (S p.1).wingB ⟨a' p.1, b p.1⟩ p.2 = t} := by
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
  · rw [Measure.compProd_apply hm, Measure.compProd_apply hm']
    refine lintegral_congr_ae ?_
    filter_upwards [h] with ω hω
    by_cases hE : ω ∈ E
    · rw [key (fun ω l => (S ω).wingA ⟨a ω, b ω⟩ l = s) ω hE,
        key (fun ω l => (S ω).wingA ⟨a ω, b' ω⟩ l = s) ω hE]
      exact hω.1 (a ω) (b ω) (b' ω) s
    · rw [key0 (fun ω l => (S ω).wingA ⟨a ω, b ω⟩ l = s) ω hE,
        key0 (fun ω l => (S ω).wingA ⟨a ω, b' ω⟩ l = s) ω hE]
  · rw [Measure.compProd_apply hm, Measure.compProd_apply hm']
    refine lintegral_congr_ae ?_
    filter_upwards [h] with ω hω
    by_cases hE : ω ∈ E
    · rw [key (fun ω l => (S ω).wingB ⟨a ω, b ω⟩ l = t) ω hE,
        key (fun ω l => (S ω).wingB ⟨a' ω, b ω⟩ l = t) ω hE]
      exact hω.2 (a ω) (a' ω) (b ω) t
    · rw [key0 (fun ω l => (S ω).wingB ⟨a ω, b ω⟩ l = t) ω hE,
        key0 (fun ω l => (S ω).wingB ⟨a' ω, b ω⟩ l = t) ω hE]

/-- ★★★ **The condition is exact.** For two outcome events `A`, `A'`: every event `E` of the
history gives `E × A` and `E × A'` equal weight exactly when the conditional law gives `A`
and `A'` equal weight for almost every history. -/
theorem history_rect_eq_iff_conditional (ν : Measure Ω) [SigmaFinite ν] (κ : Kernel Ω Λ)
    [IsSFiniteKernel κ] {A A' : Set Λ} (hA : MeasurableSet A) (hA' : MeasurableSet A') :
    (∀ E : Set Ω, MeasurableSet E → (ν ⊗ₘ κ) (E ×ˢ A) = (ν ⊗ₘ κ) (E ×ˢ A'))
      ↔ ∀ᵐ ω ∂ν, κ ω A = κ ω A' := by
  constructor
  · intro h
    exact ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (κ.measurable_coe hA)
      (κ.measurable_coe hA') fun s hs _ => by
        rw [← Measure.compProd_apply_prod hs hA, ← Measure.compProd_apply_prod hs hA']
        exact h s hs
  · intro h E hE
    rw [Measure.compProd_apply_prod hE hA, Measure.compProd_apply_prod hE hA']
    exact lintegral_congr_ae (ae_restrict_of_ae h)

/-- ★★★ **Stability: the advantage is at most twice the preparation's error.** `κ₀` is a
conditional law that does not tell `A` from `A'`. If `κ ω` is within `ε` of `κ₀ ω` on `A`
and on `A'`, for every history, then for every event `E` of the history the weights of
`E × A` and `E × A'` under the joint law differ by at most `2 ε ν(E)`. -/
theorem signalling_advantage_le_preparation_error (ν : Measure Ω) [SFinite ν]
    (κ κ₀ : Kernel Ω Λ) [IsSFiniteKernel κ] {A A' : Set Λ} (hA : MeasurableSet A)
    (hA' : MeasurableSet A') {ε : ℝ≥0∞} (h₀ : ∀ ω, κ₀ ω A = κ₀ ω A')
    (hcl : ∀ ω, κ ω A ≤ κ₀ ω A + ε ∧ κ₀ ω A ≤ κ ω A + ε)
    (hcl' : ∀ ω, κ ω A' ≤ κ₀ ω A' + ε ∧ κ₀ ω A' ≤ κ ω A' + ε) {E : Set Ω}
    (hE : MeasurableSet E) :
    (ν ⊗ₘ κ) (E ×ˢ A) ≤ (ν ⊗ₘ κ) (E ×ˢ A') + 2 * ε * ν E
      ∧ (ν ⊗ₘ κ) (E ×ˢ A') ≤ (ν ⊗ₘ κ) (E ×ˢ A) + 2 * ε * ν E := by
  have step : ∀ {B B' : Set Λ}, MeasurableSet B → MeasurableSet B' →
      (∀ ω, κ ω B ≤ κ ω B' + 2 * ε) →
      (ν ⊗ₘ κ) (E ×ˢ B) ≤ (ν ⊗ₘ κ) (E ×ˢ B') + 2 * ε * ν E := by
    intro B B' hB hB' hle
    rw [Measure.compProd_apply_prod hE hB, Measure.compProd_apply_prod hE hB']
    calc ∫⁻ ω in E, κ ω B ∂ν ≤ ∫⁻ ω in E, (κ ω B' + 2 * ε) ∂ν :=
          lintegral_mono fun ω => hle ω
      _ = ∫⁻ ω in E, κ ω B' ∂ν + 2 * ε * ν E := by
          rw [lintegral_add_left (κ.measurable_coe hB'), setLIntegral_const]
  refine ⟨step hA hA' fun ω => ?_, step hA' hA fun ω => ?_⟩
  · calc κ ω A ≤ κ₀ ω A + ε := (hcl ω).1
      _ = κ₀ ω A' + ε := by rw [h₀ ω]
      _ ≤ κ ω A' + ε + ε := add_le_add (hcl' ω).2 le_rfl
      _ = κ ω A' + 2 * ε := by ring
  · calc κ ω A' ≤ κ₀ ω A' + ε := (hcl' ω).1
      _ = κ₀ ω A + ε := by rw [h₀ ω]
      _ ≤ κ ω A + ε + ε := add_le_add (hcl ω).2 le_rfl
      _ = κ ω A + 2 * ε := by ring

end Conditional

/-! ### The singlet's rule: which events, and which laws do not signal -/

/-- Wing B reads `+` exactly below the first threshold or between the second and third. -/
theorem cdfReadout_snd_plus_iff {w : Fin 4 → ℝ} {u : ℝ} :
    (cdfReadout w u).2 = Sign.plus
      ↔ u ≤ w 0 ∨ (w 0 + w 1 < u ∧ u ≤ w 0 + w 1 + w 2) := by
  unfold cdfReadout
  split_ifs with h1 h2 h3
  · exact ⟨fun _ => Or.inl h1, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h =>
      h.elim (fun h' => absurd h' h1) fun h' => absurd h2 (not_le.2 h'.1)⟩
  · exact ⟨fun _ => Or.inr ⟨not_le.1 h2, h3⟩, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h =>
      h.elim (fun h' => absurd h' h1) fun h' => absurd h'.2 h3⟩

/-- Wing B's event `+` for the singlet: `u ≤ P₊₊` or `1/2 < u ≤ 1 − P₊₊`. -/
theorem cdfSingletModel_wingB_plus_eq (a b : DetectorSetting) :
    {u : ℝ | cdfSingletModel.wingB ⟨a, b⟩ u = Sign.plus}
      = Iic (P_st a b Sign.plus Sign.plus)
        ∪ Ioc (1 / 2) (1 - P_st a b Sign.plus Sign.plus) := by
  have hm := singletWeights_marginalA ⟨a, b⟩
  have e0 : singletWeights ⟨a, b⟩ 0 = P_st a b Sign.plus Sign.plus := rfl
  have e2 : singletWeights ⟨a, b⟩ 2 = 1 / 2 - P_st a b Sign.plus Sign.plus := by
    show P_st a b Sign.minus Sign.plus = 1 / 2 - P_st a b Sign.plus Sign.plus
    simp only [P_st, Sign.val_plus, Sign.val_minus]
    ring
  ext u
  show (cdfReadout (singletWeights ⟨a, b⟩) u).2 = Sign.plus ↔ _
  rw [cdfReadout_snd_plus_iff, hm, e2, e0]
  simp only [mem_union, mem_Iic, mem_Ioc]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by linarith⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by linarith⟩

theorem cdfSingletModel_wingB_minus_eq (a b : DetectorSetting) :
    {u : ℝ | cdfSingletModel.wingB ⟨a, b⟩ u = Sign.minus}
      = {u : ℝ | cdfSingletModel.wingB ⟨a, b⟩ u = Sign.plus}ᶜ := by
  ext u
  show cdfSingletModel.wingB ⟨a, b⟩ u = Sign.minus
    ↔ ¬ cdfSingletModel.wingB ⟨a, b⟩ u = Sign.plus
  cases cdfSingletModel.wingB ⟨a, b⟩ u <;> decide

theorem measurableSet_cdfSingletModel_wingB (a b : DetectorSetting) (t : Sign) :
    MeasurableSet {u : ℝ | cdfSingletModel.wingB ⟨a, b⟩ u = t} := by
  have hp : MeasurableSet {u : ℝ | cdfSingletModel.wingB ⟨a, b⟩ u = Sign.plus} := by
    rw [cdfSingletModel_wingB_plus_eq]
    exact measurableSet_Iic.union measurableSet_Ioc
  cases t
  · exact hp
  · rw [cdfSingletModel_wingB_minus_eq]
    exact hp.compl

/-- Wing A's outcome for the singlet does not depend on either setting. -/
theorem cdfSingletModel_wingA_eq (a b : DetectorSetting) (u : ℝ) :
    cdfSingletModel.wingA ⟨a, b⟩ u = if u ≤ 1 / 2 then Sign.plus else Sign.minus := by
  have h := cdfSingletModel_wingA_plus_iff a b u
  split_ifs with hu
  · exact h.2 hu
  · cases hw : cdfSingletModel.wingA ⟨a, b⟩ u with
    | plus => exact absurd (h.1 hw) hu
    | minus => rfl

theorem measurableSet_cdfSingletModel_wingA (a b : DetectorSetting) (s : Sign) :
    MeasurableSet {u : ℝ | cdfSingletModel.wingA ⟨a, b⟩ u = s} := by
  have e : {u : ℝ | cdfSingletModel.wingA ⟨a, b⟩ u = s}
      = {u : ℝ | (if u ≤ 1 / 2 then Sign.plus else Sign.minus) = s} := by
    ext u
    show cdfSingletModel.wingA ⟨a, b⟩ u = s ↔ _
    rw [cdfSingletModel_wingA_eq]
    rfl
  rw [e]
  cases s
  · have : {u : ℝ | (if u ≤ 1 / 2 then Sign.plus else Sign.minus) = Sign.plus}
        = Iic (1 / 2) := by
      ext u
      show (if u ≤ 1 / 2 then Sign.plus else Sign.minus) = Sign.plus ↔ u ≤ 1 / 2
      split_ifs with hu
      · exact ⟨fun _ => hu, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h hu⟩
    rw [this]
    exact measurableSet_Iic
  · have : {u : ℝ | (if u ≤ 1 / 2 then Sign.plus else Sign.minus) = Sign.minus}
        = (Iic (1 / 2))ᶜ := by
      ext u
      show (if u ≤ 1 / 2 then Sign.plus else Sign.minus) = Sign.minus ↔ ¬ u ≤ 1 / 2
      split_ifs with hu
      · exact ⟨fun h => absurd h (by decide), fun h => absurd hu h⟩
      · exact ⟨fun _ => hu, fun _ => rfl⟩
    rw [this]
    exact measurableSet_Iic.compl

/-- **The volume on the window `(c, 1 − c]`.** At `c = 0` it is the law of the fibre
coordinate of `FibrePointKnowledge.lean`. -/
def windowLaw (c : ℝ) : Measure ℝ := (volume : Measure ℝ).restrict (Ioc c (1 - c))

theorem windowLaw_Ioc (c x y : ℝ) :
    windowLaw c (Ioc x y) = ENNReal.ofReal (min y (1 - c) - max x c) := by
  rw [windowLaw, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, Real.volume_Ioc]

theorem windowLaw_univ (c : ℝ) : windowLaw c univ = ENNReal.ofReal (1 - c - c) := by
  rw [windowLaw, Measure.restrict_apply_univ, Real.volume_Ioc]

/-- Under the window's law wing B reads `+` with weight `1/2 − c`, whatever the settings. -/
theorem windowLaw_wingB_plus {c : ℝ} (hc : c ≤ 1 / 2) (a b : DetectorSetting) :
    windowLaw c {u : ℝ | cdfSingletModel.wingB ⟨a, b⟩ u = Sign.plus}
      = ENNReal.ofReal (1 / 2 - c) := by
  have hp0 := P_st_nonneg a b Sign.plus Sign.plus
  have hp1 : P_st a b Sign.plus Sign.plus ≤ 1 / 2 := by
    have := P_st_nonneg a b Sign.plus Sign.minus
    have hm := singletWeights_marginalA ⟨a, b⟩
    have e0 : singletWeights ⟨a, b⟩ 0 = P_st a b Sign.plus Sign.plus := rfl
    have e1 : singletWeights ⟨a, b⟩ 1 = P_st a b Sign.plus Sign.minus := rfl
    rw [e0, e1] at hm
    linarith
  set p := P_st a b Sign.plus Sign.plus with hp
  have e1 : Iic p ∩ Ioc c (1 - c) = Ioc c (min p (1 - c)) := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
    tauto
  have e2 : Ioc (1 / 2) (1 - p) ∩ Ioc c (1 - c)
      = Ioc (max (1 / 2) c) (min (1 - p) (1 - c)) := Ioc_inter_Ioc
  have hd : Disjoint (Iic p ∩ Ioc c (1 - c)) (Ioc (1 / 2) (1 - p) ∩ Ioc c (1 - c)) := by
    refine disjoint_left.2 fun u h1 h2 => ?_
    have := h1.1
    have := h2.1.1
    simp only [mem_Iic] at *
    linarith
  rw [cdfSingletModel_wingB_plus_eq, windowLaw,
    Measure.restrict_apply (measurableSet_Iic.union measurableSet_Ioc), union_inter_distrib_right,
    measure_union hd (measurableSet_Ioc.inter measurableSet_Ioc), e1, e2, Real.volume_Ioc,
    Real.volume_Ioc, max_eq_left hc, min_eq_left (by linarith : p ≤ 1 - c)]
  rcases le_total p c with hpc | hpc
  · rw [min_eq_right (by linarith : 1 - c ≤ 1 - p),
      ENNReal.ofReal_of_nonpos (by linarith : p - c ≤ 0), zero_add]
    congr 1
    ring
  · rw [min_eq_left (by linarith : 1 - p ≤ 1 - c),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring

/-- ★★ **The singlet's rule does not signal under any window's law**, `c ≤ 1/2`. -/
theorem cdfSingletModel_noSignalling_window {c : ℝ} (hc : c ≤ 1 / 2) :
    OperationalNoSignalling (windowLaw c) cdfSingletModel := by
  refine ⟨fun a b b' s => ?_, fun a a' b t => ?_⟩
  · have e : {l : ℝ | cdfSingletModel.wingA ⟨a, b⟩ l = s}
        = {l : ℝ | cdfSingletModel.wingA ⟨a, b'⟩ l = s} := by
      ext u
      show cdfSingletModel.wingA ⟨a, b⟩ u = s ↔ cdfSingletModel.wingA ⟨a, b'⟩ u = s
      rw [cdfSingletModel_wingA_eq, cdfSingletModel_wingA_eq]
    rw [e]
  · cases t
    · rw [windowLaw_wingB_plus hc, windowLaw_wingB_plus hc]
    · have hfin : ∀ a₁ : DetectorSetting,
          windowLaw c {u : ℝ | cdfSingletModel.wingB ⟨a₁, b⟩ u = Sign.plus} ≠ ∞ := fun a₁ => by
        rw [windowLaw_wingB_plus hc]
        exact ENNReal.ofReal_ne_top
      rw [cdfSingletModel_wingB_minus_eq, cdfSingletModel_wingB_minus_eq,
        measure_compl (measurableSet_cdfSingletModel_wingB a b Sign.plus) (hfin a),
        measure_compl (measurableSet_cdfSingletModel_wingB a' b Sign.plus) (hfin a'),
        windowLaw_wingB_plus hc, windowLaw_wingB_plus hc]

/-! ### A correlated preparation that does not signal -/

/-- The conditional law of the fibre coordinate given an earlier bit: the whole interval
after `true`, the middle half after `false`. -/
def corrKernel : Kernel Bool ℝ :=
  Kernel.ofFunOfCountable fun r : Bool => windowLaw (cond r 0 (1 / 4))

theorem corrKernel_apply (r : Bool) : corrKernel r = windowLaw (cond r 0 (1 / 4)) := rfl

instance : IsFiniteKernel corrKernel :=
  ⟨⟨1, ENNReal.one_lt_top, fun r => by
    rw [corrKernel_apply, windowLaw_univ]
    refine ENNReal.ofReal_le_one.2 ?_
    cases r <;> norm_num⟩⟩

/-- ★★★ **A correlated preparation that does not signal.** The earlier record is a bit with
both values present; the fibre coordinate's law depends on it. The joint law is not
independent. Each conditional law does not signal for the singlet's rule. So for every
event of the earlier record and all settings, each wing's statistics are the same for both
settings of the other wing. -/
theorem correlated_preparation_no_signalling :
    ¬ PrepIndependent ((Measure.count : Measure Bool) ⊗ₘ corrKernel)
      ∧ (∀ r : Bool, OperationalNoSignalling (corrKernel r) cdfSingletModel)
      ∧ ∀ E : Set Bool,
        (∀ (a b b' : DetectorSetting) (s : Sign),
          ((Measure.count : Measure Bool) ⊗ₘ corrKernel)
              (E ×ˢ {u : ℝ | cdfSingletModel.wingA ⟨a, b⟩ u = s})
            = ((Measure.count : Measure Bool) ⊗ₘ corrKernel)
              (E ×ˢ {u : ℝ | cdfSingletModel.wingA ⟨a, b'⟩ u = s}))
        ∧ ∀ (a a' b : DetectorSetting) (t : Sign),
          ((Measure.count : Measure Bool) ⊗ₘ corrKernel)
              (E ×ˢ {u : ℝ | cdfSingletModel.wingB ⟨a, b⟩ u = t})
            = ((Measure.count : Measure Bool) ⊗ₘ corrKernel)
              (E ×ˢ {u : ℝ | cdfSingletModel.wingB ⟨a', b⟩ u = t}) := by
  have hns : ∀ r : Bool, OperationalNoSignalling (corrKernel r) cdfSingletModel := fun r => by
    rw [corrKernel_apply]
    cases r
    · exact cdfSingletModel_noSignalling_window (by norm_num)
    · exact cdfSingletModel_noSignalling_window (by norm_num)
  refine ⟨fun hind => ?_, hns, fun E => ?_⟩
  · have key := hind {true} (Ioc 0 (1 / 4)) (measurableSet_singleton _) measurableSet_Ioc
    rw [← univ_prod_univ,
      Measure.compProd_apply_prod (measurableSet_singleton _) measurableSet_Ioc,
      Measure.compProd_apply_prod MeasurableSet.univ MeasurableSet.univ,
      Measure.compProd_apply_prod (measurableSet_singleton _) MeasurableSet.univ,
      Measure.compProd_apply_prod MeasurableSet.univ measurableSet_Ioc,
      lintegral_singleton, lintegral_singleton, Measure.restrict_univ, lintegral_fintype,
      lintegral_fintype, Fintype.sum_bool, Fintype.sum_bool, Measure.count_singleton,
      Measure.count_singleton] at key
    simp only [corrKernel_apply, windowLaw_Ioc, windowLaw_univ, Bool.cond_true, Bool.cond_false,
      mul_one] at key
    norm_num at key
    have h2 := congrArg ENNReal.toReal key
    rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_one] at h2
    norm_num at h2
  · have h := conditional_fibre_law_no_signalling (Measure.count : Measure Bool) corrKernel
      (fun _ => cdfSingletModel) (Filter.Eventually.of_forall hns) E
    have hE : MeasurableSet E := MeasurableSet.of_discrete
    refine ⟨fun a b b' s => ?_, fun a a' b t => ?_⟩
    · exact h.1 (fun _ => a) (fun _ => b) (fun _ => b') s
        (hE.prod (measurableSet_cdfSingletModel_wingA a b s))
        (hE.prod (measurableSet_cdfSingletModel_wingA a b' s))
    · exact h.2 (fun _ => a) (fun _ => a') (fun _ => b) t
        (hE.prod (measurableSet_cdfSingletModel_wingB a b t))
        (hE.prod (measurableSet_cdfSingletModel_wingB a' b t))

/-! ### The same coordinate read again, as a preparation -/

/-- The joint law in which the new pair's fibre coordinate is the earlier pair's: uniform on
`(0, 1]`, on the diagonal. -/
def reusedLaw : Measure (ℝ × ℝ) := (windowLaw 0).map fun u => (u, u)

/-- Under the reused law, the event "wing A read `+` earlier" with "wing B reads `+` now"
has the weight `P₊₊(a, b)`. -/
theorem reusedLaw_prior_plus (a₀ b₀ a b : DetectorSetting) :
    reusedLaw ({u : ℝ | cdfSingletModel.wingA ⟨a₀, b₀⟩ u = Sign.plus}
        ×ˢ {u : ℝ | cdfSingletModel.wingB ⟨a, b⟩ u = Sign.plus})
      = ENNReal.ofReal (P_st a b Sign.plus Sign.plus) := by
  have hm : Measurable fun u : ℝ => (u, u) := measurable_id.prodMk measurable_id
  have hA := measurableSet_cdfSingletModel_wingA a₀ b₀ Sign.plus
  have hB := measurableSet_cdfSingletModel_wingB a b Sign.plus
  have e : (fun u : ℝ => (u, u)) ⁻¹' ({u : ℝ | cdfSingletModel.wingA ⟨a₀, b₀⟩ u = Sign.plus}
        ×ˢ {u : ℝ | cdfSingletModel.wingB ⟨a, b⟩ u = Sign.plus}) ∩ Ioc 0 (1 - 0)
      = {u : ℝ | cdfSingletModel.wingB ⟨a, b⟩ u = Sign.plus} ∩ Ioc 0 (1 / 2) := by
    ext u
    have hA' := cdfSingletModel_wingA_plus_iff a₀ b₀ u
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, -⟩
      exact ⟨h2, h3, hA'.1 h1⟩
    · rintro ⟨h2, h3, h4⟩
      exact ⟨⟨hA'.2 h4, h2⟩, h3, by linarith⟩
  rw [reusedLaw, Measure.map_apply hm (hA.prod hB), windowLaw,
    Measure.restrict_apply (hm (hA.prod hB)), e, cdfSingletModel_wingB_plus_inter,
    Real.volume_Ioc, sub_zero]

/-- ★★★ **The same fibre coordinate read again, as a preparation: it signals.** The new
pair's fibre coordinate is the earlier pair's. On the event that wing A read `+` in the
earlier run (with any settings `a₀`, `b₀` then), wing B's weight of `+` changes with wing
A's present setting whenever `a·b ≠ a'·b`. -/
theorem reused_fibre_signalling_obstruction (a₀ b₀ : DetectorSetting)
    {a a' b : DetectorSetting} (h : dotR a b ≠ dotR a' b) :
    reusedLaw ({u : ℝ | cdfSingletModel.wingA ⟨a₀, b₀⟩ u = Sign.plus}
        ×ˢ {u : ℝ | cdfSingletModel.wingB ⟨a, b⟩ u = Sign.plus})
      ≠ reusedLaw ({u : ℝ | cdfSingletModel.wingA ⟨a₀, b₀⟩ u = Sign.plus}
        ×ˢ {u : ℝ | cdfSingletModel.wingB ⟨a', b⟩ u = Sign.plus}) := by
  rw [reusedLaw_prior_plus, reusedLaw_prior_plus]
  intro heq
  rw [ENNReal.ofReal_eq_ofReal_iff (P_st_nonneg a b Sign.plus Sign.plus)
    (P_st_nonneg a' b Sign.plus Sign.plus)] at heq
  simp only [P_st, Sign.val_plus] at heq
  exact h (by linarith)

/-! ### The assembly -/

/-- ★★★ **Independence of the incoming pair from the history: what it needs and gives.**
Each conjunct is the statement of the theorem named in the header, taken as it stands. -/
theorem preparation_independence_status :
    (type_of% @prepared_pair_independent_of_history)
    ∧ (type_of% @refreshed_fibre_independent_of_read_coordinate)
    ∧ (type_of% @fibre_function_of_history_zero_one)
    ∧ (type_of% @conditional_fibre_law_no_signalling)
    ∧ (type_of% @history_rect_eq_iff_conditional)
    ∧ (type_of% @signalling_advantage_le_preparation_error)
    ∧ (type_of% @correlated_preparation_no_signalling)
    ∧ (type_of% @reused_fibre_signalling_obstruction)
    ∧ (type_of% @no_signalling_of_pairs_fibre_point) :=
  ⟨@prepared_pair_independent_of_history,
    @refreshed_fibre_independent_of_read_coordinate,
    @fibre_function_of_history_zero_one,
    @conditional_fibre_law_no_signalling,
    @history_rect_eq_iff_conditional,
    @signalling_advantage_le_preparation_error,
    @correlated_preparation_no_signalling,
    @reused_fibre_signalling_obstruction,
    @no_signalling_of_pairs_fibre_point⟩

end CSD.RecordLayer

end
