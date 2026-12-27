/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF6.C1BellConsistency

/-!
# Locality: the notions, their implications, and where the corpus's Bell model stands

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP0.1; the map of notions is
`specs/operational-spacetime-architecture.md` §9. No new assumption.

A deterministic model of a two-wing experiment is a shared space of underlying states, a
measure on it for each pair of settings, and for each pair of settings a map from states to
the two outcomes (`LF3.SharedContextOutcomeMaps`). On such a model the notions of Bell's
analysis are these.

* `OnticParamIndepA`, `OnticParamIndepB`, `OnticParamIndep` — **parameter independence for
  the single state**: a wing's outcome at a state does not change with the other wing's
  setting;
* `ResponseLocal` — **local response functions**: `A = A(a, λ)`, `B = B(b, λ)`;
* `BellFactorisable` — **Bell's factorisation**: `P(s,t | a,b,λ) = P(s | a,λ) P(t | b,λ)`;
* `MeasurementIndependent` — the measure on the states does not depend on the settings;
* `LF3.OperationalNoSignalling` — a wing's outcome statistics do not change with the other
  wing's setting.

## The implications (all for deterministic models)

* `outcome_independent` — **outcome independence holds for every deterministic model**:
  given the state, the joint outcome weight is the product of the two wings' weights;
* ★★ `responseLocal_iff_onticParamIndep`;
* ★★ `bellFactorisable_iff_responseLocal` — so Bell's factorisation fails for a
  deterministic model exactly when parameter independence for the single state fails;
* ★★ `ResponseLocal.operationalNoSignalling` — local responses with one measure cannot
  signal;
* ★★★ `ResponseLocal.not_reproducesSingletAtCHSH` — **Bell's bound**: local responses with
  one probability measure cannot give the singlet's correlations at the four CHSH settings.

## The counterexamples

* ★★★ `exists_noSignalling_not_onticParamIndep` — **no-signalling does not give parameter
  independence for the single state**: the corpus's singlet model
  (`LF6.singletContextualModel`) keeps one measure, is deterministic, does not signal, has
  the singlet's whole table, and its outcomes at a state depend on the remote setting;
* ★★ `exists_responseLocal_settingDependent_singlet` — **measurement independence cannot be
  dropped from Bell's bound**: with a measure that depends on the settings, local responses
  give the singlet's whole table at every pair of settings;
* ★★ `exists_deterministic_signalling` — **a deterministic model with one measure can
  signal**: outcome independence and measurement independence do not give no-signalling.

## The corpus's model, classified

* ★★★ `singletContextualModel_locality` — one measure (measurement independence); the
  singlet's table at every pair of settings; no signalling; **not** parameter independent
  for the single state; hence not response-local and not Bell-factorisable. The assumption
  of Bell's that fails is parameter independence at the level of the single state, and only
  there: the statistics are parameter independent.

## Exact scope

* **The model classified is a constructed one.** Its outcome maps are cut out of `Σ` by
  volume, pair of settings by pair of settings (`LF6/C1BellConsistency.lean`); they are not
  the result of a measurement flow. Whether the measurement dynamics, with local
  interactions (`LF6/NudgeLocality.lean`), yields outcome maps with these properties on one
  shared state is not decided here (SP0.3, SP0.4).
* **Which wing's outcome depends on the remote setting is not determined**: the theorem is
  that not both wings are parameter independent.
* Measurement independence is assumed in the corpus (one preparation volume for every pair
  of settings); it is not derived.
* Nothing here concerns distance, speed or the reconstructed metric.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448;
`specs/operational-spacetime-architecture.md` (§9);
`specs/unified-record-spacetime-plan.md` (UD-493);
`LF6/C1BellConsistency.lean` (`no_compatible_global_chsh_assignment_realises_singlet`,
`singletContextualModel_table`, `singletContextualModel_no_signalling`);
`LF3/OperationalNoSignalling.lean` (`OperationalNoSignalling`);
`LF6/ForcedContextuality.lean` (`no_product_partition_realises_singlet`).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open CSD.LF3 CSD.LF4 CSD.LF6 CSD.Empirical

namespace CSD.RecordLayer

variable {Λ : Type*}

/-- **Parameter independence for the single state, wing A.** -/
def OnticParamIndepA (S : SharedContextOutcomeMaps Λ) : Prop :=
  ∀ (a b b' : DetectorSetting) (l : Λ), (S.F ⟨a, b⟩ l).1 = (S.F ⟨a, b'⟩ l).1

/-- **Parameter independence for the single state, wing B.** -/
def OnticParamIndepB (S : SharedContextOutcomeMaps Λ) : Prop :=
  ∀ (a a' b : DetectorSetting) (l : Λ), (S.F ⟨a, b⟩ l).2 = (S.F ⟨a', b⟩ l).2

/-- **Parameter independence for the single state.** -/
def OnticParamIndep (S : SharedContextOutcomeMaps Λ) : Prop :=
  OnticParamIndepA S ∧ OnticParamIndepB S

/-- **Local response functions**: `A = A(a, λ)`, `B = B(b, λ)`. -/
def ResponseLocal (S : SharedContextOutcomeMaps Λ) : Prop :=
  ∃ RA RB : DetectorSetting → Λ → Sign, ∀ a b l, S.F ⟨a, b⟩ l = (RA a l, RB b l)

/-- **Bell's factorisation** of the weights given the state. -/
def BellFactorisable (S : SharedContextOutcomeMaps Λ) : Prop :=
  ∃ pA pB : DetectorSetting → Λ → Sign → ℝ, ∀ a b l s t,
    (if S.F ⟨a, b⟩ l = (s, t) then (1 : ℝ) else 0) = pA a l s * pB b l t

/-- **Measurement independence**: the measure on the states is the same for every pair of
settings. -/
def MeasurementIndependent [MeasurableSpace Λ] (μ : MeasurementContext → Measure Λ) : Prop :=
  ∀ C C', μ C = μ C'

/-- **Outcome independence holds for every deterministic model.** -/
theorem outcome_independent (S : SharedContextOutcomeMaps Λ) (C : MeasurementContext)
    (l : Λ) (s t : Sign) :
    (if S.F C l = (s, t) then (1 : ℝ) else 0)
      = (if (S.F C l).1 = s then 1 else 0) * (if (S.F C l).2 = t then 1 else 0) := by
  by_cases h1 : (S.F C l).1 = s <;> by_cases h2 : (S.F C l).2 = t <;>
    simp [Prod.ext_iff, h1, h2]

/-- ★★ Local responses are parameter independence for the single state. -/
theorem responseLocal_iff_onticParamIndep (S : SharedContextOutcomeMaps Λ) :
    ResponseLocal S ↔ OnticParamIndep S := by
  constructor
  · rintro ⟨RA, RB, h⟩
    exact ⟨fun a b b' l => by rw [h, h], fun a a' b l => by rw [h, h]⟩
  · rintro ⟨hA, hB⟩
    refine ⟨fun a l => (S.F ⟨a, a⟩ l).1, fun b l => (S.F ⟨b, b⟩ l).2, fun a b l => ?_⟩
    exact Prod.ext (hA a b a l) (hB a b b l)

/-- ★★ **Bell's factorisation, for a deterministic model, is local responses.** -/
theorem bellFactorisable_iff_responseLocal (S : SharedContextOutcomeMaps Λ) :
    BellFactorisable S ↔ ResponseLocal S := by
  constructor
  · rintro ⟨pA, pB, h⟩
    rw [responseLocal_iff_onticParamIndep]
    have key : ∀ a b l, pA a l (S.F ⟨a, b⟩ l).1 * pB b l (S.F ⟨a, b⟩ l).2 = 1 := by
      intro a b l
      rw [← h a b l]
      simp
    constructor
    · intro a b b' l
      by_contra hne
      have h1 := key a b l
      have h2 := key a b' l
      have hA' : pA a l (S.F ⟨a, b'⟩ l).1 ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at h2
        exact zero_ne_one h2
      have hB' : pB b l (S.F ⟨a, b⟩ l).2 ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at h1
        exact zero_ne_one h1
      have h3 := h a b l (S.F ⟨a, b'⟩ l).1 (S.F ⟨a, b⟩ l).2
      have hne' : ¬ S.F ⟨a, b⟩ l = ((S.F ⟨a, b'⟩ l).1, (S.F ⟨a, b⟩ l).2) := fun e => by
        have e1 := congrArg Prod.fst e
        exact hne e1
      simp only [hne', ↓reduceIte] at h3
      exact mul_ne_zero hA' hB' h3.symm
    · intro a a' b l
      by_contra hne
      have h1 := key a b l
      have h2 := key a' b l
      have hA' : pA a l (S.F ⟨a, b⟩ l).1 ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1
      have hB' : pB b l (S.F ⟨a', b⟩ l).2 ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at h2
        exact zero_ne_one h2
      have h3 := h a b l (S.F ⟨a, b⟩ l).1 (S.F ⟨a', b⟩ l).2
      have hne' : ¬ S.F ⟨a, b⟩ l = ((S.F ⟨a, b⟩ l).1, (S.F ⟨a', b⟩ l).2) := fun e => by
        have e1 := congrArg Prod.snd e
        exact hne e1
      simp only [hne', ↓reduceIte] at h3
      exact mul_ne_zero hA' hB' h3.symm
  · rintro ⟨RA, RB, h⟩
    refine ⟨fun a l s => if RA a l = s then 1 else 0, fun b l t => if RB b l = t then 1 else 0,
      fun a b l s t => ?_⟩
    rw [outcome_independent, h]

/-- ★★ **Local responses with one measure cannot signal.** -/
theorem ResponseLocal.operationalNoSignalling [MeasurableSpace Λ]
    {S : SharedContextOutcomeMaps Λ} (h : ResponseLocal S) (μ : Measure Λ) :
    OperationalNoSignalling μ S := by
  obtain ⟨RA, RB, h⟩ := h
  constructor
  · intro a b b' s
    simp only [SharedContextOutcomeMaps.wingA, h]
  · intro a a' b t
    simp only [SharedContextOutcomeMaps.wingB, h]

/-- ★★★ **Bell's bound**: local responses with one probability measure cannot give the
singlet's correlations at the four CHSH settings. -/
theorem ResponseLocal.not_reproducesSingletAtCHSH [MeasurableSpace Λ]
    {S : SharedContextOutcomeMaps Λ} (h : ResponseLocal S)
    (hS : MeasurableSharedContextOutcomeMaps S) (μ : Measure Λ) [IsProbabilityMeasure μ] :
    ¬ ReproducesSingletAtCHSH μ S := by
  obtain ⟨RA, RB, h⟩ := h
  intro hrep
  refine no_compatible_global_chsh_assignment_realises_singlet μ S
    ⟨RA (chshSettingA 0), RA (chshSettingA 1), RB (chshSettingB 0), RB (chshSettingB 1)⟩
    hS (fun i j l => ?_) hrep
  rw [chshContext, h]
  fin_cases i <;> fin_cases j <;> simp [globalA, globalB]

/-- ★★★ **The corpus's singlet model, classified.** -/
theorem singletContextualModel_locality :
    (∀ C, ReproducesSingletTableAt kMuPsi singletContextualModel C)
      ∧ OperationalNoSignalling kMuPsi singletContextualModel
      ∧ ¬ OnticParamIndep singletContextualModel
      ∧ ¬ ResponseLocal singletContextualModel
      ∧ ¬ BellFactorisable singletContextualModel := by
  have hnot : ¬ ResponseLocal singletContextualModel := fun h =>
    h.not_reproducesSingletAtCHSH singletContextualModel_measurable kMuPsi
      singletContextualModel_reproduces
  exact ⟨singletContextualModel_table, singletContextualModel_no_signalling,
    fun h => hnot ((responseLocal_iff_onticParamIndep _).2 h), hnot,
    fun h => hnot ((bellFactorisable_iff_responseLocal _).1 h)⟩

/-- ★★★ **No-signalling does not give parameter independence for the single state.** -/
theorem exists_noSignalling_not_onticParamIndep :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (μ : Measure Λ) (S : SharedContextOutcomeMaps Λ),
      IsProbabilityMeasure μ ∧ OperationalNoSignalling μ S ∧ ¬ OnticParamIndep S :=
  ⟨_, _, kMuPsi, singletContextualModel, inferInstance,
    singletContextualModel_locality.2.1, singletContextualModel_locality.2.2.1⟩

/-- ★★ **Measurement independence cannot be dropped from Bell's bound.** With a measure that
depends on the settings, local responses give the singlet's whole table. -/
theorem exists_responseLocal_settingDependent_singlet :
    ∃ (S : SharedContextOutcomeMaps (Sign × Sign)) (μ : MeasurementContext → Measure (Sign × Sign)),
      ResponseLocal S ∧ ∀ C s t,
        μ C {x | S.F C x = (s, t)} = ENNReal.ofReal (P_st C.a C.b s t) := by
  refine ⟨⟨fun _ x => x⟩, fun C => kMuPsi.map (singletContextualModel.F C),
    ⟨fun _ x => x.1, fun _ x => x.2, fun _ _ _ => rfl⟩, fun C s t => ?_⟩
  have e : {x : Sign × Sign | x = (s, t)} = {(s, t)} := rfl
  show (kMuPsi.map (singletContextualModel.F C)) {x : Sign × Sign | x = (s, t)} = _
  rw [e, Measure.map_apply (singletContextualModel_measurable C) (measurableSet_singleton _)]
  exact singletContextualModel_table C s t

open scoped Classical in
/-- ★★ **A deterministic model with one measure can signal.** -/
theorem exists_deterministic_signalling {b₀ b' : DetectorSetting} (hb : b' ≠ b₀) :
    ∃ S : SharedContextOutcomeMaps Unit,
      ¬ OperationalNoSignalling (Measure.dirac ()) S := by
  refine ⟨⟨fun C _ => (if C.b = b₀ then Sign.plus else Sign.minus, Sign.plus)⟩, fun h => ?_⟩
  have h1 := h.1 b₀ b₀ b' Sign.plus
  simp [SharedContextOutcomeMaps.wingA, hb] at h1

end CSD.RecordLayer

end
