# Cell-law scoping: what forces the outcome rates, and what does not

**Status:** created 2026-09-04, **resolved the same day**. Scopes `specs/POSITS.md` Posit 1. Stage 1
is done (`CsdLean4/RecordLayer/CellLawFreedom.lean`); the characterisation landed by a **different
route** — argument A below, formalised at the linear level in
`CsdLean4/RecordLayer/CellLawForced.lean` (`torusGenerated_eq_momentMap`). The frame-function
stage 2 was **declined, not attempted**, and its cost analysis is kept below as the record of why.
**2026-12-12:** a third route, argument D (composite consistency), is proved as a characterisation;
its premise is audited in its own section and is not derived.
**2026-12-13:** the author closed argument D's route; nothing further is owed on it (see the end of its section).

## The question

`RecordLayer/GlobalBasin.lean` defines `momentContext : ContextField N`, whose rate is the
Fubini–Study torus moment map, and `globalBasin_born` reads the Born weights off the fibre partition
at that field. Corpus prose has described this as *the rates being forced by the Kähler structure,
not injected*. The question this note scopes: **forced by what, exactly, and verified where?**

Three candidate forcing arguments, and they have very different standing.

| # | Argument | Standing |
|---|----------|----------|
| A | Symplectic: a rate field **generating** the torus is the moment map | ✅ **PROVED** at the linear level — `torusGenerated_eq_momentMap` |
| B | Symmetry: the rates are torus-**invariant** and normalised, hence the moment map | ❌ **Invalid** — refuted, stage 1 |
| C | Cross-basis consistency: a rate field additive under merging outcomes is a frame function | ⛔ **DECLINED** — costs noncontextuality; not needed once A landed |
| D | Composite consistency: a joint law on two qubits that does not signal however the four cells are shared between two parties is the Born law | ✅ **PROVED** as a characterisation (2026-12-12) — `compositeCellLaw_eq_self_of_factorisations`; its premise is audited below and is **not** derived |

The prose sites were, in effect, asserting A while citing Lean lemmas that only support B — and B is
false. That is the defect: not the claim, but its attribution.

## Stage 1 — done (2026-09-04)

`RecordLayer/CellLawFreedom.lean` builds `sqRate p i = (momentMap p i)² / ∑ₖ (momentMap p k)²` and
shows it is a `ContextField` in good standing (`sqContext`) with every property the corpus verifies
of the moment map:

* torus-invariant — `sqRate_phaseDiag_invariant`
* normalised, non-negative, measurable — the `ContextField` fields
* the same support — `sqRate_eq_zero_iff`
* it drives the whole basin machinery — `globalBasin_prob_sqContext`

and yet **★★ `rate_field_not_forced_by_torus_symmetry`**: at `[(2,1,1)] ∈ ℂℙ²` the moment map gives
outcome `0` the rate `⅔` while `sqRate` gives `8/9`. So argument **B is refuted**. At the time this
was written B was the only one of the three the Lean corpus verified, which made the cell law a bare
posit relative to the machine-checked corpus. That held for about an hour — see argument A below.

**What stage 1 does not do.** It does not touch argument A. `sqRate` is torus-invariant but is not a
moment map — there is no `ι_{X_i} ω = d(sqRateᵢ)` — so the symplectic uniqueness argument stands
untouched, and the corrected prose must keep it rather than deny it. Nor does stage 1 claim that
*nothing* in the corpus distinguishes the two fields: the Duistermaat–Heckman pushforward results
(`fs_moment_pushforward_uniform`, `fs_moment_joint_dirichlet_N`) and the flow-carved witness
(`shearDeIsolationInteraction`) are proved asymmetries. They are asymmetries, not characterisations,
and no record-layer selection argument currently invokes them.

## Argument A — LANDED (2026-09-04), and it is the answer

`RecordLayer/CellLawForced.lean`. The gap between A and B is one word: `sqRate` is **invariant**
under the torus; the moment map **generates** it. Generation is the moment-map equation
`ι_{X_i} ω = dΦᵢ`, and it does pin the field.

* ★ `isPhaseHamiltonian_coordEnergy` — the coordinate energy `‖xᵢ‖²/2` generates the `i`-th phase
  rotation. This is the instantiation, at the coordinate projection, of the corpus's existing
  `quadraticEnergy_hamiltonian_duality` — an ingredient that had been sitting in
  `Mathlib/Analysis/InnerProductSpace/HamiltonianVectorField.lean` unused.
* ★ `IsPhaseHamiltonian.eq_coordEnergy_add` — uniqueness up to an additive constant, from
  `is_const_of_fderiv_eq_zero` on the connected flat model.
* ★★ `torusGenerated_eq_momentMap` — a `ContextField` whose rates generate the phase rotations **is**
  the moment map. Exactly, and with no side hypothesis: the additive constant dies by *homogeneity*
  (the rate is a function of the ray, the homogenisation has degree two, so `k = 4k`), not by the
  simplex axioms and not by any `N ≥ 2` assumption.
* ★ `sqContext_not_torusGenerated` — and the stage-1 rival fails the generating condition, in one
  line from the two modules together.

**Why the manifold API turned out not to be needed.** The forcing argument needs the moment-map
equation on the *vector space* `ℂᴺ`, where `ω` is constant and a single global chart covers
everything; the descent to `ℂℙᴺ⁻¹` is by explicit degree-0 homogenisation inside `IsTorusGenerated`.
The manifold statement — that this is the moment map of the `Tⁿ` action on `ℂℙᴺ⁻¹` for `ω_FS` — is
still unformalised and is **posited** (author decision 2026-09-04: Kähler and manifold structure are
a reasonable posit). Blocking on `MATHLIB-ABSENT(file:Mathlib/Geometry/Manifold/DifferentialForm)`
was the wrong read: that wall stands for the manifold form, not for forcing.

⚠️ **What A does not do.** `IsTorusGenerated` is extensionally equivalent to the conclusion, so this
is a characterisation and Posit 1 is **restated, not discharged**. Nothing in the corpus compels a
context's rates to generate its pointer torus; deriving that from the de-isolation dynamics is the
`H_int` frontier. The gain is anti-circularity — the premise mentions no probability.

## Stage 2 — DECLINED (not open, not answered)

⛔ **Do not re-raise this as queued work.** Argument A landed instead, so the corpus does not need
argument C, and taking it would *cost* something the programme is not willing to spend. Recorded
here in full because the reasoning is the valuable part, and because "we could still try Gleason"
is the kind of suggestion that recurs. The frame-function question itself remains open mathematics;
it simply no longer carries corpus status.

The candidate was this. A rate field defined for **every** orthogonal decomposition, and
additive when outcomes are merged, is a *frame function*; for `N ≥ 3` that is Gleason's hypothesis,
and Gleason's theorem would then force the rates to be `tr(ρ Pᵢ)` — the Born form.

**Why this is not a quick win, and may not be wanted at all.**

1. **The corpus's Gleason-type result points the other way.** `effect_gleason_representation`
   (`LF2/EffectGleason.lean`, Route B) fixes a *state* and varies *effects*. The cell law fixes a
   *context* and varies the *state*. Whether the one transfers to the other is genuinely open; do
   not assume it.
2. **⚠️ The cost, which is the sharpest point in this note.** Cross-basis consistency is a
   **noncontextuality** assumption. If that is what forces the cell law, then "Gleason-free" — a
   standing corpus claim — remains true of the *volume theorem* and becomes **false of the choice of
   cell law**. Those are two different claims and the distinction must survive any prose sweep.
   Buying the cell law with noncontextuality would be a real change in the programme's commitments,
   not a technical tidy-up, and CSD is on record as contextual.
3. **A single context may not constrain enough.** The record layer as built fixes one context at a
   time; a frame-function hypothesis is a statement about the whole family of contexts at once, so
   stage 2 would first have to give the record layer a notion of a *family* of contexts. That is
   structural work, not a lemma.

**Acceptance for stage 2, if it is attempted:** either a theorem that a cross-basis-consistent
`ContextField` family is `momentContext`, or an honest no-go showing what such a family would have
to assume. Either outcome closes the question; neither should be started without settling (2) first.

## Argument D — composite consistency (2026-12-12)

The author's programme of 2026-12-12 asked whether the Born cell law is forced by the consistency
of records in composite systems. This is not stage 2 above: no family of bases is used, nothing is
assumed additive under merging outcomes, and Gleason's theorem does not enter. One basis is fixed,
the product basis of two qubits.

**The composition rule tested.** The four joint cells are indexed by `Fin 4`, cell `2a + b` is
"first party reads `a`, second reads `b`", and the joint cell law is one law on the four joint
weights. A party's marginal is the sum of the rates of its two cells. Other ways of composing a
single-system law are not tested.

**What is proved.**

* `RecordLayer/CompositeCellLawFreedom.lean` — ★★ `sqContext_signals`: the stage-1 rival signals.
  At `ψ = (√2, 0, 1, 1)/2` the first party's fibre basin has measure `2/3` under `sqContext 4`, and
  `1/3` at `(1 ⊗ H)ψ`. Under the moment map it is `1/2` at both
  (`aliceBasin_momentContext_bobAct` for every unitary and state).
* `RecordLayer/ScalarCellLawUniqueness.lean` — ★★ `scalarLaw_eq_self_of_noSignal`: a scalar law
  `f(pᵢ)/∑ⱼ f(pⱼ)` with `f(0) = 0` and `f > 0` on `(0, 1]` that does not signal under real
  rotations of the second qubit is the Born law, for every finite number of outcomes. Continuity is
  not assumed. It cannot be derived either (`jumpLaw_one_ne`: `f(1)` is free), and it is not needed,
  because `f(1)` enters only at a vertex of the simplex.
* `RecordLayer/CompositeCellLawUniqueness.lean` — ★★ `compositeCellLaw_eq_self_of_factorisations`:
  a law `F` of the four weights with (B) a zero weight gets rate zero and (D₃) no signalling under
  the Hadamard matrix in each of the three ways of sharing the four cells between two parties, is
  the Born law. `compositeCellLaw_eq_self` is the corollary with (C) covariance under every
  permutation of the cells and (D) no signalling in one factorisation.
  `contextField_eq_momentMap_of_composite` states the corollary for a `ContextField 4` with
  fibre-basin measures.

**The regression counterexample.** ★ `mixLaw_regression`: `Q(p) = (1 − w)p + w(r ⊗ c)` with
`w = p₀₀p₀₁p₁₀p₁₁` keeps both marginals, so it does not signal under **any** local unitary; it is
continuous, the identity when a weight vanishes and on product distributions, and commutes with
relabelling by either party and with exchange of the parties. It is not the Born law at
`(1/2, 1/8, 1/8, 1/4)`. So no-signalling in the given factorisation, with every passive
relabelling, does not force the Born law. It fails (C) at the exchange of cells `10` and `11`
(`mixLaw_not_permCovariant`) and (D₃) in the diagonal factorisation (`mixLaw_signals_diagonal`).
Every later uniqueness claim has to exclude it.

**Each hypothesis is needed.** Without (B): the uniform law (`uniformLaw_meets_ACD`). Without (D):
the squares law (`sqLaw_meets_ABC`, `sqLaw_signals`). Without (C), or with two of the three
factorisations: `mixLaw` (`mixLaw_meets_ABD`).

### What the premises cost

| Premise | What it says | Standing |
|---------|--------------|----------|
| (A) the law is a function of the weights | torus invariance of the rate field | shared with every candidate in this note; argument A has it as a consequence, here it is assumed |
| (B) zero weight, zero rate | the support condition | `sqRate_eq_zero_iff` holds of the rival too; needed (`uniformLaw`) |
| (D) no signalling | a party's record statistics do not depend on the other party's choice of basis | proved **of** the moment map in the corpus (`LF6/NudgeLocality.lean`); here it is a requirement on records, not derived from Σ |
| (D₃) or (C) | the law of a four-cell context does not depend on how the cells are shared between two devices | **assumed.** See below |

The last row is where the weight sits. Six possible justifications were examined.

1. *Rewiring of record channels.* For one device with four outcomes every relabelling is passive, and
   (C) is free. For two devices only relabelling by each party and exchange of the parties are
   passive, and `mixLaw` commutes with all of them. Rewiring does not give (C).
2. *Reversible permutation of pointer registers.* A permutation that takes `{00, 01}` to `{00, 11}`
   is a controlled-NOT. Applied to the carrier before the reading it is a different measurement.
   Applied to the registers afterwards it needs both records in one place. It is not passive.
3. *Independence of grouping.* (D₃) is a statement of this kind: no signalling however the cells
   are grouped into two parties. It is not additivity under merging; that (`Fᵢ + Fⱼ = pᵢ + pⱼ`) is
   a conclusion of the proof. It is still a premise about several device arrangements sharing one law.
4. *The corpus's own types.* `ContextField N` is a rate field on `ℂℙ^{N−1}` and carries no
   factorisation, and the composite sector is `ℂℙ^{nA·nB−1}` itself (`RecordLayer/OnticComposite.lean`).
   A law written as one `ContextField 4` and used for every split meets (D₃) or signals. That is a
   property of the formalisation. Nothing proves that two local devices are one `ContextField 4`
   whatever the split.
5. *Spectator systems.* Not examined.
6. *Context-independent identification of the same record.* This is what (D₃) and (C) amount to:
   the same four cells with the same weights get the same rates in whichever arrangement of devices
   they are read. It is single-basis, so it is weaker than the frame-function hypothesis of stage 2,
   and "Gleason-free" stays true of the proof. It is still a noncontextuality premise about the
   apparatus, and it must be reported as one.

So the result is a **characterisation**, like argument A. Each package is equivalent to its
conclusion (the identity law meets it). Posit 1 is not discharged.

### Against argument A

| | Argument A (`torusGenerated_eq_momentMap`) | Argument D |
|---|---|---|
| System | one | two qubits |
| Premise | the rates generate the coordinate phase rotations | (B) and no signalling in three factorisations |
| Regularity | differentiable rates | none |
| Torus invariance | a consequence | assumed (A) |
| Mentions probability | no | yes: marginals of rates |
| Derived from dynamics | no | no |

Neither premise implies the other except through the common conclusion. The pointer step of the
arena accepts any law of the ray (`hamiltonianFlow_stepEnergy_of_lift_eq_zero` is generic; UD-360
and UD-366 of `unified-record-spacetime-plan.md` run laws that are not the moment map), so the
dynamics as built supplies neither premise.

**The test on the arena (2026-12-12).** `RecordLayer/CompositeCellLawDrift.lean` puts the first
party's pointer on `ℂℙ³ × T² × T²` by the pointer step, driven by that party's rate, with the
carrier idle. On a fibre where the pointer does not act back, two runs have the same pointer angle at
every time exactly when the first party's fibre basin has the same measure at the two starting rays
(`partyFlow_pointer_eq_iff_aliceBasin`). With the squares law the pointer signals
(`partyFlow_sq_signals`: the angle advances by `(2/3) g' t` from `ψ` and `(1/3) g' t` from
`(1 ⊗ H)ψ`). With the moment map it does not (`partyFlow_moment_noSignal`). The arena runs both
laws. So the criterion of argument D is now a statement about pointer angles, and it is still a
requirement, not a consequence of the flow.

**The author's decision (2026-12-12): geometry.** "The same point in the fabric can't have multiple
values." It is assumption UA-23 of `unified-record-spacetime-plan.md`.
`RecordLayer/CompositeCellLawGeometry.lean` takes it in this form: a party of the carrier has its
own point, the carrier's state with the other party traced out (`alicePoint`), and what the party's
pointer is coupled to is a function of that point (`IsPartyPointFn`). Two rays that are one point
for the party then give one value. Under this reading:

* no signalling is a consequence, not a requirement: `partyFlow_noSignal_of_partyPoint`, for every
  unitary on the other qubit;
* the moment map's party rate is a function of the party's point
  (`isPartyPointFn_aliceMomentRate`), and the squares law's is not
  (`not_isPartyPointFn_aliceSqRate`: the values `2/3` and `1/3` at one point);
* with the reading applied in each of the three splits, a context field that is a function of the
  moment coordinates and gives a zero weight rate zero is the moment map
  (`contextField_eq_momentMap_of_partyPoint`).

So row (D) of the cost table is now carried by UA-23, for each of the two qubits. Row (D₃) would
need the reading a third time, for a party whose outcome is the parity of the two outcomes.

**The author's second decision (2026-12-12): the parity reading is composite.** A device that
reports whether the two outcomes agree is two readings at two points and has no point of its own.
So UA-23 does not grant the parity split, and the three-split theorem stays conditional. What UA-23
gives is no signalling and no more: `mixContext_partyPoint_not_momentMap` — `mixContext`, the
marginal-preserving law as a `ContextField 4`, meets UA-23 for each qubit, gives a zero weight rate
zero, and is not the moment map. Argument D therefore does not single out the moment map from the
author's geometry. UA-23 is an assumption; no flow derives it, and the pointer step still builds a
pointer that breaks it.

**Closed (2026-12-13).** The author closed this route: what belongs to the pair is the fabric
of Σ, whose volume covers the joint cells; these are records, and the weight is not derived
again at the record level. The items listed here on 2026-12-12 as open are withdrawn: what rules
out `mixContext`, a derivation of UA-23 from a flow, the arena test with a flow-made local
operation, the theorem beyond two qubits, degenerate and generalised measurements, the spectator
form, and the fibre-basin form. The modules stay as proved statements about context fields.
They derive no weight, and Posit 1 stands as written.

## References

`RecordLayer/CellLawFreedom.lean` (stage 1, the refutation of B);
`RecordLayer/CellLawForced.lean` (argument A, the characterisation);
`RecordLayer/CompositeCellLawFreedom.lean`, `RecordLayer/ScalarCellLawUniqueness.lean`,
`RecordLayer/CompositeCellLawUniqueness.lean` (argument D);
`Mathlib/Analysis/InnerProductSpace/HamiltonianVectorField.lean`
(`quadraticEnergy_hamiltonian_duality`, the linear machinery A instantiates);
`specs/POSITS.md` (Posit 1, restated);
`RecordLayer/GlobalBasin.lean` (`ContextField`, `momentContext`, `globalBasin_born`);
`RecordLayer/MomentMapRace.lean` (`bornRate_eq_momentMap`); `Mathlib/LinearAlgebra/Projectivization/MomentMap.lean`
(the definition) and `LF4/MomentMap.lean` (its boundary note); `LF4/MomentUniform.lean`, `LF4/MomentDirichletN.lean` (the DH pushforward laws);
`LF2/EffectGleason.lean` (`effect_gleason_representation`); `specs/future-work.md`;
`specs/TERMS.md` (Kähler, Liouville, Hamiltonian).
