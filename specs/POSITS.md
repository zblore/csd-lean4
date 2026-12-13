# Structural posits: what the corpus assumes rather than derives

**Status:** created 2026-09-04. Companion to `specs/TERMS.md` (what words mean) and
`specs/residues.tsv` (what is unfinished). This file records the third category: places where the
corpus **posits** a piece of structure, the machinery downstream is correct, and the posit itself is
not derived from anything more primitive.

**Why it exists.** A posit is not a defect and not a residue. It does not shrink when a proof lands
elsewhere, and it will not show up in a build failure or an axiom pin — the Lean is honest, because
the posited object is a *definition* or a *structure field*, and definitions are always true of
themselves. The risk is entirely in prose: a posit restated often enough starts to read as a result.
Each entry below therefore names **what would discharge it**, so that the difference between
"assumed" and "established" stays visible.

**How to read an entry.** *Statement* is what is assumed. *Where it enters* is the Lean object.
*What backs it short of derivation* is the honest support — usually a standard unformalised
argument, or agreement with a target. *What would discharge it* is the concrete missing theorem.

---

## Posit 1 — the cell law (a context's rates generate its pointer torus)

* **Statement.** *(Restated 2026-09-04; see the ⚠️ below for what the original said.)* The rates a
  measurement context assigns are Hamiltonian **generators** of that context's coordinate phase
  rotations. Given that, they are the `i`-th Fubini–Study torus moment-map coordinate
  `momentMap p i = ‖p.rep i‖²/‖p.rep‖²` — a theorem, not a stipulation.
* **Where it enters.** `RecordLayer/GlobalBasin.lean`: `momentContext (N) : ContextField N`, a
  *definition*. Everything downstream (`globalBasin_prob`, `globalBasin_born`,
  `MomentMapRace.bornRate_eq_momentMap`, `Measurement.bornMeasurement_prob_momentMap`) is generic in
  the `ContextField` and simply returns whatever rate the chosen field supplies.
* **What backs it short of derivation.**
  1. **The standard symplectic argument, unformalised.** A moment map for the `Tⁿ` action on
     connected `ℂℙ^{N−1}` is unique up to an additive constant; sum-one and non-negativity pin the
     constant to zero, at the form's fixed scale (`IsFubiniStudyKahler`'s `ω u (J u) = ‖u‖²`;
     rescaling `ω ↦ λω` readmits a family). This argument is sound and is **not** disputed here.
     ⚠️ *Updated 2026-09-04:* the corpus now states `ι_{X_i} ω = dΦᵢ` at the **linear** level
     (`RecordLayer/CellLawForced.lean`, `IsPhaseHamiltonian`), which is what the restatement above
     rests on; only the **manifold** form is still absent, Mathlib having no symplectic manifold API.
     ⚠️ *Updated 2026-09-08:* the manifold form now exists — `Projectivization.torusField_isHamiltonianVectorField`
     (`Mathlib/Geometry/Manifold/Instances/ProjectiveSpaceMomentMap.lean`): the velocity field of the
     torus action on `ℂℙⁿ` is Hamiltonian for the Fubini–Study form with `2 ∑ θₖ momentMap` as its
     Hamiltonian, on the symplectic manifold `fsForm_isSymplectic`. ⚠️ *Updated 2026-09-08 (late):*
     the rest of the argument is formalised too — ★★ `eq_add_const_of_isHamiltonianVectorField`
     (a Hamiltonian is unique up to a constant on `ℂℙⁿ`) and ★★★ `eq_torusHamiltonian_of_nonneg_of_sum`
     (non-negativity and the sum-two normalisation, the form's scale, pin it to `2 · momentMap`;
     same module). The standard symplectic argument is now a theorem. **The posit stands as
     written**: what it asserts is that the *dynamics* generates the torus action, and no part of
     this touches that.
     See the boundary note in `LF4/MomentMap.lean` and `MATHLIB-GAPS.md`.
  2. **Two proved asymmetries** that fall short of characterisation: the moment map's `μ_FS`
     pushforward is flat / Dirichlet (`fs_moment_pushforward_uniform`,
     `fs_moment_joint_dirichlet_N`), which rival fields do not match; and `bornRate` has a
     flow-carved witness (`shearDeIsolationInteraction`), which rival fields lack.
  3. **Empirical adequacy** — it reproduces the Born weights. ⚠️ *Superseded 2026-09-04 as the
     operative reason:* `torusGenerated_eq_momentMap` is an in-corpus selection theorem whose premise
     mentions no probability, so agreement with the Born target is no longer what picks the field out.
* **⚠️ RESTATED 2026-09-04, and this is the entry's live form.** The posit is no longer *the rates
  are the formula* but **the rates generate the phase rotations of the context's pointer torus**.
  Two theorems fix that boundary from both sides:
  * `RecordLayer/CellLawFreedom.lean` — torus *invariance* does **not** pin the field.
    `sqContext` is torus-invariant (`sqRate_phaseDiag_invariant`), normalised, measurable and
    same-support (`sqRate_eq_zero_iff`), and still differs from the moment map at `[(2,1,1)] ∈ ℂℙ²`
    (`rate_field_not_forced_by_torus_symmetry`).
  * `RecordLayer/CellLawForced.lean` — torus **generation** does pin it, exactly and with no side
    hypothesis. Stated for a **bare rate field** (`generatedRateField_eq_momentMap`): no
    `ContextField` structure is used, so the simplex axioms are visibly not what does the work —
    the additive constant dies by homogeneity. `torusGenerated_eq_momentMap` is the `ContextField`
    corollary; `sqContext_not_torusGenerated` shows the rival fails the generating condition.
  * ⚠️ *Updated 2026-12-12 (composite route):* a second characterisation, from records on two
    qubits. `RecordLayer/CompositeCellLawUniqueness.lean`,
    `compositeCellLaw_eq_self_of_factorisations`: a joint law of the four weights that gives a zero
    weight rate zero and does not signal in any of the three ways of sharing the four cells between
    two parties is the Born law. `sqContext` signals (`sqContext_signals`,
    `RecordLayer/CompositeCellLawFreedom.lean`). The premise that a context's law does not depend on
    how its cells are shared between devices is assumed (`specs/cell-law-scoping.md`, argument D;
    `mixLaw_regression` is the law that fails only it). The author's decision of 2026-12-12 (UA-23,
    a party's pointer reads a function of the party's own point) gives no signalling as a
    consequence and, applied in all three splits, the moment map
    (`contextField_eq_momentMap_of_partyPoint`, `RecordLayer/CompositeCellLawGeometry.lean`). The
    third split is not granted (the parity reading is composite, decided the same day), and UA-23
    for the two qubits alone is met by a law that is not the moment map
    (`mixContext_partyPoint_not_momentMap`). On 2026-12-13 the author closed the route: the
    fabric of Σ, by its volume, covers the joint cells, and the weight is not derived again at
    the record level. **The posit stands as written.**

  **The posit count is unchanged; its quality is not.** `IsTorusGenerated` is extensionally
  equivalent to the conclusion, so this is a *characterisation*, not a discharge. What it buys is
  anti-circularity: the old premise was a Born-shaped formula feeding a derivation of Born, and the
  new premise `ι_{X_i} ω = dF` mentions no probability, no amplitude and no Born target. It is also
  **not** a noncontextuality assumption — single-context, no cross-basis family — so "Gleason-free"
  survives for the cell law as well as the volume theorem.
* **What would discharge it.** Derive `IsTorusGenerated` from the de-isolation dynamics: show that
  the interaction which creates the record generates the pointer torus, rather than assuming it.
  That is the `H_int` frontier, with `SigmaLayer/ChartIntegralCurve.lean` (chart-level Hamiltonian
  generation) the nearest precedent and `R-016` the adjacent open item. No cheap brick is expected
  there; recorded so the boundary stays visible, not as queued work.
  ⚠️ *Updated 2026-11-10 (BACKLOG ~~#355~~; gate A of the programme in
  `specs/unified-record-spacetime-plan.md`):* **the first dynamics examined does not discharge it,
  and the result is an obstruction.** On the shared arena `Σ_*` the interaction `−2 g f(θ₂) ⟨P_j⟩`
  writes a record (`RecordLayer/DiracPointerRecord.lean`). The probability of its click event
  (pointer ready at `0`, displayed at `T`, under `epistemicMeasure`) is fixed by the flow with no
  rate field (`diracClickProb_eq_lintegral`, `RecordLayer/DiracPointerClick.lean`). That probability
  is `0` for every carrier whose occupancy of the detector's site is below a cut-off
  (`diracClickProb_eq_zero_of_weight_le`), and it is at a stated distance from the expectation of
  every matrix (`exists_mul_le_abs_diracClickProb_sub_arenaObs`, `diracPointer_clickLaw`). So the
  statistics this interaction produces are not those of the rate field: the pointer is driven by the
  expectation `⟨P_j⟩`, and a threshold on such a drift is a cut-off. **The posit stands as written
  and the count is unchanged.** What the theorem narrows is the discharge route: it needs a dynamics
  in which the record is not a threshold on a drift driven by an expectation. Scope: one coupling
  form, one pointer, the uniform fibre law, and a short readout time in the instance.

## Posit 2 — the sector (`μ_FS` as the typicality measure)

* **Statement.** The ontic typicality measure on the projective base is Fubini–Study.
* **Where it enters.** The sector structure's measure field; Paper C **A5** (*projectability* —
  never "the origin of Σ").
* **What backs it short of derivation.** `fsMeasure_unique`: `μ_FS` is the unique
  `U(N)`-invariant probability measure. This is a genuine forcing result **given the symmetry**, so
  the posit is narrow — it is the symmetry requirement, not the measure, that is assumed.
* **⚠️ Not derivable from the dynamics.** `SigmaLayer/SectorPostulateNoGo.lean`
  (`flow_admits_invariant_ne_fubiniStudy`) proves a deterministic flow does not pin the sector, and
  `LF4/TypicalityForcing.lean` records the same wall. Attempts to "derive Σ" are a non-question
  (`specs/CSD-CHARTER.md`); *constraining* it, as `fsMeasure_unique` does, is the live form.
* **⚠️ This entry covers the MEASURE half only.** `AXIOMS.md` §3.3 posits more: nothing forces `π`
  to project onto the quantum-effective sector specifically, and nothing forces `G = SU(N)`. That
  `(π, G)` half is posited structural data with only two coherence conditions constraining it, and
  it is **not** discharged by `fsMeasure_unique`, which presupposes the symmetry.
* **What would discharge it.** Nothing is expected to: this is close to the floor. The honest
  statement is that the sector is posited and tightly constrained, not derived.

## Posit 3 — Liouville preservation of the flow

* **Statement.** Every time-`t` map of the constraint dynamics preserves `μL`.
* **Where it enters.** `ConstraintDynamics.flow_preserves` / `flow_preserves_volume` — a **structure
  field**, posited of every model, not derived (see `specs/TERMS.md`, "Liouville").
* **What backs it short of derivation.** The dynamics sense is what the downstream typicality
  arguments actually use (`LF4/BornFlowLinkage.lean`), and it is standard for a Hamiltonian flow.
* **⚠️ Scope** *(corrected 2026-09-09; the previous wording predated step (3))*. That this measure
  **is** the Kähler top-power volume is now a theorem on `ℂℙⁿ`:
  `Projectivization.fsVolume_eq_smul_fsMeasure` (`ω_FS^{∧n} = (4π)ⁿ · μ_FS`, 2026-09-08;
  the textbook `ω^{∧n}/n!` is a renormalisation of it). `LF4/KahlerVolumeForced.lean` proves the
  normalisation core. And preservation **is** a theorem for one Hamiltonian flow — the torus flow
  of G6: `fsVolume_map_torusUnitary_smul` (G10, 2026-09-09), a corollary of unitary invariance.
  **The posit stands as written**: it is about the *constraint dynamics*, whose measurement pieces
  are only locally Hamiltonian (the flux correction of `PiecewiseHamiltonian.lean`), so the torus
  instance does not reach it.
* **What would discharge it.** Constructing the flow from a Hamiltonian and proving preservation,
  rather than positing it as a field. The manifold-level theorem now exists (2026-09-12, Q29 = G5
  of `generator-layer-scoping.md`): `IsSymplectic.map_hamiltonianFlow_topFormMeasure_wedgePow` and,
  on `ℂℙⁿ`, `fsVolume_map_hamiltonianFlow` — the Hamiltonian flow of *every* smooth energy preserves
  the symplectic volume. What it does not reach is the constraint dynamics itself: its measurement
  pieces are only locally Hamiltonian (the flux correction), so the posit is discharged only for
  the globally Hamiltonian pieces, and stands as written for the dynamics as a whole. On the
  Schrödinger sectors this is now explicit: `manyToOneSchrodingerSetup_flow_preserves_volume_derived`
  (`LF4/SectorManifold.lean`, Q29(e)) proves the field's statement from Liouville's theorem for the
  Hamiltonian flow of `−2⟨H⟩`, without consuming the field.

## Posit 4 — the typicality reading (probability *is* volume ratio)

* **Statement.** The outcome weight is the `μL`-volume ratio
  `μL(π⁻¹Ωᵢ(M) ∩ Ω₀) / μL(Ω₀)`. Not that it *equals* a probability numerically — that it **is** one.
* **Where it enters.** Its Lean entry point is the **i.i.d. product structure of LF1's
  repeated-trial law** — where the reading stops being interpretation and becomes mathematics.
  `AXIOMS.md` §3 names it one of the three load-bearing postulates, alongside the ontic substrate
  and the sector.
* **⚠️ A second commitment rides along:** that one preparation law serves every trial — i.i.d.
  *across preparations*. Bohmian quantum equilibrium carries the analogous assumption (the shared mathematics — the continuity equation and its two single-trajectory readings — is proved in `Mathlib/Analysis/Calculus/SchrodingerCurrent.lean`, and the contrast with CSD is written out in [`bohm-nelson-scoping.md`](bohm-nelson-scoping.md), BACKLOG #46). It is
  implicit in the product measure and is registered in its own right as **Posit 8** (measurement
  independence); `specs/sigma-fibre-contextuality.md` calls it measurement-independence.
* **What backs it short of derivation.** Self-consistency: the strong law shows the reading does not
  contradict itself — typical trajectories reproduce the volume ratios as frequencies
  (`born_frequency_convergence_N`). That is a coherence check, not a derivation.
* **⚠️ This is the interpretive posit, and it is the one that cannot be argued down.** Distinct from
  Posit 2: Posit 2 says *which* measure; this says that measure *is* the probability. Every
  typicality-based programme (Boltzmann, Bohmian equivariance) carries a posit of this shape.
* **What would discharge it.** Nothing, and the register should not pretend otherwise. It is a
  choice about what probability means, not a theorem with a missing proof.

## Posit 5 — the calibrated bank (apparatus preparation)

* **Statement.** The apparatus starts in a known state: the swap witness's ancilla bank in the
  computational vertex states, the join witness's slot block-supported.
* **Where it enters.** `calibratedBank` (`RecordLayer/SwapClosure.lean`) and `join_block_luders`'s
  `hα` — definitions and hypotheses, never `axiom`s. `AXIOMS.md` §3.8. The definition site names it
  as this posit, so the code and the register agree.
* **⚠️ Its cost: one bank per measurement.** A depth-`n` record chain is an `n`-bank construction,
  so this posit is **renewed at every step**, not paid once. That is what makes the chain's status
  worth stating precisely rather than loosely.
* **⚠️ Three scope conditions travel with it,** and they are conditions on the result rather than
  gaps in it: a **rank-one, computational-basis first measurement** (degenerate first measurements
  are the recorded open construction, `RecordLayer/DegenerateLuders.lean`); **one bank per
  measurement**, as above; and the **§2a-scoped Hamiltonian origin** of the swap propagator, which
  is stated and not formalised (`R-016`'s family).
* **What backs it short of derivation.** Two results keep it honest rather than free: the Dirac form
  of the calibration is **forced** by `collapse_accuracy_bound` (approximate collapse is priced in
  ready-state improbability), and `swap_not_blockLuders` proves no fixed ray-level calibration
  serves both witnesses — so the posit is constrained from two sides.
* **⚠️ The chain is now proved to arbitrary depth, GIVEN `n` banks** (2026-09-05, CR-16).
  `csd_nstep_born` (`RecordLayer/NStepChain.lean`) proves the depth-`n` law for every sequence of
  contexts and outcomes, by induction, with each step's rate read at `chainState` — the preparation
  first, the collapsed vertex thereafter. One measurement consumes one bank, so a depth-`n` chain
  renews this posit `n` times, and that renewal is visible in the statement as the per-step
  `epistemicMeasure` rather than hidden. `csd_nstep_repeatable` supplies non-vacuity: repeating one
  basis reproduces the first outcome with probability one at every depth.
  ⚠️ State-level, not a single-arena factorisation — `two_stage_joint` does the harder `n = 2`
  arena version and generalising *it* is not done.
* **⚠️ This is "the pointer starts at zero".** A preparation-of-the-apparatus assumption, of the
  same family every measurement account makes.
* **What would discharge it.** Deriving the ready state from the dynamics rather than positing it —
  adjacent to Posit 1's discharge condition, and blocked by the same `H_int` frontier.

## Posit 6 — the unitary class

* **Statement.** The projected flow is projectively unitary (`ProjUnitary`, `LF4/BargmannSelection.lean`);
  equivalently the generator is a Fubini–Study isometry generator, equivalently the expectation of a
  self-adjoint operator.
* **Where it enters.** `LF4/ProjectedDynamics.lean`: `projectedFlow_eq_unitary_family` takes
  `hU : ∀ t, ProjUnitary d t` as a hypothesis and *chooses* the family (`choose U hU'`), so nothing
  there establishes unitarity.
* **What backs it short of derivation.** The forward half is a **theorem**: unitary ⇒ Schrödinger
  generator (`projectedFlow_schrodinger_form_of_continuous_flow`, ledger `CL-063`). What is posited
  is the class, not the consequence. It is also *motivated*: nonlinear projective evolution with
  tensor structure and local Born statistics permits signalling (Gisin 1990), which no-signalling
  forbids — a reason to believe the posit, not a derivation of it.
* **⚠️ The no-signalling route was assessed and DECLINED** (2026-09-05, `specs/cr-queue.md`). Its
  premises run backwards — the corpus's marginal stability is `unitary ⇒ stability`
  (`reduceB_local_flow_invariant` literally takes `schrodingerUnitary`), so deriving unitarity from
  it is circular — and Gisin's argument yields *linearity*, not unitarity, on top of an ensemble
  semantics that is itself a modelling choice.
* **What would discharge it, and it is much smaller than that.** The corpus reaches unitarity via
  **Wigner**, not no-signalling, and that chain is closed but for one hypothesis: branch exclusivity
  is proved (`not_projUnitary_and_projAntiunitary`), and
  `projectedFlow_unitary_of_bargmann_continuous` fires given `hTPP`, a probe triple with
  `Im Δ ≠ 0`, and **`hcont`** — continuity of the scalar Bargmann observable
  `t ↦ Δ(Φ_t p, Φ_t q, Φ_t r)`. That datum is the discharge condition. See
  `LF4/BargmannSelection.lean`.
* **✅ Reduced 2026-09-05.** `Projectivization.continuous_bargmann`
  (`Mathlib/LinearAlgebra/Projectivization/BargmannContinuity.lean`) proves the Bargmann invariant
  jointly continuous on rays — through the **open quotient map**, since `Projectivization.rep` is
  choice-defined and *not* continuous, so the obvious route is unavailable. With it,
  `projectedFlow_unitary_of_flow_continuous` (`LF4/BargmannSelection.lean`) fires on **plain
  continuity of the projected flow**: a transition-probability-preserving flow that starts unitary
  and is continuous in time is unitary at every time.
* **What would discharge it, now.** Continuity of the projected flow in `t`. ⚠️ Still a hypothesis —
  `KahlerOnticSetup` carries only `measurable_projectedFlow` — but a primitive one, and much weaker
  than unitarity. That is the whole of what remains between this posit and a theorem.

## Posit 7 — composite structure (local tomography)

* **Statement.** Local subsystems carry full matrix algebras and the composite is locally
  tomographic.
* **What backs it short of derivation.** A great deal: Artin–Wedderburn then **forces** the tensor
  product and `N_AB = N_A · N_B` (`compositeAlgReconstruction`, `CV/CompositeArena.lean`), and the
  algebraic premise is provably the record-level statement in both directions
  (`recordLocallyTomographic_iff_adjoin_eq_top`). So the posit is stated in record vocabulary rather
  than lattice vocabulary — that conversion is what brick 2 bought.
* **⚠️ Permanent boundary, registered as `R-017`.** It cannot be derived: a composite carrying
  commuting local algebras need not be locally tomographic (real-Hilbert-space QM is the
  counterexample), and local tomography alone does not select the complex field.
* **What would discharge it.** Nothing. This is a boundary, not a gap — the entry exists so that
  "the tensor product is derived" is never written without its premise.

## Posit 8 — measurement independence

* **Statement.** One preparation measure serves every measurement context.
* **What backs it short of derivation.** **Nothing, and that is the honest entry.** It is shared
  with every deterministic theory — the assumption Bell-type arguments call measurement
  independence or no-conspiracy.
* **⚠️ Settings are not represented in Σ.** The corpus does not model the apparatus setting as a
  Σ-degree of freedom, so the independence is a modelling choice rather than a derived fact. It also
  rides inside Posit 4's product structure, which is why the two entries cross-reference.
* **What would discharge it.** Nothing available. Denying it is superdeterminism, which is a
  different theory rather than a proof.

## Posit 9 — the product form of the preparation measure

* **Statement.** `μL` is a product: the base factor is `μ_FS`, the fibre factor uniform.
* **What backs it short of derivation.** The **base half is proved** — `fsMeasure_unique`
  (Posit 2). The fibre half is the product form itself
  (`epistemicMeasure_eq_disintegration`, `RecordLayer/EpistemicDisintegration.lean`).
* **⚠️ Preservation is not the same as selection, and the pair is now named.**
  `csd_equivariance` (`SigmaLayer/Equivariance.lean`) proves that on the concrete arena the flow
  carries the epistemic measure to the epistemic measure at the evolved ray *and* leaves `μL`
  invariant — unconditionally, since `manyToOneSetup` discharges `flow_preserves_volume` with a
  proof rather than positing it. None of that selects `μ_FS`; symmetry does. Cite the two together
  or the no-go below reads more negatively than the position warrants.
* **⚠️ A posit by necessity, not by omission.** The dynamical route is closed *by theorem*:
  `flow_admits_invariant_ne_fubiniStudy` (`SigmaLayer/SectorPostulateNoGo.lean`) shows a
  deterministic flow does not pin the measure. So this cannot be derived from the dynamics, and
  saying so is a result rather than an admission.
* **What would discharge it.** Nothing from the dynamics, by that theorem. Extends Posit 2 to the
  fibred Σ.

---

## Posit 10 — the record dimension of the fibre (which torus coordinates carry record content)

* **Statement.** *As the corpus stands:* the record partition of the fibre reads the **first** torus
  coordinate only. The second is the free symplectic partner and carries no record content. *As the
  author has decided (2026-10-10, BACKLOG ~~#134~~, option I3):* **it does carry record content**,
  and the single-coordinate reading is the special case. The two halves of that sentence are not yet
  the same corpus; see the ⚠️ on implementation below.
* **Where it enters.** `RecordLayer/TorusFibre.lean`: `torusCell (r) (i) = circleCell r i ×ˢ univ`,
  a *definition*, with `mem_torusCell_iff` stating the restriction as a theorem about that
  definition. `RecordLayer/GlobalBasin.lean`'s `globalBasin c i = {x | x.2.1 ∈ circleCell (c.rate x.1) i}`
  inherits it, and therefore so does everything downstream — `outcomeCode`, `recordString`,
  `LF6`'s Born clause, and the two wings of `RecordLayer/TwoWingCoarsening.lean`, which are
  coarsenings of that one selector.
* **What backs it short of derivation.**
  1. **Parity needs the second coordinate but says nothing about its role.** `TorusFibre.lean`'s
     reason for `T²` is dimensional: `ℂℙ^{N−1} × AddCircle 1` is odd-dimensional and
     carries no symplectic form. That argument delivers a second coordinate; it is silent on whether
     a record may be read from it.
  2. **Economy.** Every record theorem landed before 2026-10-10 needs one selector only —
     single-context Born weights (`volume_torusCell`, `globalBasin_prob`), the record string (#102),
     the stability bounds (`measure_drift_recordString_ne_le`). Nothing forced a second.
  3. **And it is in tension with the field side, which is support for the *other* branch.**
     `CV/RecordInfluence.lean`'s `recordStroke₂` writes **both** fibre coordinates, as two record
     channels. The corpus has therefore been running two incompatible conventions, which is what
     #131's blocker (I) was.
* **⚠️ Now constrained from one side, by theorem (2026-10-11).**
  `RecordLayer/SkewFibrePartition.lean`: ★★★ `volume_prodPartition_eq_mul` — if one
  wing's region is a `θ₁`-set and the other's a `θ₂`-set, the joint law is *exactly*
  the product of the marginals — and ★★★ `not_exists_prodPartition_of_ne_mul`: a joint
  law that is not the product of its own marginals has no such partition at all. **Read the
  hypothesis exactly**: the two wings read *different* coordinates, one each. So this does **not**
  rule out the single-selector reading, where both wings read `θ₁` and correlation is carried
  fine (`TwoWingCoarsening.measure_coarseEvent`). What it rules out is **one coordinate per wing**,
  and the posit is thereby reduced to a genuine binary:
  * **I1** — the wings share `θ₁`; `θ₂` is inert. Cost: `recordStroke₂`'s two
    channels are not the write mechanism, and "two records" means two readings of one ontic quantity.
  * **I3** — at least one wing's region reads both coordinates. Cost: the reading is
    *conditional*, so the wings are not symmetric, and no wing's record is a function of its own
    coordinate alone (`not_exists_sndSet_of_condRate_ne`).

  There is no third branch, and the middle one — two independent per-wing selectors — is now
  closed by Fubini as well as by the base-level `LF6.no_product_partition_realises_singlet`.
* **The decision, and it is the author's.** **I3**, taken 2026-10-10 on BACKLOG ~~#134~~:
  `θ₂` carries record content. `RecordLayer/SkewFibrePartition.lean` supplies the
  construction — `skewCell`, with ★★★ `volume_skewCell` giving exact Born weights for
  an arbitrary joint law and ★★★ `volume_wingBFibre` giving the second wing's marginal
  without the construction ever mentioning it.
* **⚠️ Available, but not the construction the corpus runs on.** *Updated 2026-10-11 (BACKLOG ~~#135~~):* `RecordLayer/SkewBasin.lean` now couples I3 to the base — `JointContextField`, `skewBasin`, and ★★★ `skewBasin_prob` giving the Born weight in `epistemicMeasure`, which is the statement `LF6`'s Born clause is written in. So I3
  reaches the level I1 was already at, and the decision is no longer merely recorded.
  **What is still true:** `globalBasin`, `outcomeCode`, `recordString`, `LF6`'s capstone and everything #131 has landed read `θ₁` alone. Nothing was migrated and no theorem there was retired, so the corpus *computes* with I1 while its posited answer is I3.
  **And the two are not yet at parity.** I1 has a rate field that comes from the base (`momentContext`); the only I3 field exhibited is the base-independent `constJointContext`, because `JointRates.rowPos` demands a strictly positive A-marginal at every base point and a `momentMap`-derived block marginal vanishes on some rays. That is BACKLOG #136, with the route recorded. Until it lands, do not describe I3 as a drop-in replacement for `momentContext`.
  ⚠️ *Updated 2026-11-09 (found stale by the audit for `specs/unified-record-spacetime-plan.md`):* **#136 landed on 2026-10-13 and the paragraph above is history.** `RecordLayer/JointMomentContext.lean`: `jointMomentContext b`, the moment map coarse-grained by a degeneracy map `b`, with ★★★ `skewBasin_prob_jointMomentContext`; ★★★ `jointMomentContext_rowSum` and `jointMomentContext_rowSum_single` make I1 the degenerate case of that field. So I3 has a rate field from the base. What is unchanged: nothing was migrated (the corpus still computes with I1), and the degeneracy map `b` is itself posited.
* **What would discharge it.** Derive which fibre coordinates carry record content **from the
  de-isolation dynamics**: show that the interaction creating the record writes the second channel,
  rather than choosing that it does. That is the `H_int` frontier again (Posit 1's discharge
  condition, `R-016`), and `recordStroke₂` is the field-side precedent for a two-channel write.
  Nothing cheaper will do: the posit is about what the record medium *is*, and no counting or
  measure-theoretic argument reaches it.
* **What would refute each branch.** I3 is refuted by a demonstration that the second coordinate's
  symplectic role is incompatible with carrying record content — which would force I1 and a
  different answer to #131. I1 is not refuted by anything in the corpus; it is a live option whose
  cost is stated above. Neither is refuted by the no-go, which only closes the middle.

---

## Correspondence with the external review's Part II

⚠️ **Two registers, two numberings.** This file's numbers are the repository's and are frozen; the
review's Part II numbers its own. They agree at Posit 1 and diverge after. The map:

| Review Part II | Here | Note |
|---|---|---|
| 1 — cell law | **1** | agree; but see the correction below |
| 2 — calibrated bank | **5** | |
| 3 — preparation measure | **9** (+ base half in **2**) | |
| 4 — unitary class | **6** | |
| 5 — composite structure | **7** | |
| 6 — measurement independence | **8** | |
| *(not in the review)* | **3** | Liouville preservation of the flow |
| *(not in the review)* | **4** | the typicality reading |

⚠️ **The review's Posit 1 characterisation paragraph is superseded, and in one respect refuted.**
It proposed that "`T^N`-equivariance plus a normalisation condition forces the rate field to be
exactly `momentMap`" as "a bounded, plausible theorem worth attempting (see CR-15)". CR-15 was
attempted, and **that conjecture is false**: `rate_field_not_forced_by_torus_symmetry`
(`RecordLayer/CellLawFreedom.lean`) exhibits `sqContext`, torus-invariant and normalised and
same-support, which is not the moment map. What *does* force the rate field is torus **generation**
— the moment-map equation, not the symmetry (`torusGenerated_eq_momentMap`). So the review's
"one genuine characterisation gap" is closed, but by a different theorem than the one proposed, and
the proposed one is a counterexample rather than a target. See `specs/cell-law-scoping.md`.

The review also records the measurement **trilemma** as a theorem rather than a posit — correct, and
it is deliberately absent from this register.

---

## What "frontier" means here — three different things

Three dated statements of frontier status looked contradictory, and the disagreement was real but
verbal. They were written either side of the MD-1 closure (2026-08-31) and each used "frontier" for
a different object. The trichotomy that dissolves it:

1. **Permanent boundary** — an input the Lean claim can never supply. `R-015` (which `H_int` a given
   apparatus physically realises) and `R-017` (local tomography). These never close. *Not gaps.*
   ⚠️ The two are boundaries for different reasons and the comparison only fits one: `R-015` is a
   modelling input Bohm and Everett take too, whereas `R-017` is a **structural posit on the
   composite sector** — Bohm and Everett do not assume local tomography, they assume the tensor
   product outright.
2. **Open mathematics** — a statement with a concrete Lean shape and no proof yet. `R-016` (the
   chart→arena transport of Hamiltonian generation). Closes when someone proves it.
3. **Open foundations** — a posit whose discharge condition is known but is not a Lean-shaped task.
   Posit 1's: derive `IsTorusGenerated` from the de-isolation dynamics. This is *the* reconstruction
   frontier, and it is not on any queue because it is not a brick.
   ⚠️ The definite article is a **decision**, not an oversight. The ranked-out candidate is
   **base-only context-fixed regions at `N ≥ 3`**: discharged on the fibre at every `N`
   (`GlobalBasin`), with the base-only question parked, open in both directions, and by author
   decision characterising a special case rather than gating the axiom
   (`specs/sigma-fibre-contextuality.md`). Posit 5's discharge is the same `H_int` family, so the
   singular holds.

Read that way the three statements agree:

* `specs/reconstruction-status.md` §1 — "the goal is NOT met." **True**, by (3): the reconstruction
  is complete only when the cell law is derived rather than posited.
* `specs/CSD-CHARTER.md` — what remains is "not a foundational frontier." **True of the record
  layer's machinery**, by (1) **and** (2): the charter names both residuals, so the residue there is
  a permanent boundary *plus* one open-mathematics item — not a gap in the account.
* `specs/BACKLOG.md` E5 — "the two research frontiers." **Partly stale**: the fibre-from-dynamics
  question in its mixing form was retired as mis-specified (2026-08-24) and re-executed in honest
  form (2026-08-27, `ShearDeIsolation.lean`); what survives of it is (3).

⚠️ **`G3b` / carve-out `L2` ("outcome region generated by the dynamics, not posited") is not a
single open target and should not be cited as one.** It splits: the choice of interaction is (1),
the generation statement is (2), and deriving the rate field is (3). `ShearDeIsolation.lean`
discharges `basin_rate` from a *constructed* propagator — a witness, not a derivation, and the
propagator's Hamiltonian generation is stated-not-formalised. Retiring `G3b` outright would
overclaim; splitting it is the accurate move.

---

## Conjectures — not posits

A conjecture is the opposite of a posit: **no Lean object depends on it**, no theorem takes it as a
hypothesis, and nothing downstream is correct *because* of it. It is recorded here so that the programme's
stated direction is visible at the same honesty level as its assumptions, and so that it is not mistaken
for one. Conjectures carry a `C-` prefix and are never counted among the posits.

### C-1 — spacetime from records; Σ-local, spacetime-nonlocal

*(Added 2026-09-19, out of the private notes at the author's instruction; BACKLOG #38 and #39;
scoped in `specs/records-to-spacetime-scoping.md`.)*

* **Statement.** Spacetime relations arise from the record layer, by coarse-graining over the definite
  outcomes de-isolation events leave in `Σ`, and entangled correlations are local in `Σ` and appear
  nonlocal only in that emergent description. Paper D §5.2 and §7.12 state the reading; the programme's
  own stack places the emergence downstream of measurement.
* **What is a theorem today, relative to an assumed tensor cut.** Influence along a coupling graph is
  bounded (`heisenberg_graphInteractingU_pow_supportedOn`, `commute_heisenberg_graphInteractingU_pow`,
  `norm_commutator_heisenbergFlow_le`); records across the cut are non-signalling
  (`tensorSector_no_signalling`) and Bell-violating (`bell_general_separation`, `bell_record_weight₀`); no
  local or non-contextual account of them exists (`general_ks_noNonContextualValuation`); and a joint ontic
  point is not a pair of local points (`segre_not_surjective`), so "local in `Σ`" means the manifold
  locality of the flow and nothing stronger. In one sentence: the corpus proves bounded influence and
  non-signalling correlations across an assumed cut, and conjectures that the cut is itself emergent.
* **What would establish it.** A relation between records, defined from the records rather than from the
  interaction, under which the joint flow is local; Paper D names the shape (a coarse-graining projection
  to macroscopic coordinates) and not the instance. Naming the instance is the author's decision. The
  bricks that can be built before it are priced in the scoping note (`ST-1`–`ST-3`).
* **What would refute it.** Influence outrunning every graph bound, a local record whose statistics
  depended on the remote context, or `Σ`-locality turning out to need a product decomposition of points.
  The corpus rules out the first two and shows the third is not required (the scoping note, §6).
* **Status.** Not refuted; not established; a conjecture about whether the cut is emergent, consistent
  with everything proved. Not a goal of the current reconstruction (`CSD-CHARTER.md`).

---

## Numbering

⚠️ **These numbers are the repository's.** They are cited from `AXIOMS.md` §3.10,
`specs/CSD-CHARTER.md`, `specs/reconstruction-status.md` §7a, several module headers and the
glossary, so they are **stable and must not be renumbered** — add, never resequence. The external
review's "Part II" uses its own numbering; the correspondence table above is authoritative. If a
document cites "Posit N", check which register it means.

---

## Where the posits are also listed

Keep these in step with this file, or the register stops being a register:
`AXIOMS.md` §3 (the postulate ledger — the cell law is §3.10), `specs/INDEX.md`'s AXIOMS row,
`specs/CSD-CHARTER.md` "The picture", `specs/reconstruction-status.md` §7a, and the glossary entry
`is-the-born-rule-derived`. The external review that prompted the register is tracked in
`specs/cr-queue.md`. `specs/unified-record-spacetime-plan.md` (the contract of the programme "From
`Σ` to physical spacetime") lists the posits again as its Register 1, by this file's numbers, with
what each means on the shared arena; it adds no posit and changes none.

⚠️ **`AXIOMS.md` §3 currently registers Posits 1–5 only.** Posits 6–9 arrived 2026-09-05 from the
review's Part II, and Posit 10 on 2026-10-11; none has a §3 section yet, and `CR-6` covers the
unitary class specifically. Adding them is queued, not forgotten.

⚠️ **Known undercount, deliberately not fixed here.** `README.md` and `docs/TOUR.md` both carry a
"what is posited and not derived" inventory that omits the cell law. Those are landing-surface
documents (CONVENTIONS §10) and change only when a headline claim changes, so the line is queued
for the next headline-touching landing rather than patched now. Recorded so it is not lost.

## Adding an entry

## Posit 11 — the Lorentzian kinematics of the arena's carriers

* **Statement.** The carriers of the arena of UA-18 (`specs/unified-record-spacetime-plan.md`)
  are lattice Dirac particles: the messenger's packet moves at a band velocity bounded by the
  limiting speed `1`, and a two-level clock moving at `v` has its rest gap times `√(1 − v²)`
  as its gap, up to a stated error. The records of M6 reproduce this kinematics; they do not
  produce it.
* **Where it enters.** `diracHam` and `deviceHam` on the ring with `ringHop`, *definitions*,
  as the carriers' matrices of `wallRunAt` (`RecordLayer/UnifiedWallOpen.lean`).
* **What backs it short of derivation.** Theorems about those definitions:
  `wall_observer_clock_rate_relation` (the rate relation with the error `κ`),
  `radar_family_rates` (the band velocities of the family). They show the definitions have
  the kinematics; they do not say why the carriers of `Σ` are of this kind.
* **What would discharge it.** A theorem that derives the carriers' dispersion from the
  structure of `Σ` and its flow, with no Dirac matrix chosen by hand. None is known, and the
  contract calls a pass at gate B "an operational reconstruction" for this reason.

A new entry belongs here when all three hold: the object is a definition or structure field; prose
elsewhere describes it in language stronger than "posited"; and no theorem in the corpus derives it.
Give it the five headings above, and in particular **do not add an entry without a "what would
discharge it" line** — an entry that cannot say what would settle it is a confession, not a record.
