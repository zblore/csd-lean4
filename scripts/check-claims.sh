#!/usr/bin/env bash
# check-claims.sh
#
# Machine-enforces the QUANTITATIVE / SEMANTIC honesty claims that the other
# guards (check-connectivity / check-sector-linkage / check-axiom-imports) do
# NOT check — the drift surface where the "nine vs eleven" and "hpos" desyncs
# lived. The canonical facts are the CLAIMS block below (single source of truth,
# version-controlled, diffable); the checks assert the CODE matches them.
#
# It checks:
#   (1) the imported-axiom SET (real `axiom` declarations, comments stripped)
#       equals the declared set  — the "exactly one axiom" claim.
#   (2) the `:= True` placeholder SET equals the declared inventory
#       — catches new vacuity regressions.
#   (3) FiniteQMClosure has the declared number of fields
#       — catches the "nine vs eleven" class of drift.
#   (4) every declared backing theorem still EXISTS as a declaration
#       — catches a rename/deletion silently orphaning a CONNECTED claim.
#   (5) the forbidden A5-overclaim phrases are absent from the forward-claim docs.
#   (6) EPISTEMIC STATUS: no settled-claim word ("provably", "DISSOLVED", "is
#       complete") sits beside a non-proof artifact (a Python experiment, numerics,
#       a hypothesis field), and a blocklist of never-acceptable phrases is absent.
#       Added 2026-07-28. Regression-tested against commit 4a31220: it fires on all
#       three overclaims an external review found there, plus three more instances
#       of the same class that a manual sweep had missed.
#
#       KNOWN LIMIT — it is a co-occurrence rule, so it only sees an overclaim that
#       cites weak evidence ON THE SAME LINE. A bare "the goal is met", with nothing
#       weak beside it, is invisible to it; two such lines in reconstruction-status.md
#       had to be found by reading. This check narrows the surface; it does not close it.
#       Checks (7) and (8) below were added to attack exactly that residue.
#   (7) SYMPLECTIC-VOCABULARY INVENTORY: every declaration whose NAME contains a
#       load-bearing geometric word (Liouville / symplectic / Kähler) must appear in
#       the declared inventory, each entry carrying the arena and its DIMENSION PARITY.
#       Added 2026-08-04 after the fifth external review found `nullSeamLiouville` on
#       S^1 x CP^2 — real dimension 5, ODD, hence not symplectic, so "Liouville" was
#       unearned. The name was a claim in an identifier, where nothing could check it.
#       This is the corpus's SECOND odd-dimension slip (the fibred-Σ mislabel was the
#       first), which is why it gets a guard rather than a resolution to be careful.
#       Set equality, so a NEW such name fails loudly and forces a conscious parity
#       justification; renaming to a construction-describing name (nullSeamMeasure)
#       is the other way to pass.
#   (7d) ABSTRACT-SIGMA INSTANTIATIONS: every declaration whose RESULT type is
#       `KahlerOnticSetup` must appear in a declared inventory with a verified EVEN
#       Sigma parity. Added 2026-08-06 (BACKLOG D2): (7a-c) see NAMES, so an abstract
#       setup — whose `Sigma` is a structure field with no parity claim of its own —
#       could be instantiated at an odd-dimensional Sigma with no name changing.
#   (8) OPEN-SCOPE INVENTORY: per-file counts of the honest-scope phrases ("remains
#       open", "recorded extension", "not claimed here"). Added 2026-08-04, same
#       review: MeasurementCapstone.lean still said the conditioned mixed update
#       "remains open" hours after MixedLuders.lean closed it.
#
#       KNOWN LIMIT (narrowed 2026-08-06, not closed) — this fires when such a claim is
#       ADDED or REMOVED, not when the underlying fact changes underneath a claim that
#       stays put. Check (8b) attacks the tracked half of that residue.
#
#       ASYMMETRY, recorded 2026-08-06: this whole family polices OVERclaim. An
#       UNDERclaim — a doc selling the corpus short — is invisible to every check here.
#       Exhibit: README carried "Born statistics established at the selector level only"
#       for two days after povm_sector_born discharged it; nothing fired, because no
#       guard has a notion of a doc claiming less than the theorems deliver. Accepted as
#       out of scope (an underclaim is honest, merely stale); the release-pass discipline
#       — re-read the front page at each tag — is the compensating control.
#   (8b) SCOPE-EXPIRY LEDGER: each open-scope file carries the BACKLOG row its boundary
#       waits on (or `none`); when that row is struck DONE, this FAILS until the site
#       is re-read and superseded at source. Added 2026-08-06 (BACKLOG D1). The `none`
#       half — permanent boundaries and rowless extensions — remains untracked by
#       construction; the improvement is that every boundary is now CLASSIFIED, and
#       the tracked ones expire mechanically.
#
# Scope: the core QM library. (The ecdsa.fail / ECDLP track was extracted to its own
# repository 2026-07-20 and is no longer present here.)
#
# Usage:  bash scripts/check-claims.sh   (grep/awk only, no Lean build)
#
# PERFORMANCE — this header said "seconds" for a year; measured 2026-08-04 on
# Windows/git-bash it was 6m51s (user 1m05, sys 7m35: almost pure process-spawn
# cost, ~2500 forks from the per-file `while read` loops in checks (1) and (2)).
# "Seconds" was a Linux-CI figure that never held on the author's machine, which is
# why a guard advertised as pre-commit-cheap was in practice only ever run inside
# the long gate chain. Checks (1) and (2) now batch through xargs with a raw-grep
# fast path, and the newer checks (7)/(8) batch by construction.

set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
SRC="CsdLean4"

# ------------------------------------------------------------------ CLAIMS ----
# THE canonical source of truth. Update HERE when the code legitimately changes;
# the checks below fail loudly if code and these facts disagree.
#
# ZERO imported axioms. `busch_effect_gleason` was the last one; it was discharged
# 2026-07-21 (proved in LF2/EffectGleason.lean as
# `OperationalPackage.effect_gleason_representation`). The corpus now stands on the
# foundational triple alone (propext / Classical.choice / Quot.sound); even the
# measure-bridge realisers `cp_measure_bridge` / `k_measure_bridge` are proved
# theorems, not axioms (see AXIOMS.md §2). This gate now fails loudly on ANY
# `^axiom ` declaration under CsdLean4/ — the zero-axiom posture.
DECLARED_AXIOMS=""

# All Kähler `:= True` placeholders were de-vacuumed 2026-07-19 (IsKahlerSector →
# IsFubiniStudyKahler, the proved pointwise FS Kähler compatibility; the trivial
# witness's IsLiouvilleKahlerVolume → IsProbabilityMeasure). Inventory now empty:
# a new `:= True` anywhere is a fresh vacuity regression the check below catches.
DECLARED_PLACEHOLDERS=""

FINITEQMCLOSURE_FIELDS=11

DECLARED_BACKING_THEOREMS="unifiedFiniteQMClosure
unified_projectiveSector_capstone
manyToOneSchrodingerSetup_both_pillars
manyToOneSchrodingerSetup_schrodinger_derived
bornRegion_fs_measure
born_frequency_convergence_N
conditioning_luders_effect_equivalence
flow_admits_invariant_ne_fubiniStudy
compositeAlgReconstruction"

FORBIDDEN_PHRASES=(
  "A5 is closed"
  "the sector is no longer posited"
  "derives the sector from the deterministic flow"
)
# Docs that make FORWARD claims and so must never contain the overclaims — even
# as text. (connectivity-manifest.md legitimately QUOTES them in its ❌ list, so
# it is deliberately NOT scanned here; check-connectivity covers README/INDEX.)
FORWARD_DOCS=("README.md" "specs/reconstruction-status.md")

# The A5-mislabel aliases. Paper C's Axiom A5 is the *quantum-effective /
# projectability* condition on Hamiltonians (H = h∘π + δH, sup‖d(δH)|_V‖ ≤ ε), which
# SELECTS the sector — it is NOT the sector-origin question. The sector-origin gap
# (the origin of (Σ,π,μL)) is SO-1. These aliases wrongly attach "A5" to the origin
# and MUST NOT reappear in the forward-claim doc surface. (SO-1 was formerly, and
# also wrongly, tracked as "SL-1".)
FORBIDDEN_ALIASES=(
  "A5 / SL-1"
  "A5/SL-1"
  "A5 sector origin"
  "A5→D1"
  "A5 → D1"
)
# Cleaned forward-claim docs (all swept in the 2026-07-23 honest-alignment closeout).
# Unlike FORWARD_DOCS above, these do NOT quote the old overclaims, so they can be
# scanned for the new aliases without false positives.
ALIAS_DOCS=("README.md" "AXIOMS.md" "CLAUDE.md" "specs/reconstruction-status.md" \
            "specs/connectivity-manifest.md" "specs/INDEX.md" "specs/BACKLOG.md" \
            "specs/future-work.md")

# ------------------------------------------------------ EPISTEMIC-STATUS SCAN --
# Added 2026-07-28 after an external review found three overclaims that every
# existing guard passed over silently. The defect class is NOT a false statement —
# it is a STRONG claim word attached to a WEAK artifact:
#
#   "provably dead"                 cited to a Python experiment + an informal argument
#   "DISSOLVED — not a research problem"   while the same doc and the Lean docstring
#                                          both said the obligation was open
#   "the reconstruction of QM is complete" while the partition was prep-indexed
#
# None of (1)–(5) can see this: they check axiom sets, field counts, declaration
# existence and a fixed A5 phrase list. This one is a CO-OCCURRENCE rule — a strong
# word is only a defect when the evidence cited beside it is weak — plus a small
# blocklist of phrases that are never acceptable unretracted.
#
# Lines that are themselves RETRACTIONS are exempt, otherwise the scan fires on its
# own corrections (which necessarily quote the old wording).
# 2026-07-29: sigma-fibre-contextuality.md was NOT in this list and so was never scanned --
# it still read "necessarily in the fibre" three days after that claim was retracted
# elsewhere. A scan is only as good as its file list; add new claim docs here.
EPISTEMIC_DOCS=("README.md" "EMPIRICAL.md" "AXIOMS.md" "specs/BACKLOG.md" \
                "specs/record-layer-plan.md" "specs/active-todo.md" \
                "specs/CSD-CHARTER.md" "specs/reconstruction-status.md" \
                "specs/connectivity-manifest.md" "specs/future-work.md" \
                "specs/INDEX.md" "specs/sigma-fibre-contextuality.md"
                "docs/FROM-POSTULATES-TO-QUANTUM-COMPUTERS.md"
                "specs/records-to-spacetime-scoping.md"
                "specs/feynman-continuum-scoping.md"
                "specs/unified-record-spacetime-plan.md")

# Words asserting that something is SETTLED.
EPISTEMIC_STRONG='provably|proves|proved|proven|no-go|[Dd]issolved|DISSOLVED|discharged|is complete|are complete|fully solved|settled|refuted|NOT A TARGET|confirmed dead'

# Markers that the ARTIFACT being cited is not a proof.
#
# Deliberately narrow. The first draft also listed "posited", "assumed", "conjecture",
# "informal" — and fired on five honest README lines, because those words are how a
# careful author FLAGS weak evidence. Penalising them would train exactly the wrong
# behaviour. Only artifact types belong here: a script, a number, a hypothesis field.
# Specific known-bad wordings are handled by the blocklist below instead.
EPISTEMIC_WEAK='scripts/experiments|\.py\b|numerics|numerically|Monte Carlo|hypothesis field'

# Retraction / self-correction context — these lines legitimately quote the bad wording.
EPISTEMIC_EXEMPT='retracted|RETRACTED|overclaim|overstated|was wrong|is lifted|no business|previously read|previously ended|corrected 20|CORRECTED 20|Corrected 20'

# Phrases that are never acceptable outside a retraction, whatever else the line says.
EPISTEMIC_BLOCKLIST=(
  "provably dead"
  "reconstruction of QM is complete"
  "no separate flow to derive"
  "not a research problem"
  # E5(b), 2026-08-23. E4 (Thermo/Equilibration.lean) is a CONDITIONAL: its
  # consequent holds only given (i) a mu_FS-preserving flow and (ii) quantitative
  # correlation decay with a summable envelope. Neither is proved for any Sigma, and
  # not_hasCorrelationDecay_blockPop_of_periodic shows periodic flows CANNOT satisfy
  # (ii) for a nontrivial subsystem. These phrasings drop the antecedent and are the
  # exact overclaim the arc plan asked to be blocked at the doc surface.
  "equilibration is derived"
  "equilibration is proved"
  "the flow is shown to mix"
  "mixing is established"
  "CSD derives thermalisation"
  "CSD derives thermalization"
)
# ------------------------------------------------------------------------------

fail=0
say_fail() { echo "  FAIL  $1"; fail=1; }
say_ok()   { echo "  ok    $1"; }

# Strip Lean block comments (/- .. -/, /-- .. --/, /-! .. -/) so docstring prose
# beginning with a keyword is not mistaken for a declaration.
strip_comments() {
  awk '
    { line = $0
      while (length(line) > 0) {
        if (inc) { i = index(line, "-/"); if (i == 0) { line=""; break }
                   line = substr(line, i+2); inc = 0 }
        else     { i = index(line, "/-"); if (i == 0) break
                   pre = substr(line, 1, i-1); line = substr(line, i+2); inc = 1
                   printf "%s\n", pre }
      }
      if (!inc && length(line) > 0) print line
    }' "$1"
}

srcfiles() { git ls-files "$SRC/**/*.lean" 2>/dev/null; }

# --------------------------------------------- SYMPLECTIC-VOCABULARY INVENTORY --
# Declarations whose NAME asserts geometric content. Each MUST record the arena and
# its real-dimension parity: symplectic/Kähler/Liouville require EVEN dimension.
# Adding a name here is a claim; if you cannot fill in the parity line, rename the
# declaration after its construction instead (e.g. `…Measure`, not `…Liouville`).
DECLARED_SYMPLECTIC_VOCAB="arenaLiouville
fieldHamiltonian
interactionHamiltonian
IsHamiltonianCurve
IsPhaseHamiltonian
hamiltonianField
hamiltonian
hamiltonianVectorFieldOf
hamiltonianShift
HasHamiltonianRealisation
IsForcedKahlerVolume
IsFubiniStudyKahler
kahlerConstraintDynamics
kahlerFstSector
KahlerOnticSetup
kahlerProjectiveSector
ofKählerPreparation
ofKählerPreparationFlow
pointerLiouville
relFieldHamiltonian
trivialKahlerOnticSetup
IsSymplectic
IsHamiltonianVectorField
IsLocallyHamiltonian
torusHamiltonian
schrodingerHamiltonian
hamiltonianVectorAt
hamiltonianVectorField
localHamiltonianVector
hamiltonianVectorFieldSection
IsAlmostKahler
IsKahler
IsSymplecticBasis
standardSymplecticBilin
standardSymplecticMulti
standardSymplecticForm"
#
# PARITY LEDGER (why each name is earned).
# ⚠️ Corrected 2026-08-04, same day it was written: the first draft asserted "all on
# CP^{N-1} (x T^2) sectors: even factors only" for five names at once. Three of them
# do not fix an arena at all — they abstract over `Sigma : Type*` — so a parity claim
# about them was not merely unverified, it was not even well-formed. Writing an
# unchecked justification into the guard that exists to stop unchecked justifications
# is precisely the failure mode this check is for; it was caught by reading the
# definitions when asked whether the check had actually been run.
#
#   HAMILTONIAN NAMES — the word was added to this check 2026-08-04. CONVENTIONS 8.3a
#   listed "Hamiltonian" as claim-bearing from the day it was written, but the guard's
#   pattern did not include it — which is exactly how `shear_piecewise_hamiltonian` (a
#   THEOREM; see the theorem-level inventory below) escaped the sweep that caught
#   `nullSeamLiouville`. The rule and the guard disagreed, and the guard lost. For these
#   the question is not parity but GENERATOR EXHIBITED?:
#     hamiltonian / fieldHamiltonian / relFieldHamiltonian — CV energy matrices: Hermitian,
#       with eigenvalue equations proved. The word names an OPERATOR, not a flow.  EARNED.
#     interactionHamiltonian — (Interaction.lean, CV-7, 2026-08-07) diagonal real
#       potential matrix: Hermitian PROVED (interactionHamiltonian_isHermitian) and the
#       GENERATOR ROLE EXHIBITED — interactingU_eq_exp proves the drive is
#       exp(-(i tau).(H_field + lam.V)). Same pattern as fieldHamiltonian.       EARNED.
#     hamiltonianField — (ChartBracket.lean, A3) the vector field `(∂_y H, −∂_x H)` in a
#       DARBOUX CHART, written out explicitly. The name is earned because in canonical
#       coordinates the field IS that formula: no `ω⁻¹` is invoked, nothing is asserted.
#       Caught by this very check when it was added, 2026-08-04.        EARNED (chart-level).
#     HasHamiltonianRealisation — a Prop DEMANDING an explicit Hermitian `H` with
#       `U t = exp(-itH)`; `productProjectedFlow_hasHamiltonianRealisation` exhibits one.
#       This is CONVENTIONS 8.3a option (1) done right.                            EARNED.
#     hamiltonianVectorFieldOf — (HamiltonianVectorField.lean, A4's linear fragment,
#       2026-08-06) the ω-dual `-(J w)` of a gradient representative. The word is earned
#       by the DEFINING-EQUATION THEOREM in the same module:
#       `fundamentalForm_hamiltonianVectorFieldOf` proves `ω (X w) v = g w v`, i.e.
#       `ι_X ω = dH` once `w` is the gradient (`hamiltonian_duality`). Flat model,
#       constant ω; the manifold statement stays §2a.                EARNED (linear-level).
#     hamiltonianShift — (RecordLayer/HamiltonianShift.lean, brick 3 of the frozen-base
#       scoping, 2026-09-02) the torus shift fed to `jointLift`. The word is earned by the
#       GENERATION THEOREM in the same module: `strokeCurve_hasDerivAt_hamiltonianField`
#       proves the chart curve with frozen positions and accumulating momenta is an
#       integral curve of the explicit stroke Hamiltonian `strokeH` (time-dependent, in
#       the ChartBracket Darboux chart, on regular data), and
#       `hamiltonianShift_eq_strokeCurve_one` says the shift IS that curve's endpoint.
#       Nonvanishing of the shift and the arena-manifold identification are NOT claimed
#       (R-016).                                              EARNED (chart-level).
#     IsPhaseHamiltonian — (RecordLayer/CellLawForced.lean, CR-15 stage 2, 2026-09-04) a Prop
#       DEMANDING the defining equation itself: `ω (phaseGen i x) v = dF x v`, i.e. ι_X ω = dF
#       with X the explicit i-th phase-rotation generator `-(i · Pᵢ x)`. Nothing is asserted by
#       the name that the predicate does not spell out, and an inhabitant is exhibited in the
#       same module (`isPhaseHamiltonian_coordEnergy`: the coordinate energy ‖xᵢ‖²/2 generates
#       the rotation), so it is not vacuous. Flat model ℂᴺ, constant ω; the manifold moment-map
#       statement stays posited per the author decision of 2026-09-04.  EARNED (linear-level).
#
#     IsSymplectic — (Mathlib/Geometry/Manifold/SymplecticForm.lean, 2026-09-07) a Prop DEMANDING
#       the two obligations the word carries, for a C^infinity 2-form on a real boundaryless
#       manifold: closedness `alpha.mextDeriv = 0` (the staged manifold exterior derivative) and
#       non-degeneracy at every point (`v ≠ 0 → ∃ w, alpha x (v, w) ≠ 0`). Nothing is asserted by
#       the name that the fields do not spell out. Parity: pointwise non-degeneracy of an
#       alternating 2-form forces EVEN dimension wherever it is inhabited; the one inhabitant
#       in-tree is `fsForm_isSymplectic` on CP^n (Fin n → ℂ model, real dim 2n).
#                                                                  EARNED (manifold-level).
#     IsHamiltonianVectorField / IsLocallyHamiltonian — (Mathlib/Geometry/Manifold/
#       HamiltonianVectorField.lean, 2026-09-08, brick G1 of generator-layer-scoping.md) Props
#       DEMANDING the defining equations themselves, at manifold level: `α x (X x, v) =
#       mfderiv H x v` for every x and v, and `mextDeriv (ι_X α) = 0`. Nothing is asserted by the
#       names that the equations do not spell out; no existence, no smoothness, no inhabitant is
#       claimed (the CP^n inhabitant is brick G6). The lemmas about the predicate live in its own
#       namespace (`IsHamiltonianVectorField.mfderiv_apply_self`, `.eq_of_nondegenerate`,
#       `.unique_of_isSymplectic`, `.add`, `.smul`, `.const`) and assert nothing beyond it. Parity:
#       whenever the predicate is combined with non-degeneracy (its uniqueness lemma) the
#       dimension is EVEN by the same argument as IsSymplectic; the predicate alone fixes no arena.
#                                                                  EARNED (manifold-level).
#     torusHamiltonian — (Instances/ProjectiveSpaceMomentMap.lean, 2026-09-08, brick G6) the real
#       function 2 ∑ θ_k · momentMap p k on CP^n. The word is earned by the GENERATION THEOREM in
#       the same module: torusField_isHamiltonianVectorField proves ι_X ω_FS = d(torusHamiltonian)
#       on the MANIFOLD for the velocity field of the torus action (itself proved to be that
#       velocity, hasDerivAt_chartFun_torusUnitary). Arena CP^n, real dimension 2n.   EVEN.
#                                                                  EARNED (manifold-level).
#     schrodingerHamiltonian — (Instances/ProjectiveSpaceSchrodingerFlow.lean, 2026-09-09, brick
#       G13) the real function -2 ⟨H⟩ = -2 ⟪z, Hz⟫.re/‖z‖² on CP^n, for a Hermitian H. The word
#       is earned by the GENERATION THEOREM in the same module:
#       schrodingerField_isHamiltonianVectorField proves ι_X ω_FS = d(schrodingerHamiltonian) on
#       the MANIFOLD for the velocity field of the flow exp(-itH) • p (itself proved to be that
#       velocity, hasDerivAt_chartFun_schrodingerUnitary); G6's torus is the diagonal case
#       (schrodingerHamiltonian_neg_diagonal). Arena CP^n, real dimension 2n.        EVEN.
#                                                                  EARNED (manifold-level).
#     hamiltonianVectorAt / hamiltonianVectorField — (Geometry/Manifold/HamiltonianVectorField.lean,
#       2026-09-09, brick G2) the vector (ω♭ₓ)⁻¹ L at a point where the 2-form family is
#       non-degenerate, and the family x ↦ (ω♭ₓ)⁻¹ (dH_x). The word is earned by the theorems
#       beside them: apply_hamiltonianVectorAt (α x (X_L, ·) = L) and
#       hamiltonianVectorField_isHamiltonianVectorField (the family IS a Hamiltonian vector field
#       of H, G1's predicate), with uniqueness IsHamiltonianVectorField.eq_hamiltonianVectorField.
#       Generic manifold over a finite-dimensional real model; parity as G1's predicate (EVEN
#       whenever non-degeneracy holds everywhere — the same argument as IsSymplectic).
#                                                                  EARNED (manifold-level).
#     localHamiltonianVector / hamiltonianVectorFieldSection — (HamiltonianVectorField.lean,
#       2026-09-09, brick G3) the field read in a chart (ContinuousLinearMap.inverse of curryLeft
#       of the local representative, applied to the chart derivative of H), and the field bundled
#       as a C^∞ section of the tangent bundle. The word is earned by
#       trivializationAt_hamiltonianVectorField_snd (the chart reading IS the trivialised field of
#       G2) and contMDiff_hamiltonianVectorField (the section is C^∞). Same arena and parity as
#       hamiltonianVectorField above.                              EARNED (manifold-level).
#     IsAlmostKahler — (Geometry/Manifold/HamiltonianVectorField.lean, 2026-09-09, brick G7) the
#       PREDICATE: a symplectic form (IsSymplectic, so closed and non-degenerate, EVEN) with a
#       compatible almost complex structure J — J² = -1, J-invariance, taming β (J v, v) > 0 —
#       whose metric g = β (J ·, ·) is symmetric and positive definite (metric_comm,
#       metric_self_pos). "Almost" is deliberate: integrability of J (Nijenhuis) is NOT part of
#       it. Inhabited by fsForm_isAlmostKahler (CP^n with J = i·, real dimension 2n).   EVEN.
#                                                                  EARNED (manifold-level).
#     IsKahler — (Geometry/Manifold/HamiltonianVectorField.lean, 2026-09-10, brick G14a) the
#       PREDICATE: IsAlmostKahler (so symplectic, EVEN) plus integrability in the ATLAS sense —
#       J is the model's complex structure J₀ through the tangent trivialisation of every chart
#       (field J_symmL), whence every chart transition is holomorphic
#       (IsKahler.fderiv_chart_transition_comm). The textbook definition (complex manifold +
#       Hermitian metric + closed fundamental form). The tensor form (Nijenhuis) is NOT stated
#       (G14b, queued). Inhabited by fsForm_isKahler (CP^n, real dimension 2n).   EVEN.
#                                                                  EARNED (manifold-level).
#   CONCRETE ARENA — parity verified by reading the definition:
#     arenaLiouville          — UnifiedArena: CP^{N-1} x T^2 x (bank), even factors.  EVEN.
#     pointerLiouville        — PointerArena: CP^{N-1} x T^2 x CP^K, 2(N-1)+2+2K.     EVEN.
#     IsFubiniStudyKahler     — pointwise Kähler compatibility on a complex
#                               inner-product space (KahlerForm.lean); complex ⇒      EVEN.
#     IsForcedKahlerVolume    — `Measure (CPN N)`, i.e. CP^{N-1}: dim 2(N-1).         EVEN.
#     trivialKahlerOnticSetup — Sigma := ℙ ℂ (EuclideanSpace ℂ (Fin N)) = CP^{N-1}.   EVEN.
#     ofKählerPreparation(Flow) — CPN 4 = CP^3, dim 6.                                EVEN.
#
#   kahlerFstSector — (2026-08-21, Q28, SigmaLayer/PreparationDensity.lean) the base
#     projection of the CONCRETE Kähler arena `KSigma N = ℂℙ^{N-1} × T²` as a
#     ProjectiveSector. Real dimension 2(N−1) + 2 — EVEN. The word names the arena the
#     declaration is anchored to (same referent as kMuL/KSigma), not a new Kähler claim.
#   ABSTRACT ARENA — NO parity claim is made or possible here:
#     KahlerOnticSetup        — a structure with `Sigma : Type*` as a FIELD.
#     kahlerConstraintDynamics / kahlerProjectiveSector
#                             — both consume `K : KahlerOnticSetup N` and work on
#                               `K.Sigma`, whatever that is.
#     For these the parity obligation belongs to whoever INSTANTIATES them; the only
#     concrete instantiations in-tree (trivialKahlerOnticSetup, ManyToOnePillars) use
#     CP^{N-1} and are even. A future instantiation on an odd-dimensional Sigma would
#     be a real defect that this check cannot see.
# REJECTED 2026-08-04: `nullSeamLiouville` on S^1 x CP^2 — dim 1 + 4 = 5, ODD. Renamed
# `nullSeamMeasure`; the T^2 x CP^2 lift that would earn the word is a BACKLOG row.

# --------------------------------------- (7d) ABSTRACT-SIGMA INSTANTIATIONS ----
# Closes check (7)'s documented blind spot (BACKLOG D2, closed 2026-08-06): the
# vocabulary checks see NAMES, so an abstract `KahlerOnticSetup` — whose `Sigma` is a
# structure field carrying no parity claim of its own — can be INSTANTIATED at an
# odd-dimensional Sigma without any name anywhere changing. The corpus has hit the
# odd-dimension slip twice (the fibred-Σ mislabel; `nullSeamLiouville` on S¹×ℂℙ²), so
# instantiation sites get the same set-equality treatment as names: every declaration
# whose RESULT type is `KahlerOnticSetup` must appear here, each with its concrete
# `Sigma` and a verified EVEN real dimension.
DECLARED_KAHLER_INSTANTIATIONS="manyToOneRotationSetup
manyToOneSchrodingerSetup
manyToOneSetup
rotationSetup
trivialKahlerOnticSetup
unitaryFlowSetup"
#
# INSTANTIATION PARITY LEDGER (each read from its `Sigma :=` field, 2026-08-06):
#   trivialKahlerOnticSetup   — Sigma := ℙ ℂ (E^N) = ℂℙ^{N-1}, dim 2(N-1).          EVEN.
#   unitaryFlowSetup          — Sigma := ℙ ℂ (E^N) = ℂℙ^{N-1}.                       EVEN.
#   rotationSetup             — = unitaryFlowSetup 2 rotU p₀ (ℂℙ¹, dim 2).           EVEN.
#   manyToOneSetup            — Sigma := KSigma N = ℂℙ^{N-1} × T², dim 2(N-1)+2.     EVEN.
#   manyToOneRotationSetup    — rides manyToOneSetup at N = 2 (dim 4).               EVEN.
#   manyToOneSchrodingerSetup — rides manyToOneSetup (dim 2(N-1)+2).                 EVEN.
# A new instantiation must add its row here WITH the parity computation, or the check
# fails loudly. Consumers (declarations taking a KahlerOnticSetup argument) are exempt:
# they inherit whatever parity their argument has and assert nothing.

# ------------------------------------------------------- OPEN-SCOPE INVENTORY --
# Per-file counts of honest-scope phrases. These are GOOD — they are how a module
# states its boundary — so this is not a budget to drive to zero; it is a diffable
# ledger so that a boundary claim cannot go stale unnoticed when the work lands.
DECLARED_OPEN_SCOPE="CsdLean4/CV/ChannelRG.lean:1
CsdLean4/CV/CompositeArena.lean:1
CsdLean4/CV/DispersionEarned.lean:1
CsdLean4/CV/EntangledWeights.lean:1
CsdLean4/CV/FibredArenaBridge.lean:1
CsdLean4/CV/LocalAlgebraClosed.lean:1
CsdLean4/CV/PriceAttainment.lean:1
CsdLean4/CV/SupportSpreading.lean:1
CsdLean4/Empirical/QM/QEC/ErrorDiscretization.lean:1
CsdLean4/LF4/PhaseLift.lean:1
CsdLean4/LF4/TypicalityForcing.lean:1
CsdLean4/Mathlib/Geometry/Manifold/Instances/ProjectiveSpace.lean:1
CsdLean4/RecordLayer/ApproxProjectability.lean:1
CsdLean4/SigmaLayer/ChartIntegralCurve.lean:1
CsdLean4/SigmaLayer/FrozenBase.lean:1
CsdLean4/SigmaLayer/UntriggeredFlow.lean:1
CsdLean4/SigmaLayer/UntriggeredReadout.lean:1
CsdLean4/SigmaLayer/UntriggeredVolume.lean:1
CsdLean4/SigmaLayer/FiniteQMClosure.lean:1
CsdLean4/RecordLayer/MeasurementCapstone.lean:2
CsdLean4/RecordLayer/MixedLuders.lean:1
CsdLean4/RecordLayer/MixedSwap.lean:1
CsdLean4/RecordLayer/PointerBorn.lean:1
CsdLean4/RecordLayer/PointerGeneration.lean:2
CsdLean4/RecordLayer/HamiltonianShift.lean:1
CsdLean4/RecordLayer/PointerLudersMarginal.lean:1
CsdLean4/RecordLayer/PovmDynamics.lean:2
CsdLean4/RecordLayer/PovmSectorBorn.lean:1
CsdLean4/RecordLayer/RecordLayerClosure.lean:1
CsdLean4/Tests/AxiomAudit/MathlibStaging.lean:4
CsdLean4/Tests/AxiomAudit/SigmaLayer.lean:2
CsdLean4/Thermo/Equilibration.lean:1"

# --------------------------------------------- (8b) SCOPE-EXPIRY LEDGER --------
# Closes check (8)'s documented blind spot (BACKLOG D1, closed 2026-08-06): (8) fires
# when a boundary claim is ADDED or REMOVED, never when the fact beneath a claim that
# stays put changes. This ledger names, for each open-scope FILE above, the BACKLOG row
# its boundary waits on — `none` for permanent physics/architecture boundaries and for
# supersession records (struck notes kept as history). The check fires when a named row
# is struck DONE (`| ~~TAG~~ |`) in BACKLOG.md while the file still carries its boundary:
# the fix is to re-read the site, supersede the stale note at source, and re-tag `none`.
#
# Motivating case, found while building this ledger: PointerGeneration.lean still said
# the Lüders composition "is a recorded extension, not delivered here" a day after B3b
# delivered it — the exact staleness class, silent under (8) because the claim never
# moved. (Fixed at source the same commit.)
#
# KNOWN LIMIT — a `none` tag is an untracked boundary: fine for genuinely permanent
# scope (physics, architecture, supersession records), wrong if the boundary actually
# waits on unlabelled work. §E items now carry stable IDs (E1–E5) so long-horizon waits
# are taggable; foundations-frontier waits (MD-1, §2a) have no BACKLOG row and stay
# `none` with the wait named in the site's own prose.
DECLARED_SCOPE_WAITS="CsdLean4/CV/ChannelRG.lean|none
CsdLean4/CV/CompositeArena.lean|none
CsdLean4/CV/DispersionEarned.lean|none
CsdLean4/CV/EntangledWeights.lean|Q27
CsdLean4/CV/FibredArenaBridge.lean|none
CsdLean4/CV/LocalAlgebraClosed.lean|none
CsdLean4/CV/PriceAttainment.lean|none
CsdLean4/CV/SupportSpreading.lean|none
CsdLean4/Empirical/QM/QEC/ErrorDiscretization.lean|none
CsdLean4/Empirical/QM/QEC/SyndromeCollapse.lean|none
CsdLean4/LF4/PhaseLift.lean|none
CsdLean4/LF4/TypicalityForcing.lean|none
CsdLean4/Mathlib/Geometry/Manifold/Instances/ProjectiveSpace.lean|none
CsdLean4/RecordLayer/ApproxProjectability.lean|none
CsdLean4/RecordLayer/MeasurementCapstone.lean|none
CsdLean4/RecordLayer/MixedLuders.lean|none
CsdLean4/RecordLayer/MixedSwap.lean|none
CsdLean4/RecordLayer/PointerBorn.lean|none
CsdLean4/RecordLayer/PointerGeneration.lean|none
CsdLean4/RecordLayer/HamiltonianShift.lean|none
CsdLean4/RecordLayer/PointerLudersMarginal.lean|none
CsdLean4/RecordLayer/PovmDynamics.lean|none
CsdLean4/RecordLayer/PovmSectorBorn.lean|none
CsdLean4/RecordLayer/RecordLayerClosure.lean|none
CsdLean4/SigmaLayer/ChartIntegralCurve.lean|none
CsdLean4/SigmaLayer/FrozenBase.lean|none
CsdLean4/SigmaLayer/UntriggeredFlow.lean|none
CsdLean4/SigmaLayer/UntriggeredReadout.lean|none
CsdLean4/SigmaLayer/UntriggeredVolume.lean|none
CsdLean4/SigmaLayer/FiniteQMClosure.lean|none
CsdLean4/Tests/AxiomAudit/MathlibStaging.lean|none
CsdLean4/Tests/AxiomAudit/SigmaLayer.lean|none
CsdLean4/Thermo/Equilibration.lean|Q12"
# WAIT LEDGER (why each tag):
#   SyndromeCollapse|none — was tagged E1; ShorNine.lean landed the concatenated code
#     (2026-08-13) and the boundary was superseded at source, so the tag retired exactly
#     as the mechanism intends (supersession record kept in the module docstring).
#   MixedLuders|none — was tagged D3 when the ledger was built; D3a landed the same day
#     (MixedJoinLuders.lean) and the note was superseded at source, so the tag retired
#     exactly as the mechanism intends.
#   ErrorDiscretization / MeasurementCapstone / MixedSwap / PovmDynamics(1 of 2) —
#     supersession records: struck notes kept as history, nothing waited on.
#   ArenaBridge|(retired 2026-08-20) — was tagged none as "the P1 boundary: re-read on
#     any P1 landing". P1 landed in full (FieldStructuredFlow.lean and
#     FibredArenaBridge.lean, both 2026-08-20) and the boundary note was superseded at source,
#     so the entry retired exactly as the mechanism intends.
#   CompositeArena|none — architecture boundary stated at the P2 close (2026-08-20):
#     homogeneous field sectors (same level count N, mode-disjoint composition — the
#     field-native case). Heterogeneous composites need the arena API generalised over
#     its index type: a rule-of-two note on ArenaBridge, not a queued row. Also states
#     that composite mixed-state theory is CV-26 coarse-graining territory by design.
#   EntangledWeights|Q27 — boundary stated at the Q27 first-brick landing (2026-08-20):
#     the Fin-indexed LF2 mixed-tier transport of the delivered re tr(reducedDM·A) form
#     is declared index plumbing and not claimed; sequential/record-conditioned versions
#     are Q25's territory. Tagged Q27 so the note is force-re-read when the row is struck.
#   LindbladPositivity|(retired 2026-08-21) — was tagged none at the Q16 CP-brick landing
#     as "the id-tensor-Phi identification is the named remainder". The remainder was
#     queued as Q23 the same day and Q23 delivered it (idTensor_lindbladSemigroup +
#     lindbladSemigroup_completelyPositive); the boundary note was superseded at source
#     (supersession record kept in the module docstring), so the entry retired exactly
#     as the mechanism intends.
#   DispersionEarned|none — permanent physics boundary stated at the P4 close (2026-08-20):
#     the identification of the (E,p) light rays with the dynamical Lieb-Robinson cone is
#     not made — the LR cone is an upper bound with a model-dependent velocity, not an
#     exact invariant set. Kinematic scope inherited from Boost.lean (no lattice boost
#     action). No queued row; making the identification would be a new scoping decision.
#   FibredArenaBridge|none — permanent scope boundary stated at the P1 close (2026-08-20):
#     fibre activity is the STROKE shape (base-dependent fibre shifts, the corpus's own
#     ShearWitness record mechanism); continuous-time skew flows with base-coupled fibre
#     VELOCITY are a stronger class nothing in the record layer needs. Covering them
#     would be a new scoping decision, not the discharge of this boundary — no row.
#   ChannelRG|none — permanent physics boundaries stated at CV-26 (2026-08-18): one
#     coarse-graining step and not an RG flow (no iteration, no fixed point, no beta
#     function); mode tracing only, level decimation unselected pending a leakage
#     estimate; the budget uniform in distance. None of these waits on a queued row —
#     an RG flow would be a new scoping decision, not the discharge of this boundary.
#   PhaseLift / TypicalityForcing / ApproxProjectability / FiniteQMClosure /
#   RecordLayerClosure — architecture/foundations boundaries (§2a wall, ergodicity
#     substrate, MD-1 frontier): no BACKLOG row; the wait is named in the site's prose.
#   PointerBorn / PointerGeneration / PointerLudersMarginal / PovmSectorBorn /
#   PovmDynamics(2 of 2) — recorded extensions without a BACKLOG row (mixed-ε weights,
#     Hamiltonian relocation stroke, V-as-unitary-stroke): boundaries by design, not
#     queued work; if one becomes a row, re-tag it here.
#   SupportSpreading / LocalAlgebraClosed — the CV-6 boundary, narrowed three times
#     exactly as the ledger intended (CV-8 spreading bound; CV-9 pricing; CV-11 the
#     non-diagonal KICKED cone 2026-08-09, SupportSpreading re-read and re-worded at
#     source). What stands now: both wait on the full-exponential cone = Lieb-Robinson,
#     the promoted Stage-5 headline (eft-stage4-plan horizon note; gated on CV-12, no
#     Ref yet). Re-read both when Stage 5 opens.
#   InteractionPrice|(retired 2026-08-20) — waited on attainment; P5-attainment landed
#     (CV/PriceAttainment.lean) and the boundary was superseded at source (both halves:
#     attainment closed, and the non-diagonal-cone half had been stale since CV-11),
#     so the entry retired exactly as the mechanism intends.
#   PriceAttainment|none — scope boundary stated at the P5-attainment close (2026-08-20):
#     attainment is an existence claim discharged by one witness (K = N = 2, one coupling
#     shape); the exact-distance identification on the witness and constant-matching
#     (1/π vs 2) are not claimed. No queued row; sharpening constants would be a new
#     scoping decision."

# (7b) STRUCTURE FIELDS carrying the same vocabulary. Found 2026-08-04 immediately
# after (7a) shipped: `liouvilleMeasure`, `IsKahlerSector` and friends are structure
# FIELDS, and (7a)'s regex is anchored to `def|abbrev|structure`, so it never saw
# them. A name is a claim wherever it appears, not only at top level.
# Matches declarations (`name : Type`) and deliberately not instantiations
# (`name := value`), which are uses of an already-declared field.
# Inventory updated 2026-08-06 (G3 / F-04 tightening): the abstract pairs
# IsKahlerSector/kahler_condition and IsLiouvilleKahlerVolume/liouville_eq_kahler_volume
# were replaced by CONCRETE fields, each carrying its justification in the field type:
#   kahler_pointwise : IsFubiniStudyKahler N  (the proved pointwise FS Kahler triple;
#     flat d-omega = 0 also proved, KahlerClosed.lean 2026-08-06)
#   liouville_isProbability : IsProbabilityMeasure liouvilleMeasure  (normalized volume,
#     an instance)
DECLARED_VOCAB_FIELDS="kahler_pointwise
liouville
liouvilleMeasure
liouville_isProbability
isSymplectic"
#
# FIELD LEDGER: the first four are fields of `KahlerOnticSetup` (LF4/KahlerOnticSetup.lean),
# whose `Sigma` is abstract — so, as above, they carry no parity claim in themselves.
# Note `IsKahlerSector : Prop` and `IsLiouvilleKahlerVolume : Prop` are the honest
# shape: the Kähler and Liouville conditions are *obligations the instantiator must
# discharge*, not adjectives asserted by fiat. That is CONVENTIONS 8.3a option (1),
# and it is why these names are earned where a bare `…Liouville` would not be.
#   isSymplectic : β.IsSymplectic — (2026-09-09, Geometry/Manifold/HamiltonianVectorField.lean,
#     brick G7) the first field of the Prop-structure `IsAlmostKahler β J`: the same honest
#     shape, an OBLIGATION the instantiator discharges (fsForm_isAlmostKahler discharges it
#     with fsForm_isSymplectic). Its type is the declared predicate `IsSymplectic` (closed +
#     non-degenerate), so the word is carried by a proved predicate, not asserted. EVEN.

# (7c) THEOREM/LEMMA names carrying the vocabulary. Most inherit their object's word
# (`trivialKahlerOnticSetup_*`, `hamiltonian_*`) and assert nothing new; the ones that
# matter are those whose name states a CLASSIFICATION, and this inventory exists to keep
# exactly those visible. Two are worth naming:
#   shear_piecewise_hamiltonian — KNOWN MISNOMER, retained for pin stability. Its own
#     module header withdrew the Hamiltonian reading (torus flux: `ι_Xω = a·dp` is closed
#     but NOT exact on T^2, so no global generator exists) and gives the correct name,
#     "piecewise rigid symplectic translation". Its statement proves ContinuousOn per basin
#     cylinder plus a null seam set — no generator, no symplectic form, no flow appears in
#     it. Declared here so the exception is VISIBLE rather than silent.
#   schrodinger_flow_kahler_symplectomorphism — read 2026-08-04: an FS-isometry statement;
#     "symplectomorphism" is carried by the pointwise Kähler triple (KahlerForm.lean),
#     which is proved. No manifold-level symplectic claim is made.
#   fundamentalForm_hamiltonianVectorFieldOf / hamiltonian_duality /
#   quadraticEnergy_hamiltonian_duality / coupling_hamiltonian_duality — (2026-08-06,
#     HamiltonianVectorField.lean + PointerHamiltonianField.lean, A4's linear fragment)
#     each PROVES an ι_Xω = dH statement — the word names the established duality, with
#     the Schrödinger field -(i•Ax) exhibited explicitly in the quadratic/coupling cases.
#     Flat model, fixed weights; the joint-arena manifold form stays §2a.
#   contDiffAt_localHamiltonianVector_of_contMDiff / contMDiff_hamiltonianVectorField_of_contMDiff —
#     (2026-09-17, B11′) the ONE order-generic proof (n + 1 ≤ n, i.e. ∞ and ω) that the local
#     Hamiltonian vector and the Hamiltonian vector field are C^n; the ∞ theorems above are its
#     corollaries and contDiffAt_omega_localHamiltonianVector (deleted) was its ω twin. Same
#     established ι_Xω = dH content, stated once.
#   eq_hamiltonianVectorFieldOf_of_forall — (2026-09-16, HamiltonianVectorField.lean, Brief B)
#     PROVES that the vector hamiltonian_duality exhibits is the ONLY one with ι_Xω = g w ·, from
#     non-degeneracy ω u (J u) = ‖u‖²; the word names the same established duality, now as an
#     identification. Flat model, same §2a boundary.
#   IsPhaseHamiltonian / isPhaseHamiltonian_coordEnergy — (2026-09-04, CellLawForced.lean,
#     CR-15) the predicate IS the ι_Xω = dF equation for the explicit phase generator, and
#     the theorem PROVES an inhabitant: the coordinate energy ‖xᵢ‖²/2 generates the i-th
#     phase rotation, by instantiating quadraticEnergy_hamiltonian_duality at the coordinate
#     projection. The word names an established duality, not an aspiration. Same flat model
#     and same §2a boundary as the four entries above; the manifold moment-map statement is
#     POSITED (author decision 2026-09-04), and the module's header says so. ⚠️ The manifold
#     statement for the TORUS action was proved 2026-09-08 (G6, torusField_isHamiltonianVectorField
#     below); CellLawForced.lean's own posit is unchanged, its proof still rests on the linear level.
#   continuous_torusHamiltonian / torusHamiltonian_chartInv / hasMFDerivAt_torusHamiltonian —
#     (2026-09-08, Instances/ProjectiveSpaceMomentMap.lean, G6) inherit the word from the object
#     torusHamiltonian (declared above); continuity, the chart expression 2N/D, and the manifold
#     derivative of that function. No new classification.
#   torusField_isHamiltonianVectorField — (2026-09-08, same module, G6) PROVES the manifold-level
#     equation ι_X ω_FS = dH for the velocity field of the torus action on CP^n and
#     H = 2 ∑ θ_k momentMap — the moment-map equation of the cell law on the symplectic MANIFOLD
#     (fsForm_isSymplectic). The word names the established equation. CP^n, real dim 2n, EVEN.
#   torusHamiltonian_single / mdifferentiable_torusHamiltonian — (2026-09-08, G8) inherit the
#     word from torusHamiltonian: its value at a coordinate vector, and its differentiability.
#   eq_add_const_of_isHamiltonianVectorField — (2026-09-08, ProjectiveSpaceMomentMap.lean, G8)
#     PROVES that two Hamiltonians of one field for one 2-form family on CP^n differ by a
#     constant. The word is a hypothesis of the statement (the predicate of G1); the
#     conclusion is uniqueness up to a constant. CP^n, EVEN.
#   eq_torusHamiltonian_of_nonneg_of_sum — (2026-09-08, same module, G8) PROVES that a
#     non-negative family of Hamiltonians for the phase fields summing to 2 IS
#     torusHamiltonian = 2 · momentMap. The word names the established object; the standard
#     symplectic argument of POSITS.md bullet 1 as a theorem. Posit 1 unchanged. CP^n, EVEN.
#   isLocallyHamiltonian — (2026-09-09, HamiltonianVectorField.lean, G11) the theorem
#     IsHamiltonianVectorField.isLocallyHamiltonian PROVES that a Hamiltonian vector field
#     (G1's predicate, a hypothesis) is locally Hamiltonian: d(ι_X ω) = d(dH) = 0 by d ∘ d = 0
#     on the exterior derivative of the 0-form H (ExteriorDerivative.lean's 0-form API). Both
#     words name established predicates; the conclusion is closedness. The converse is not
#     stated (the flux obstruction). Generic 2n-manifold over a real model, parity as G1's.
#   continuous_schrodingerHamiltonian / schrodingerHamiltonian_chartInv /
#   hasMFDerivAt_schrodingerHamiltonian / schrodingerHamiltonian_neg_diagonal — (2026-09-09,
#     Instances/ProjectiveSpaceSchrodingerFlow.lean, G13) inherit the word from
#     schrodingerHamiltonian (declared above): continuity, the chart expression, the manifold
#     derivative, and the diagonal case being torusHamiltonian. CP^n, EVEN.
#   schrodingerField_isHamiltonianVectorField — (2026-09-09, same module, G13) PROVES the
#     equation ι_X ω_FS = dH for the velocity field of exp(-itH) • p on CP^n and
#     H = -2 ⟨H⟩: the Schrödinger flow on the symplectic MANIFOLD is Hamiltonian, for every
#     Hermitian generator. The word names the established equation. CP^n, EVEN.
#   apply_hamiltonianVectorAt / eq_hamiltonianVectorAt /
#   hamiltonianVectorField_isHamiltonianVectorField — (2026-09-09, HamiltonianVectorField.lean, G2)
#     the defining property, uniqueness, and EXISTENCE of the Hamiltonian vector field from
#     non-degeneracy (declared objects above); the last one PROVES G1's predicate for the
#     constructed family. Generic 2n-manifold over a finite-dimensional real model, parity as G1's.
#   IsSymplectic — the guard reads dotted names up to the dot; the theorem is
#     IsSymplectic.hamiltonianVectorField_isHamiltonianVectorField (2026-09-09, G2): for a
#     symplectic form every H has a Hamiltonian vector field. The structure IsSymplectic is
#     declared in the def inventory; this line is its theorem-namespace twin. EVEN.
#   torusField_eq_hamiltonianVectorField / schrodingerField_eq_hamiltonianVectorField —
#     (2026-09-09, ProjectiveSpaceSchrodingerFlow.lean, G2 corollaries) the torus field (G6) and the
#     Schrödinger field (G13) ARE the constructed Hamiltonian vector fields of their Hamiltonians
#     for fsForm, by uniqueness. CP^n, EVEN.
#   trivializationAt_hamiltonianVectorField_snd / contDiffAt_localHamiltonianVector /
#   contMDiff_hamiltonianVectorField — (2026-09-09, HamiltonianVectorField.lean, G3) the chart
#     reading of G2's field, its smoothness, and the SECTION theorem: the Hamiltonian vector field
#     of a C^∞ energy for a C^∞ non-degenerate 2-form is a C^∞ section of the tangent bundle.
#     Words inherited from the declared objects. Generic 2n-manifold, parity as G1's.
#   contMDiff_schrodingerHamiltonian / contMDiff_torusHamiltonian — (2026-09-09,
#     ProjectiveSpaceSchrodingerFlow.lean, G3 corollaries) the two Hamiltonians are C^∞ on CP^n;
#     words inherited from schrodingerHamiltonian / torusHamiltonian. CP^n, EVEN.
#   localRep_apply_localHamiltonianVector / flatInteriorProduct_localHamiltonianVector /
#   extDeriv_flatInteriorProduct_localHamiltonianVector /
#   flatLieDeriv_localHamiltonianVector_localRep_eq_zero — (2026-09-12,
#     HamiltonianLieDerivative.lean, Q29(c')) the chart identities of the declared local Hamiltonian
#     vector: omega_loc(X_loc, u) = d(H o chart^-1) u, iota_X omega_loc is that differential, its
#     exterior derivative is zero (d d = 0), and the flat Lie derivative of the local representative
#     of a SYMPLECTIC form along it vanishes on the chart's target (Cartan). Words inherited from
#     localHamiltonianVector. Generic 2n-manifold over a real model, parity as G1's.
#   exists_isMIntegralCurveAt_hamiltonianVectorField / isMIntegralCurve_hamiltonianVectorField_eq —
#     (2026-09-09, HamiltonianVectorField.lean, G4) local existence and global uniqueness of
#     integral curves of the declared field (Picard–Lindelöf in the chart on G3's C^1 section;
#     isMIntegralCurve_eq_of_contMDiff on a Hausdorff manifold). Words inherited from
#     hamiltonianVectorField. Generic 2n-manifold over a real model, parity as G1's.
#   (IsAlmostKahler itself is a structure, inventoried in (7a) above; its theorems
#     metric_comm / metric_self_pos / apply_eq_metric sit in `namespace IsAlmostKahler`, so
#     no `theorem IsAlmostKahler.…` line exists and the dotted-name read has nothing to see.)
#   fsForm_isAlmostKahler — (2026-09-09, Instances/ProjectiveSpaceFubiniStudySymplectic.lean,
#     G7) PROVES that CP^n with the Fubini–Study form and J = i· is almost Kähler: symplectic
#     (fsForm_isSymplectic), J² = -1, (1,1)-form (fsForm_smul_I_smul_I), tamed
#     (fsSection_smul_I_neg with g = ω (J ·, ·)). The word names the established predicate,
#     and the "almost" is kept: the Nijenhuis integrability is not stated. CP^n, EVEN.
#   fsForm_isKahler — (2026-09-10, Instances/ProjectiveSpaceFubiniStudySymplectic.lean, G14a)
#     PROVES that CP^n with the Fubini–Study form and J = i· is Kähler in the atlas sense of the
#     declared predicate IsKahler: almost Kähler (fsForm_isAlmostKahler) and J is the complex
#     structure of the holomorphic atlas (fsJ_symmL). The word names the established predicate;
#     the tensor form of integrability is G14b, queued. CP^n, EVEN.
#   unitaryFlowSetup_liouvilleMeasure_eq_fsVolumeNormalized /
#   trivialKahlerOnticSetup_liouvilleMeasure_eq_fsVolumeNormalized /
#   fsVolume_eq_smul_unitaryFlowSetup_liouvilleMeasure /
#   manyToOneSetup_liouvilleMeasure_eq_fsVolumeNormalized_prod /
#   manyToOneSetup_map_pi_liouvilleMeasure_eq_fsVolumeNormalized — (2026-09-10, LF4/SectorManifold.lean,
#     W1) PROVE that the posited field liouvilleMeasure of the CP^n instances of KahlerOnticSetup IS
#     fsVolumeNormalized n, the normalised measure of the top power of the Fubini–Study form (with the
#     constant (4π)ⁿ in the smul form; ⊗ Haar and its base marginal on the many-to-one sector). The
#     words are the field's and the object's; the conclusion identifies the posited measure with the
#     symplectic volume. CP^n (× T²), real dimension 2n (+ 2), EVEN.
#   fsVolumeNormalized_isForcedKahlerVolume — (2026-09-10, same module, W1) PROVES that the normalised
#     top power of the Fubini–Study form satisfies the declared predicate IsForcedKahlerVolume (the
#     unique U(n+1)-invariant probability measure): the symmetry and Kähler-form characterisations of
#     the sector's volume coincide. CP^n, EVEN.
#   unitaryFlowSetup_isKahler_liouville / manyToOneSetup_isKahler_liouville — (2026-09-10, same module,
#     W1) the sector as the standard object, one conjunction each: the target is Kähler
#     (fsForm_isKahler, atlas sense), the Liouville measure is the normalised top power of that form
#     (⊗ Haar on the many-to-one sector), and the flow preserves that volume (fsVolume_map_smul, the
#     unitary invariance). Both words name established predicates/identities. Nothing about the
#     constraint dynamics' measurement pieces (Posit 3 untouched). CP^n (× T²), EVEN.
#   torusHamiltonian_eq_of_isMIntegralCurve_torusField / torusHamiltonian_torusUnitary_smul —
#     (2026-09-10, Instances/ProjectiveSpaceSchrodingerFlow.lean, G16) inherit the word from
#     torusHamiltonian (declared above): it is conserved along every integral curve of torusField
#     (G4's energy conservation on G6's field) and hence by the torus flow, which
#     isMIntegralCurve_torusUnitary_smul shows IS that integral curve. CP^n, EVEN.
#   contDiffAt_omega_localHamiltonianVector / contMDiff_omega_hamiltonianVectorField — (2026-09-10,
#     HamiltonianVectorField.lean, G19) the G3 pair at ω: the local Hamiltonian vector of a C^ω
#     form and energy is C^ω, and the Hamiltonian vector field is a C^ω section of the tangent
#     bundle on an analytic manifold. Words inherited from hamiltonianVectorField; the conclusion
#     is a smoothness order. Generic 2n-manifold over a real model, parity as G1's.
#   contMDiff_omega_schrodingerHamiltonian / contMDiff_omega_torusHamiltonian — (2026-09-10,
#     Instances/ProjectiveSpaceSchrodingerFlow.lean, G19) inherit the word from
#     schrodingerHamiltonian / torusHamiltonian: both are real-analytic on CP^n (the G3 proofs at
#     ω). CP^n, EVEN.
#   IsHamiltonianVectorField — the guard reads dotted names up to the dot; the theorem is
#     IsHamiltonianVectorField.unique_of_isSymplectic (2026-09-08, Mathlib/Geometry/Manifold/
#     HamiltonianVectorField.lean, brick G1). It PROVES that two vector fields satisfying the
#     manifold-level equation `α x (X x, v) = mfderiv H x v` for the same H agree when α is
#     symplectic (`IsSymplectic.nondegenerate`, pointwise). Both words name predicates that
#     are hypotheses of the statement, and the conclusion is uniqueness — no existence, no
#     inhabitant, no flow. Manifold level, real boundaryless model, EVEN where inhabited.
#   kSectorData_fromPreparation_liouville_apply — (2026-08-12, witness suite WS-D)
#     inherits the word from the production OperationalPackage.fromPreparation_
#     liouville_apply it instantiates; the statement genuinely concerns the Liouville
#     preparation (the package built from kMuL). No new Liouville claim.
#   kahlerFstSector_projectiveLaw / kahler_preparation_density /
#   kahler_preparationDensity_apply / kahler_preparationDensity_apply_unitSection —
#     (2026-09-11, SigmaLayer/PreparationDensityBridge.lean) statements ABOUT the same concrete
#     Kähler arena: the LF2 density operator of a region preparation, for kSectorData /
#     kBridgeData, is the rho_ep integral against the Fubini-Study measure; no Kähler property
#     is asserted of anything else. Same justification as the Q28 trio above.
#   kahler_preparations_overlap — (2026-08-21, Q28 items 3-4,
#     SigmaLayer/PreparationDensity.lean) all three are statements ABOUT the concrete
#     Kähler arena KSigma N (the c = 1 base pushforward of kMuL; ρ_ep against μFS; the
#     finite-resolution preparation-overlap witness — relabelled 2026-08-25, it is NOT the
#     Harrigan-Spekkens ψ-epistemic classification). The word names the arena — the same
#     earned referent as kMuL/kahlerFstSector — and no new Kähler-structure claim is made.
#   kahlerFstSector_epistemicMeasure_projectiveLaw — (2026-08-25, C2 PBR capstone,
#     RecordLayer/PBRPreparation.lean) the Dirac projective law of the exact sharp
#     preparation, restated through the concrete kahlerFstSector. Same earned referent as
#     kahlerFstSector_projectiveLaw above: the word names the arena's base projection, and
#     the statement is a pushforward identity with no Kähler-structure content.
#   chartField_hamiltonianVectorField — (2026-09-12, Q29(d'), Mathlib/Geometry/Manifold/
#     HamiltonianFlowVolume.lean) inherits the word from hamiltonianVectorField: the chart field of
#     FlowContinuity.lean (the trivialised section) IS localHamiltonianVector on the chart's target.
#     Same arena and parity as the object.
#   IsSymplectic (theorem-namespace twin, cont.) — the guard reads dotted names up to the dot; the
#     Q29(d') theorems IsSymplectic.contMDiff_hamiltonianVectorField_tangent (the C^1 section shape
#     integralFlow takes) and IsSymplectic.map_hamiltonianFlow_topFormMeasure_wedgePow (★★★
#     LIOUVILLE: on a compact symplectic manifold the Hamiltonian flow of every C^infinity energy
#     preserves the topFormMeasure of every wedge power of the form, at every time; proved from
#     (a)-(c') by uniqueness of integral curves in charts, the flat Liouville theorem, naturality of
#     the wedge power, a finite subcover and topFormMeasure_map_eq, then the group law) live under
#     it, as does the def IsSymplectic.hamiltonianFlow (the flow of the Hamiltonian vector field,
#     declared in the def inventory under IsSymplectic). Generic compact 2n-manifold, EVEN.
#   fsVolume_map_hamiltonianFlow / fsVolumeNormalized_map_hamiltonianFlow — (2026-09-12, Q29(d'),
#     Instances/ProjectiveSpaceHamiltonianFlow.lean) the CP^n instance: the Hamiltonian flow of
#     EVERY smooth H : CP^n -> R preserves fsVolume n and fsVolumeNormalized n (= fsMeasure).
#     Before this only the unitary flows were known to (fsVolume_map_smul, torus G10). CP^n, EVEN.
#   hamiltonianFlow_schrodingerHamiltonian / hamiltonianFlow_torusHamiltonian — (2026-09-12,
#     Q29(e), Instances/ProjectiveSpaceSchrodingerFlow.lean) the IDENTIFICATIONS: the Hamiltonian
#     flow (IsSymplectic.hamiltonianFlow, the integralFlow of the Hamiltonian vector field) of
#     -2<H> IS p |-> exp(-itH) . p, and of 2 sum theta_k mu_k IS the torus orbit, by uniqueness of
#     integral curves. Words inherited from the declared objects; the content is an equation of
#     flows. CP^n, EVEN.
#   manyToOneSchrodingerSetup_projectedFlow_eq_hamiltonianFlow /
#   manyToOneSchrodingerSetup_flow_eq_hamiltonianFlow — (2026-09-12, Q29(e), LF4/SectorManifold.lean)
#     the sector-side restatements: the general-N Schrodinger sector's projected flow / flow is the
#     Hamiltonian flow of -2<H> (on the base; identity on the fibre). CP^n x T^2, EVEN.
#   hamiltonianFlow_schrodinger_eq / sigma_tpm_law_hamiltonianFlow / sigma_jarzynski_hamiltonianFlow
#     — (2026-09-14, TH5d, RecordLayer/JarzynskiRecord.lean) CONSUMERS of Q29(e), no new
#     Hamiltonian claim: the first is hamiltonianFlow_schrodingerHamiltonian as a function equality
#     (funext); the other two are the Sigma-level two-point-measurement law and the Jarzynski
#     equality with the drive WRITTEN AS IsSymplectic.hamiltonianFlow of the (declared)
#     schrodingerHamiltonian, proved by rewriting with that identification. The word names the
#     declared object the drive is; the content is thermodynamics on the record layer. CP^n, EVEN.
#   isHolomorphicMap_hamiltonianFlow_schrodinger / fsMetric_hamiltonianFlow_schrodinger /
#   hamiltonianFlow_schrodingerHamiltonian_eq — (2026-09-15, #30 KG-3',
#     Instances/ProjectiveSpaceSchrodingerHolomorphic.lean) CONSUMERS of Q29(e): the Hamiltonian
#     flow of -2<H> on CP^n, WRITTEN AS IsSymplectic.hamiltonianFlow of the declared
#     schrodingerHamiltonian, is at every time a holomorphic map (its mfderiv commutes with J = i.)
#     and an isometry of the Fubini-Study metric omega(J., .) (Killing), proved by rewriting the
#     flow as p |-> exp(-itH) . p (the third name is that funext) and reading the unitary action
#     in charts as uTrans U (C-differentiable) with fsModelForm_uTrans. The Schrodinger FIELD is
#     a holomorphic vector field in the atlas sense (isHolomorphicVectorField_schrodingerField, no
#     vocabulary word). The word names the declared flow; the content is holomorphy. CP^n, EVEN.
#   measurable_hamiltonianShift / hamiltonianShift_eq_zero_of_offCorridor /
#   hamiltonianShift_eq_strokeCurve_one / isJointLift_hamiltonianShift /
#   jointLift_hamiltonianShift_measurePreserving — (2026-09-02, RecordLayer/
#     HamiltonianShift.lean) inherit the word from the object `hamiltonianShift` (declared
#     above); each is a statement ABOUT that shift (measurable; zero off the corridor; equal
#     to the generated curve's endpoint; the joint lift it feeds is a joint lift and
#     preserves pointerLiouville). No new Hamiltonian claim beyond the object's.
#   hamiltonianField_strokeH / strokeCurve_hasDerivAt_hamiltonianField — (same landing) the
#     CLASSIFICATION statements: the chart Hamiltonian field of `strokeH` written out
#     (`(0, −∂ₓ𝓗)`, momentum-independent), and the curve `strokeCurve` PROVED an integral
#     curve of it for every `t` on regular data (`RegularPos`). Chart-level and
#     time-dependent (stated directly as HasDerivAt against hamiltonianField, since
#     IsHamiltonianCurve is autonomous); the arena-manifold form stays R-016.
#   fsForm_isSymplectic — (Instances/ProjectiveSpaceFubiniStudySymplectic.lean, 2026-09-07): CP^n
#     with the Fubini-Study form `fsForm` is symplectic in the sense of `IsSymplectic` above --
#     closed (fsForm_mextDeriv, the staged manifold `d`) and non-degenerate at every point
#     (fsForm_nondegenerate, taming `fsForm x (v, i v) < 0` via Cauchy-Schwarz in the chart).
#     Real dimension 2n.                                          EVEN, manifold-level.
#   torusAreaForm_isSymplectic — (2026-09-14, R-016', Geometry/Manifold/TranslationAtlasForm.lean)
#     the torus AddCircle T x AddCircle T', charted by TRANSLATION over R x R, with the constant
#     area form dθ₁ ∧ dθ₂ (constForm areaForm): closed (constForm_mextDeriv, the local
#     representative is the constant in every chart because every transition is a translation)
#     and non-degenerate (areaForm_nondegenerate). Real dimension 2.      EVEN, manifold-level.
#   arenaForm_isSymplectic — (2026-09-14, R-016', LF4/ArenaSymplectic.lean) THE ARENA
#     KSigma (N+1) = CP^N x T^2, charted on the product normed space (Fin N -> C) x (R x R), with
#     arenaForm = π₁^* ω_FS + π₂^* (dθ₁ ∧ dθ₂) (DifferentialForm.prodForm): symplectic by
#     IsSymplectic.prodForm (closed by prodForm_mextDeriv from the factors; non-degenerate because
#     a nonzero pair has a nonzero component, paired within its factor). Real dimension 2N + 2.
#                                                                        EVEN, manifold-level.
#   arenaVolume_map_hamiltonianFlow — (same landing) LIOUVILLE ON THE ARENA: the Hamiltonian flow
#     of every C^infinity H : KSigma -> R preserves arenaVolume, the top-form measure of
#     arenaForm^(N+1); an INSTANCE of IsSymplectic.map_hamiltonianFlow_topFormMeasure_wedgePow.
#     arenaVolume IS identified with μ_FS ⊗ vol up to its total mass since #29 (2026-09-14,
#     LF4/ArenaVolume.lean, arenaVolume_eq_smul_kMuL, by uniqueness of the invariant measures, not
#     by the binomial identity); the mass is (N+1)·(4π)^N and arenaVolume ≠ 0 since #32
#     (2026-09-17, arenaVolume_univ, arenaVolume_ne_zero). CP^N x T^2, EVEN.
#   kMuL_smul_map_hamiltonianFlow — (2026-09-14, #29, LF4/ArenaVolume.lean) LIOUVILLE FOR THE
#     CORPUS'S kMuL AT MANIFOLD LEVEL: arenaVolume_map_hamiltonianFlow read through
#     arenaVolume_eq_smul_kMuL; the flow of every C^infinity H on the arena preserves
#     arenaVolume univ • kMuL p₀. The scalar is the arena volume's mass. CP^N x T^2, EVEN.
#   kMuL_map_hamiltonianFlow — (2026-09-17, #32, LF4/ArenaVolume.lean) LIOUVILLE FOR kMuL ITSELF,
#     UNCONDITIONALLY: the mass (N+1)·(4π)^N is nonzero and finite (arenaVolume_univ), so it cancels
#     in kMuL_smul_map_hamiltonianFlow; the flow of every C^infinity H on the arena preserves
#     μ_FS ⊗ vol_{T²}. CP^N x T^2, EVEN.
#   isHamiltonianVectorField_sectorEnergy / hamiltonianVectorField_sectorEnergy — (same landing)
#     ι_X ω = dH ON THE ARENA for a sector energy H ∘ π₁: (X_H, 0) satisfies the equation
#     (mfderiv of H ∘ π₁ is mfderiv H ∘ fst, the torus block of the form kills the zero component),
#     and by uniqueness for the symplectic arenaForm it IS the arena's Hamiltonian vector field.
#     The words name the established equation. CP^N x T^2, EVEN.
#   hamiltonianFlow_sectorEnergy / hamiltonianFlow_sectorEnergy_schrodinger — (same landing) the
#     IDENTIFICATIONS of flows: the arena's Hamiltonian flow of H ∘ π₁ is (φ^H_t x, θ) (the curve
#     t ↦ (φ^H_t x, θ) is an integral curve of (X_H, 0), and integral curves are unique on the
#     compact Hausdorff arena), and for H = −2<H_mat> it is (exp(−itH) . x, θ) by Q29(e). This is
#     A2's vector-field equation at the ARENA level for the isolated dynamics: the Schrödinger
#     unitary with the torus fixed is a Hamiltonian flow of the symplectic arena. CP^N x T^2, EVEN.
#   isLocallyHamiltonian_torusStrokeField — (same landing) the rigid torus stroke (0, a) is
#     LOCALLY Hamiltonian on the arena: ι_{(0,a)} arenaForm is the constant form areaForm(a, ·)
#     on the torus factor (interiorProduct_arenaForm_torusStrokeField), and d of a constant form
#     on a translation atlas vanishes (mextDeriv_constFamily, through mextDeriv_prodFamily). The
#     flux obstruction -- no GLOBAL H, the withdrawn reading of shear_piecewise_hamiltonian above --
#     is the next entry; this theorem claims exactly the closedness. CP^N x T^2, EVEN.
#   not_isHamiltonianVectorField_torusStrokeField /
#   mdifferentiableAt_of_isHamiltonianVectorField_torusStrokeField /
#   mfderiv_apply_torus_of_isHamiltonianVectorField — (2026-09-14, R-016'', LF4/ArenaStrokeFlux.lean)
#     the NEGATIVE classification at manifold level: for a ≠ 0 NO function H has the torus stroke
#     (0, a) as its Hamiltonian vector field for arenaForm (the flux: along the closed curves in
#     the directions (1,0), (0,1) such an H would change by -a₂, a₁ and return to its value). The
#     two helpers are steps of that proof (the derivative of H in a torus direction is area(a, b);
#     hence H is differentiable everywhere). The words name the predicate the theorems refute /
#     hypothesise; together with isLocallyHamiltonian_torusStrokeField they are the manifold form
#     of shear_piecewise_hamiltonian's withdrawn reading. CP^N x T^2, EVEN.
#   neg_I_smul_fieldHamiltonian / interactionPicture_neg_I_smul_fieldHamiltonian /
#   hasSum_dysonTerm_fieldHamiltonian --
#     (2026-09-20, #36(b)(iii), CV/FeynmanVertex.lean, CV-27) inherit the word from
#     fieldHamiltonian (the CV energy matrix, EARNED above): -i H_field is the diagonal of
#     its eigenvalues -i E_c, the interaction-picture vertex
#     exp(-s(-iH)) V exp(s(-iH)) IS the free Heisenberg vertex U(s)^dagger V U(s), and the
#     Dyson series in the coupling sums to exp(-i t (H_field + lam V)) for Hermitian V (the
#     Category-1 hasSum_dysonTerm_of_isHermitian instantiated). The word names the OPERATOR
#     the theorems are about; no flow, form or generator claim beyond the object's.
#   IsSymplecticBasis — (2026-09-23, BACKLOG #50, Mathlib/LinearAlgebra/BilinearForm/
#     SymplecticBasis.lean, Category 1) a PREDICATE on a basis indexed by iota + iota of an
#     abstract finite-dimensional space over any field: B p_i p_j = 0, B q_i q_j = 0,
#     B p_i q_j = delta_ij. It fixes no arena; a space carrying such a basis has dimension
#     2 * |iota|, EVEN by the index type, and IsAlt.exists_isSymplecticBasis proves every
#     non-degenerate alternating form has one (hence IsAlt.even_finrank). EARNED.
#   standardSymplecticBilin / standardSymplecticMulti / standardSymplecticForm — (same landing,
#     Mathlib/Geometry/Manifold/DarbouxStandardForm.lean) the standard form sum dp_i wedge dq_i on
#     iota + iota -> R as a bilinear, a multilinear and a continuous alternating map: alternating
#     by standardSymplecticBilin_self, and the coordinate vectors are a symplectic basis for it.
#     Arena iota + iota -> R, real dimension 2 * |iota|, EVEN by construction. EARNED.
#   standardSymplecticBilin_apply / standardSymplecticBilin_self /
#   exists_continuousLinearEquiv_eq_standardSymplecticForm_comp — (2026-09-23, BACKLOG #50,
#     DarbouxStandardForm.lean) inherit the word from standardSymplecticForm (EVEN by
#     construction, above): the evaluation formula, the alternating property, and linear Darboux:
#     a non-degenerate 2-form on E is the pullback of the standard form by a linear isomorphism
#     E ~ R^{2n} with finrank E = 2n (the symplectic basis of IsAlt.exists_isSymplecticBasis).
#     The words name the OBJECT the theorems evaluate or reach; the parity is the object's.
#   wigner_liouville / wigner_liouville_add_eq_zero -- (2026-10-01, BACKLOG #64 time-dependent
#     half, Mathlib/Analysis/Fourier/WignerEvolution.lean, Category 1) the word names the
#     EQUATION the theorems prove, not an object: d/dt W_t(x, xi) = -2 pi xi d/dx W_t(x, xi)
#     for W_t the Wigner function of the freely evolved Schwartz state, i.e. d/dt W + p d/dx W = 0
#     in the momentum p = 2 pi xi -- the classical Liouville transport equation, with BOTH
#     derivatives proved (hasDerivAt_wigner_left for the position, the transport identity
#     differentiated for the time) and no flow, measure or symplectic claim anywhere in it. The
#     free Hamiltonian only; the interacting equation is open (the row). EARNED.
#   (2026-09-17, Brief B S-rows: fubiniStudy_pointwise_kahler_compatibility and
#   kahler_structure_isometry_invariant were deleted — conjunction capstones, the conjuncts stay
#   declared; contMDiff_omega_schrodingerHamiltonian / contMDiff_omega_torusHamiltonian merged into
#   the order-generic contMDiff_schrodingerHamiltonian / contMDiff_torusHamiltonian, declared below.)
#   (2026-12-13, #445: LF4/ArenaPointerCoupledFlow mirrors #195 for the first torus angle, by the
#   same argument on the same symplectic arena: the five ...Fst names below are EARNED as #195's are;
#   schrodingerHamiltonian_binaryB evaluates the existing schrodingerHamiltonian at one matrix.)
#   (2026-10-24, #195: the coupled Hamiltonian flow on the arena. isHamiltonianVectorField_torusPotential /
#   _coupledTerm / _coupled prove the vector-field equation ι_X ω = d𝓗 for the stated fields on arenaForm —
#   symplectic-manifold level, the R-016′ arena — EARNED; coupledField_eq_hamiltonianVectorField,
#   hamiltonianFlow_coupledEnergy, hamiltonianFlow_activeFlow and activated_hamiltonian identify explicit
#   flows with IsSymplectic.hamiltonianFlow by uniqueness of integral curves — EARNED; the
#   schrodingerHamiltonian_* / mdifferentiableAt_ / continuous_…_coupledOrbit names are facts about the
#   already-declared energy function −2⟨H⟩, operator sense.)
#   (2026-10-24, #202: the echo on ℂℙᴺ × T² × T². echoForm_isSymplectic is IsSymplectic.prodForm run once
#   more — EARNED; isHamiltonianVectorField_fstLift / _outerTerm / _twoCoupled prove ι_X ω = d𝓗 for the
#   stated fields on echoForm — EARNED; twoCoupledField_eq_hamiltonianVectorField,
#   hamiltonianFlow_twoCoupledEnergy, hamiltonianFlow_echoFlow, map_hamiltonianFlow_echoFlow and
#   echo_hamiltonian identify explicit flows with IsSymplectic.hamiltonianFlow by uniqueness of integral
#   curves — EARNED; schrodingerHamiltonian_hamOccA and continuous_schrodingerHamiltonian_twoCoupledOrbit
#   are facts about the already-declared energy function −2⟨H⟩, operator sense.)
#   (2026-10-28, #222: toEuclideanLin_fieldHamiltonian is an operator identity about the already-declared
#   CV matrix fieldHamiltonian (CV/FieldModes.lean) — it equals dΓ(1) + K/2 on the truncated Fock space,
#   operator sense; no symplectic or Hamiltonian-flow claim.)
#   (2026-10-29, #208: abs_schrodingerHamiltonian_le, abs_schrodingerHamiltonian_hamB_le and
#   exists_abs_schrodingerHamiltonian_hamB_eq are norm bounds on the already-declared energy function
#   −2⟨H⟩, operator sense; no symplectic or Hamiltonian-flow claim.)
#   (2026-12-14, #445: schrodingerHamiltonian_exchangeQ_mem is a range bound, in [-2, 0], on the
#   already-declared energy function −2⟨H⟩ at an exchange's generator, operator sense; no symplectic or
#   Hamiltonian-flow claim.)
#   (2026-10-29, #225: the clock coupled to the echo on (ℂℙᴺ × T² × T²) × (ℂℙᴹ × T²). crossForm_isSymplectic
#   is IsSymplectic.prodForm run once more — EARNED; isHamiltonianVectorField_crossCouplingTerm / _cross
#   (with the namespaced lifts IsHamiltonianVectorField.prodForm_fst / _snd) prove ι_X ω = d𝓗 for the stated fields on crossForm —
#   EARNED; crossField_eq_hamiltonianVectorField, hamiltonianFlow_crossEnergy, hamiltonianFlow_coupledFlow,
#   map_hamiltonianFlow_coupledFlow and coupled_hamiltonian identify explicit flows with
#   IsSymplectic.hamiltonianFlow by uniqueness of integral curves — EARNED.)
#   (2026-11-08, #325: expectation_isHamiltonianVectorField proves ι_X ω = d⟨B⟩ for X = -½ X_B on
#   fsForm, from schrodingerField_isHamiltonianVectorField by linearity — EARNED;
#   poissonBracket_schrodingerHamiltonian is the bracket ω(X_A, X_B) of the already-declared energy
#   functions −2⟨A⟩, −2⟨B⟩, computed as −2⟨−i[A, B]⟩ — EARNED.)
#   (2026-11-08, #326: mfderiv_schrodingerHamiltonian_eq_zero_of_isLocalExtr is Fermat's rule for
#   the already-declared energy function −2⟨A⟩ read in a chart — no new symplectic claim.)
#   (2026-11-08, #328: isHamiltonianVectorField_trace_unitaryMomentMap proves ι_X ω = d f for
#   f = tr(μ A) = ⟨A⟩ and X = -½ X_A on fsForm, by rewriting f to ⟨A⟩ (#325) — EARNED.)
#   (2026-11-08, #341: localHamiltonianVector_schrodingerHamiltonian identifies the chart-level
#   Hamiltonian vector of the already-declared energy −2⟨H⟩ with schrodingerChartField, by
#   uniqueness (chartField_hamiltonianVectorField) — no new symplectic claim.)
#   (2026-11-09, #349: the Dirac ring and a pointer on the R-016′ arena. diracPointer_hamiltonian
#   identifies an explicit flow with IsSymplectic.hamiltonianFlow of diracPointerEnergy on arenaForm,
#   through hamiltonianFlow_coupledEnergy (uniqueness of integral curves) — EARNED;
#   hamiltonianVectorField_diracPointer_snd / _siteRay read the torus component of
#   IsSymplectic.hamiltonianVectorField of that energy off coupledField_eq_hamiltonianVectorField
#   (ι_X ω = d𝓗 on arenaForm) — EARNED; schrodingerHamiltonian_diracA / _diracB are values of the
#   already-declared energy function −2⟨H⟩ at reindexed matrices, operator sense.)
#   (2026-11-10, #357: the generic form of #349's identification, for any Hermitian pair and any
#   index equivalence. hamiltonianFlow_coupledEnergy_reindex is hamiltonianFlow_coupledEnergy
#   read in the carrier's own index — EARNED through it; schrodingerHamiltonian_reindex is the
#   value of the already-declared energy function −2⟨C⟩ at a reindexed matrix, operator sense.)
#   (2026-12-03, #437, UD-304: triStep_isSymplectic and quadStep_isSymplectic are
#   stepForm_isSymplectic applied twice and three times to arenaForm, the arena with the
#   detector and one or two stamps, EARNED through it.)
#   (2026-12-19, #446: hexaForm_isSymplectic is stepForm_isSymplectic applied to pentaForm, the
#   six-torus arena — EARNED through it.)
#   (2026-11-14, #389: pentaForm_isSymplectic is stepForm_isSymplectic applied to quadForm, the
#   five-torus arena — EARNED through it.)
#   (2026-11-13, #381: quadForm_isSymplectic is stepForm_isSymplectic applied to triForm, the
#   four-torus arena — EARNED through it.)
#   (2026-11-11, #368: the pointer step and the three-torus arena. stepForm_isSymplectic is
#   IsSymplectic.prodForm with the torus area form, for any symplectic base form, and triForm_isSymplectic is it
#   applied to echoForm — EARNED; isHamiltonianVectorField_stepLift / _stepTerm / _step prove
#   i_X (stepForm b) = dH for the stated fields, given Hamiltonian vector fields of H and G on the base —
#   EARNED, and they are the general form of _fstLift / _outerTerm / _twoCoupled above;
#   hamiltonianFlow_stepEnergy and hamiltonianFlow_stepEnergy_fst identify an explicit skew product with
#   IsSymplectic.hamiltonianFlow by uniqueness of integral curves on a compact base — EARNED;
#   hamiltonianFlow_congr says the flow depends on the energy and not on its smoothness proof;
#   map_hamiltonianFlow_stepEnergy is a measure statement about that flow, conditional on the base
#   flows, read off the closed form — no claim about the top-form measure of the product form;
#   #372 LF4/ProductFlow.lean: isHamiltonianVectorField_prodEnergy proves i_(X,Y) (prodForm a b) =
#   d(H o fst + K o snd) from the two factor fields via prodForm_fst / prodForm_snd — EARNED;
#   hamiltonianFlow_prodEnergy identifies the pair of the two factor flows with
#   IsSymplectic.hamiltonianFlow by uniqueness of integral curves on compact factors — EARNED;
#   measurePreserving_hamiltonianFlow_prodEnergy is a measure statement about that flow, conditional
#   on each factor flow being measure preserving — no claim about the product form's top-form measure;
#   #374 LF4/PointerInert.lean: hamiltonianFlow_stepEnergy_shiftMoving and _shiftMoving_fst are read
#   off the closed form hamiltonianFlow_stepEnergy (the flow commutes with translating the new
#   torus's moving angle) — EARNED, and no stronger than that closed form;
#   #440 LF4/ControlledStep.lean (UA-20): hamiltonianFlow_controlledEnergy is hamiltonianFlow_stepEnergy
#   applied to the one-pointer arena with the observable b(theta_1) * (-2<C>), a skew product over
#   the new pointer's conserved angle that names the base's flow and does not solve it — EARNED;
#   hamiltonianFlow_controlledEnergy_of_lift_eq_zero is its closed form on the fibres g(psi_2) = 0,
#   from hamiltonianFlow_coupledEnergy — EARNED, on those fibres only;
#   map_hamiltonianFlow_controlledEnergy is a measure statement about that flow, from
#   kMuL_map_hamiltonianFlow for every smooth energy on the arena — no closed form claimed;
#   #437 LF4/ReleasedFlow.lean (UA-22): isHamiltonianVectorField_releaseTerm, _controlObs and
#   _released prove iota_X omega = dH on the arena for b(theta_1) * (-2<C>) and for the whole
#   energy, by the argument of isHamiltonianVectorField_coupledTerm — EARNED;
#   hamiltonianFlow_released is the closed form of that energy's flow from a point where <C> = 0,
#   for C commuting with A and B, by an explicit integral curve and uniqueness — EARNED, at
#   those points only; schrodingerHamiltonian_mul_smul_of_commute and _mul_smul_self say that
#   -2<B> and -2<C> are unchanged by commuting unitaries — statements about expectations;
#   #437 RecordLayer/UnifiedReleasedCarrier.lean: hamiltonianFlow_released_reindex and
#   hamiltonianFlow_released_composite are hamiltonianFlow_released read in a carrier's
#   coordinates and on a product of two carriers — EARNED, and no stronger than it;
#   hamiltonianFlow_released_return (RecordLayer/UnifiedReleasedReturn.lean) is the composite
#   with K = H_R - <H_R>, the constant dropped from the ray's motion — EARNED, same scope;
#   hamiltonianFlow_released_return_idle (RecordLayer/UnifiedReleasedClock.lean) is that flow
#   with the clock shown to be 0 while the pointer's observable is 0 — EARNED, same scope;
#   RecordLayer/UnifiedReleasedDetector.lean: hamiltonianFlow_stepEnergy_arena_of_lift_eq_zero
#   is hamiltonianFlow_stepEnergy on a fibre where the new profile vanishes, the argument of
#   hamiltonianFlow_controlledEnergy_of_lift_eq_zero for any two smooth functions — EARNED;
#   hamiltonianFlow_released_detector and _detector_idle are that step over
#   hamiltonianFlow_released_return, on those fibres only — EARNED, no closed form off them;
#   #437 LF4/EchoLiouville.lean (UD-292): echoVolume_map_hamiltonianFlow is
#   IsSymplectic.map_hamiltonianFlow_topFormMeasure_wedgePow for stepForm (arenaForm N) on
#   (CP^N x T^2) x T^2, the top-form measure of its (N+2)nd power — EARNED for that measure;
#   it is NOT identified with mu_FS (x) vol (x) vol and NOT shown nonzero (module header);
#   #444 LF4/LawStepFlow.lean (UD-360): hamiltonianFlow_stepEnergy_of_lift_eq_zero is
#   hamiltonianFlow_stepEnergy on a fibre where the new profile vanishes, for any compact
#   symplectic base and any smooth G (the base then moves by its own flow of H) — EARNED
#   through it, no closed form off those fibres;
#   #444 RecordLayer/UnifiedLawFlowInstance.lean (UD-361): schrodingerHamiltonian_swapRead_orbit
#   evaluates the function schrodingerHamiltonian (= -2<B>) of the swap along a diagonal
#   unitary's orbit on CP^1; the word names that function, it asserts no flow — EARNED as
#   schrodingerHamiltonian_reindex is.)
#   #445 RecordLayer/NoSymplecticReset.lean (RS3 tasks 4 and 5): schrodingerHamiltonian_edgeA/_edgeB
#   evaluate the function schrodingerHamiltonian (= -2<.>) of -(L/2)P and of -1/2; the word names
#   that function. snd_mfderiv_hamiltonianVectorField_edgeEnergy is about the corpus's
#   IsSymplectic.hamiltonianVectorField of a smooth energy on the arena (EARNED: arenaForm is
#   symplectic). no_fresh_reset_hamiltonianFlow, _comp, _threeQubit are statements about
#   IsSymplectic.hamiltonianFlow of an arbitrary smooth energy for an arbitrary time, proved
#   through IsSymplectic.preservesForm_hamiltonianFlow (the flow preserves the form on tangent
#   vectors, Mathlib/Geometry/Manifold/HamiltonianFlowSymplectic.lean) — EARNED; they exclude a
#   reset for every carrier only, in the product form of FreshPointerPrice.lean.
#   #445 RecordLayer/GainDetector.lean (RS4): schrodingerHamiltonian_gainB evaluates the function
#   schrodingerHamiltonian (= -2<.>) of -c/2 - (g/2)P as c + g<P>; the word names that function.
#   #447 RecordLayer/RecordReleaseChain.lean (RS7, UD-395): isHamiltonianVectorField_releaseStep is
#   the corpus's IsHamiltonianVectorField (iota_X omega = dH) for stepForm of a symplectic base and
#   the energy H + G g(psi_2) + c w(psi_1) K, the sum of isHamiltonianVectorField_step and
#   isHamiltonianVectorField_windowTerm; hamiltonianFlow_releaseStep is the closed form of
#   IsSymplectic.hamiltonianFlow of that energy on a fibre g(psi_2) = 0 along a curve with K = 0,
#   by uniqueness of integral curves (EARNED: stepForm of a symplectic form is symplectic).
#   schrodingerHamiltonian_smul_of_commute and schrodingerHamiltonian_two_smul_of_commute say that
#   the function schrodingerHamiltonian (= -2<.>) of a matrix is unchanged by the unitaries of
#   matrices that commute with it; the word names that function.
#   #447 RecordLayer/TwoClockRun.lean (RS8, UD-398): schrodingerHamiltonian_scalarObs evaluates the
#   function schrodingerHamiltonian (= -2<.>) of k times the identity as -2k; the word names that
#   function.
DECLARED_VOCAB_THEOREMS="arenaLiouville_cylinder
schrodingerHamiltonian_scalarObs
isHamiltonianVectorField_releaseStep
hamiltonianFlow_releaseStep
schrodingerHamiltonian_smul_of_commute
schrodingerHamiltonian_two_smul_of_commute
hamiltonianFlow_stepEnergy_of_lift_eq_zero
schrodingerHamiltonian_swapRead_orbit
hamiltonianFlow_coupledEnergy_reindex
schrodingerHamiltonian_reindex
diracPointer_hamiltonian
hamiltonianVectorField_diracPointer_siteRay
hamiltonianVectorField_diracPointer_snd
schrodingerHamiltonian_diracA
schrodingerHamiltonian_diracB
localHamiltonianVector_schrodingerHamiltonian
isHamiltonianVectorField_trace_unitaryMomentMap
mfderiv_schrodingerHamiltonian_eq_zero_of_isLocalExtr
expectation_isHamiltonianVectorField
poissonBracket_schrodingerHamiltonian
toEuclideanLin_fieldHamiltonian
kahlerFstSector_projectiveLaw
kahlerFstSector_epistemicMeasure_projectiveLaw
kahler_preparation_density
kahler_preparationDensity_apply
kahler_preparationDensity_apply_unitSection
kahler_preparations_overlap
kSectorData_fromPreparation_liouville_apply
arenaLiouville_sys_marginal
coupling_hamiltonian_duality
eq_hamiltonianVectorFieldOf_of_forall
IsPhaseHamiltonian
isPhaseHamiltonian_coordEnergy
IsHamiltonianVectorField
continuous_torusHamiltonian
torusHamiltonian_chartInv
hasMFDerivAt_torusHamiltonian
torusField_isHamiltonianVectorField
torusHamiltonian_single
mdifferentiable_torusHamiltonian
eq_add_const_of_isHamiltonianVectorField
eq_torusHamiltonian_of_nonneg_of_sum
isLocallyHamiltonian
continuous_schrodingerHamiltonian
schrodingerHamiltonian_chartInv
hasMFDerivAt_schrodingerHamiltonian
schrodingerField_isHamiltonianVectorField
schrodingerHamiltonian_neg_diagonal
apply_hamiltonianVectorAt
eq_hamiltonianVectorAt
hamiltonianVectorField_isHamiltonianVectorField
IsSymplectic
torusField_eq_hamiltonianVectorField
schrodingerField_eq_hamiltonianVectorField
trivializationAt_hamiltonianVectorField_snd
contDiffAt_localHamiltonianVector
localRep_apply_localHamiltonianVector
flatInteriorProduct_localHamiltonianVector
extDeriv_flatInteriorProduct_localHamiltonianVector
flatLieDeriv_localHamiltonianVector_localRep_eq_zero
contMDiff_hamiltonianVectorField
contMDiff_schrodingerHamiltonian
contMDiff_torusHamiltonian
exists_isMIntegralCurveAt_hamiltonianVectorField
isMIntegralCurve_hamiltonianVectorField_eq
fsForm_isAlmostKahler
fsForm_isKahler
unitaryFlowSetup_liouvilleMeasure_eq_fsVolumeNormalized
trivialKahlerOnticSetup_liouvilleMeasure_eq_fsVolumeNormalized
fsVolume_eq_smul_unitaryFlowSetup_liouvilleMeasure
fsVolumeNormalized_isForcedKahlerVolume
unitaryFlowSetup_isKahler_liouville
manyToOneSetup_liouvilleMeasure_eq_fsVolumeNormalized_prod
manyToOneSetup_map_pi_liouvilleMeasure_eq_fsVolumeNormalized
manyToOneSetup_isKahler_liouville
torusHamiltonian_eq_of_isMIntegralCurve_torusField
torusHamiltonian_torusUnitary_smul
contDiffAt_localHamiltonianVector_of_contMDiff
contMDiff_hamiltonianVectorField_of_contMDiff
contMDiff_omega_hamiltonianVectorField
chartField_hamiltonianVectorField
fsVolume_map_hamiltonianFlow
fsVolumeNormalized_map_hamiltonianFlow
hamiltonianFlow_schrodingerHamiltonian
hamiltonianFlow_torusHamiltonian
manyToOneSchrodingerSetup_projectedFlow_eq_hamiltonianFlow
manyToOneSchrodingerSetup_flow_eq_hamiltonianFlow
hamiltonianFlow_schrodinger_eq
isHolomorphicMap_hamiltonianFlow_schrodinger
fsMetric_hamiltonianFlow_schrodinger
hamiltonianFlow_schrodingerHamiltonian_eq
sigma_tpm_law_hamiltonianFlow
sigma_jarzynski_hamiltonianFlow
hamiltonianField_base_eq_zero
untriggeredCurve_isHamiltonianCurve
hamiltonianField_interactionH
hamiltonianCurve_unique
torusAreaForm_isSymplectic
arenaForm_isSymplectic
arenaVolume_map_hamiltonianFlow
kMuL_smul_map_hamiltonianFlow
kMuL_map_hamiltonianFlow
isHamiltonianVectorField_sectorEnergy
hamiltonianVectorField_sectorEnergy
hamiltonianFlow_sectorEnergy
hamiltonianFlow_sectorEnergy_schrodinger
isLocallyHamiltonian_torusStrokeField
not_isHamiltonianVectorField_torusStrokeField
mdifferentiableAt_of_isHamiltonianVectorField_torusStrokeField
mfderiv_apply_torus_of_isHamiltonianVectorField
momentumH_hamiltonianField
translationCurve_isHamiltonianCurve
fieldHamiltonian_mulVec_single
fundamentalForm_hamiltonianVectorFieldOf
hamiltonian_duality
fsMeasure_isForcedKahlerVolume
hamiltonian_eq_diagonal
hamiltonian_groundEnergy
fieldHamiltonian_isHermitian
hamiltonian_isHermitian
interactionHamiltonian_isHermitian
neg_I_smul_fieldHamiltonian
interactionPicture_neg_I_smul_fieldHamiltonian
hasSum_dysonTerm_fieldHamiltonian
hamiltonian_mulVec_single
isFubiniStudyKahler
kahler_robertson_ontic_variance
kahlerConstraintDynamics_flow
kahlerProjectiveSector_pi
manyToOneSetup_baseVolume_isForcedKahlerVolume
manyToOneSetup_liouville_eq_product
ofKählerPreparation_singlet_frequency_convergence
ofKählerPreparationFlow_flow_frequency_convergence
ofKählerPreparationFlow_phi_ne_id
ofKählerPreparationFlow_preEvent
pointerLiouville_arenaReady
productProjectedFlow_hasHamiltonianRealisation
quadraticEnergy_hamiltonian_duality
relFieldHamiltonian_isHermitian
relFieldHamiltonian_mulVec_single
schrodinger_flow_kahler_symplectomorphism
shear_piecewise_hamiltonian
trivialKahlerOnticSetup_bargmann_selection
trivialKahlerOnticSetup_eq_unitary_family
trivialKahlerOnticSetup_phase_lift
trivialKahlerOnticSetup_projective_representation
trivialKahlerOnticSetup_projUnitary
trivialKahlerOnticSetup_schrodinger_form
trivialKahlerOnticSetup_sigmaFlow_schrodinger_form
trivialKahlerOnticSetup_transProbPreserving
trivialKahlerOnticSetup_unitary_of_clopen
trivialKahlerOnticSetup_unitary_or_antiunitary
unitaryFlowSetup_liouville_isForcedKahlerVolume
unitaryFlowSetup_liouville_isProbability
measurable_hamiltonianShift
hamiltonianShift_eq_zero_of_offCorridor
hamiltonianField_strokeH
hamiltonianShift_eq_strokeCurve_one
strokeCurve_hasDerivAt_hamiltonianField
isJointLift_hamiltonianShift
jointLift_hamiltonianShift_measurePreserving
fsForm_isSymplectic
standardSymplecticBilin_apply
standardSymplecticBilin_self
exists_continuousLinearEquiv_eq_standardSymplecticForm_comp
wigner_liouville
wigner_liouville_add_eq_zero
activated_hamiltonian
continuous_schrodingerHamiltonian_coupledOrbit
coupledField_eq_hamiltonianVectorField
hamiltonianFlow_activeFlow
hamiltonianFlow_coupledEnergy
isHamiltonianVectorField_coupled
isHamiltonianVectorField_coupledTerm
isHamiltonianVectorField_torusPotential
isHamiltonianVectorField_torusPotentialFst
isHamiltonianVectorField_coupledTermFst
isHamiltonianVectorField_coupledFst
coupledFieldFst_eq_hamiltonianVectorField
hamiltonianFlow_coupledEnergyFst
schrodingerHamiltonian_binaryB
mdifferentiableAt_schrodingerHamiltonian
schrodingerHamiltonian_add
schrodingerHamiltonian_hamA
schrodingerHamiltonian_hamB
schrodingerHamiltonian_real_smul
echoForm_isSymplectic
isHamiltonianVectorField_fstLift
isHamiltonianVectorField_outerTerm
isHamiltonianVectorField_twoCoupled
twoCoupledField_eq_hamiltonianVectorField
hamiltonianFlow_twoCoupledEnergy
hamiltonianFlow_echoFlow
map_hamiltonianFlow_echoFlow
echo_hamiltonian
stepForm_isSymplectic
triForm_isSymplectic
quadForm_isSymplectic
pentaForm_isSymplectic
hexaForm_isSymplectic
triStep_isSymplectic
quadStep_isSymplectic
isHamiltonianVectorField_stepLift
isHamiltonianVectorField_stepTerm
isHamiltonianVectorField_step
hamiltonianFlow_stepEnergy
hamiltonianFlow_stepEnergy_fst
hamiltonianFlow_congr
map_hamiltonianFlow_stepEnergy
isHamiltonianVectorField_prodEnergy
hamiltonianFlow_prodEnergy
measurePreserving_hamiltonianFlow_prodEnergy
hamiltonianFlow_stepEnergy_shiftMoving
hamiltonianFlow_stepEnergy_shiftMoving_fst
hamiltonianFlow_controlledEnergy
hamiltonianFlow_controlledEnergy_of_lift_eq_zero
map_hamiltonianFlow_controlledEnergy
isHamiltonianVectorField_releaseTerm
isHamiltonianVectorField_controlObs
isHamiltonianVectorField_released
isHamiltonianVectorField_releasedFibre
hamiltonianFlow_released
hamiltonianFlow_released_reindex
hamiltonianFlow_released_composite
hamiltonianFlow_released_return
hamiltonianFlow_released_return_idle
hamiltonianFlow_stepEnergy_arena_of_lift_eq_zero
hamiltonianFlow_released_detector
hamiltonianFlow_released_detector_idle
echoVolume_map_hamiltonianFlow
schrodingerHamiltonian_mul_smul_of_commute
schrodingerHamiltonian_mul_smul_self
schrodingerHamiltonian_hamOccA
continuous_schrodingerHamiltonian_twoCoupledOrbit
abs_schrodingerHamiltonian_le
abs_schrodingerHamiltonian_hamB_le
exists_abs_schrodingerHamiltonian_hamB_eq
crossForm_isSymplectic
isHamiltonianVectorField_crossCouplingTerm
isHamiltonianVectorField_cross
crossField_eq_hamiltonianVectorField
hamiltonianFlow_crossEnergy
hamiltonianFlow_coupledFlow
map_hamiltonianFlow_coupledFlow
coupled_hamiltonian
measurePreserving_arena_hamiltonianFlow
arenaVolume_register_after_hamiltonianFlow_null
schrodingerHamiltonian_zero_matrix
hamiltonianFlow_sectorEnergy
hamiltonianFlow_stepEnergy_inert
measurePreserving_echo_hamiltonianFlow
isHamiltonianVectorField_clockTerm
isHamiltonianVectorField_windowTerm
isHamiltonianVectorField_clockEnergy
hamiltonianFlow_energy_eq
hamiltonianFlow_clockEnergy
hamiltonianFlow_clockEnergy_fst_eq_of_shut
isHamiltonianVectorField_stepFst
hamiltonianFlow_fstEnergy
hamiltonianFlow_stepEnergyFst
towerForm_isSymplectic
hamiltonianFlow_carrierEnergy
hamiltonianFlow_towerCoupled
hamiltonianFlow_towerCoupledFst
hamiltonianFlow_allCoupled_succ
hamiltonianFlow_allCoupled_carrier
hamiltonianFlow_allCoupled_pointers
schrodingerHamiltonian_add_real_smul
hamiltonianFlow_ctrlDet
hamiltonianFlow_ctrlDet_eq
hamiltonianFlow_ctrlEx
hamiltonianFlow_tailDet
hamiltonianFlow_tailEx
towerVolume_map_hamiltonianFlow
measurePreserving_tower_hamiltonianFlow
towerMu_map_hamiltonianFlow
schrodingerHamiltonian_exchangeQ_mem
schrodingerHamiltonian_edgeA
schrodingerHamiltonian_edgeB
snd_mfderiv_hamiltonianVectorField_edgeEnergy
no_fresh_reset_hamiltonianFlow
no_fresh_reset_hamiltonianFlow_comp
no_fresh_reset_hamiltonianFlow_threeQubit
schrodingerHamiltonian_gainB"

OPEN_SCOPE_PHRASES='remains open|recorded extension|not claimed here'

# ------------------------------------------------- (7e) GROUP-NAMING INVENTORY --
# Added 2026-08-20 after the SU(N)/U(N) fix. Every definition and theorem in the
# Fubini-Study layer quantifies over Matrix.unitaryGroup = U(N), but docstrings said
# "SU(N)" for a year — recorded by necessity-audit item 13 (2026-08-09) yet never
# fixed, because audit findings have no expiry hook. This check is the mechanical
# residue: any "SU(" in Lean source outside the declared explanatory sites fails
# loudly, forcing the U(N)-vs-SU(N) question to be answered consciously at the site.
# The two declared sites are the equivalence remarks kept ON PURPOSE (the centre
# acts trivially on projective space, so the literature's SU(N) reading is the same
# condition; FubiniStudy.lean header) and LF2/Setup.lean's abstract-G note.
#
# CliffordTAngle.lean (2026-09-25, BACKLOG #68) is the third declared site, and the
# justification is a THEOREM IN THE SAME FILE, not a reading convention: det_htht
# computes det(T.HTH) = e^{i pi/2} exactly, so e^{-i pi/4} . T.HTH has determinant 1
# and the two prose mentions of SU(2) (the header and trace_htht_eq_cos_htAngle's
# docstring, naming the group whose half-trace parametrises a rotation angle) are
# licensed by that determinant, not asserted. Nothing in the file QUANTIFIES over a
# group: the statements are about the trace and determinant of one 2x2 matrix. The
# SU(2) Euler decomposition that #81 will need is not here.
#
# SU2Rotation.lean (2026-09-25, BACKLOG #80) is the fourth site, same justification
# shape: su2_det computes the determinant w^2 + x^2 + y^2 + z^2 of the parametrisation,
# so calling the unit-sphere image SU(2) is a theorem in the file, and the two mentions
# are the module title and the honest-scope sentence about what is NOT proved (filling
# the group needs a second axis, #81). Again nothing quantifies over a group: every
# statement is about one 2x2 matrix or about the map R -> matrices.
#
# EulerDecomposition.lean (2026-09-26, BACKLOG #84) is the fifth site, and the
# tightest: its ONE mention is the docstring of exists_euler_of_det_one, whose own
# hypothesis is hdet : U.det = 1. So "the Euler decomposition in SU(2)" names exactly
# the theorem's hypothesis -- the determinant-one subgroup is pinned by the statement,
# not asserted by the prose. The quantifier in that file is Matrix.unitaryGroup (Fin 2),
# i.e. U(2), everywhere including in exists_euler, which is the U(2) statement.
#
# CliffordTDensity.lean (2026-09-26, BACKLOG #81) is the sixth site, three mentions: the module
# title, the honest-scope sentence about what density means, and one section header. All three name
# the group of det_one_mem_cliffordTLim, whose own hypothesis is hdet : U.det = 1 -- so the
# determinant-one subgroup is pinned by a theorem in the file, not asserted by prose. The quantifier
# there is Matrix.unitaryGroup (Fin 2) = U(2), including in exists_phase_mem_cliffordTLim, which is
# the U(2)-modulo-phase statement.
#
# RotatingFrame.lean (2026-09-28, BACKLOG #56) is the seventh site, one mention: the docstring
# of axisRot_z_conj, which names the standard SU(2) -> SO(3) homomorphism to say which classical
# map its statement is an instance of. The statement itself is about one 2x2 matrix identity
# (conjugating pauliAxis a b c by axisRot 0 0 1 phi turns (a, b) by phi), so nothing quantifies
# over a group here either; the file's other quantifiers are Matrix.unitaryGroup (Fin N) = U(N),
# in rotProp_mem_unitaryGroup.
# CliffordTNet.lean (2026-10-06, BACKLOG #113) is the eighth site, three mentions: the module title,
# the section header, and the scope note recording the route the row proposed and the file does not
# take. The equivalence is LITERAL here rather than argued: every statement in the file quantifies
# over su2Set = {U | U in Matrix.unitaryGroup (Fin 2) C AND U.det = 1}, so the det = 1 conjunct is
# present in the Lean text and "SU(2)" names exactly that set. Nothing in the file quantifies over
# U(2) and calls it SU(2); the net theorem's hypothesis is membership in su2Set.
DECLARED_SU_MENTIONS="CsdLean4/LF2/Setup.lean:1
CsdLean4/Mathlib/LinearAlgebra/Projectivization/FubiniStudy.lean:2
CsdLean4/Mathlib/QuantumInfo/CliffordTAngle.lean:2
CsdLean4/Mathlib/QuantumInfo/CliffordTDensity.lean:3
CsdLean4/Mathlib/QuantumInfo/CliffordTNet.lean:3
CsdLean4/Mathlib/QuantumInfo/EulerDecomposition.lean:1
CsdLean4/Mathlib/QuantumInfo/RotatingFrame.lean:1
CsdLean4/Mathlib/QuantumInfo/SU2Rotation.lean:2"

echo "check-claims: verifying code against the canonical claims block…"

# (1) axiom set
# Fast path: a raw batched grep for `^axiom` is a strict SUPERSET of the
# comment-stripped result (stripping can only remove matches, never add one), so
# when it finds nothing the answer is provably empty and no per-file awk is needed.
# Only candidate files pay the strip_comments cost.
ax_candidates="$(srcfiles | tr '\n' '\0' \
  | xargs -0 grep -lE '^axiom[[:space:]]' 2>/dev/null || true)"
if [ -z "$ax_candidates" ]; then
  found_ax=""
else
  found_ax="$(printf '%s\n' "$ax_candidates" | while read -r f; do
      [ -n "$f" ] || continue
      strip_comments "$f" | grep -oE '^axiom[[:space:]]+[A-Za-z_][A-Za-z0-9_'\'']*' \
        | awk '{print $2}'
    done | sort -u)"
fi
decl_ax="$(printf '%s\n' "$DECLARED_AXIOMS" | grep -v '^[[:space:]]*$' | sort -u)"
if [ "$found_ax" = "$decl_ax" ]; then
  if [ -z "$found_ax" ]; then
    say_ok "imported axioms: none (zero-axiom posture — busch_effect_gleason discharged)"
  else
    say_ok "imported axioms == { $(echo "$found_ax" | tr '\n' ' ')}"
  fi
else
  say_fail "axiom set mismatch. declared: [$(echo "$decl_ax" | tr '\n' ' ')]  found: [$(echo "$found_ax" | tr '\n' ' ')]"
fi

# (2) := True placeholder inventory
found_ph="$(srcfiles | tr '\n' '\0' \
  | xargs -0 grep -nE '[A-Za-z_][A-Za-z0-9_]*[[:space:]]*:=[[:space:]]*True([[:space:]]|$)' 2>/dev/null \
  | sed -E 's|^([^:]+):[0-9]+:[[:space:]]*([A-Za-z_][A-Za-z0-9_]*)[[:space:]]*:=.*|\1:\2|' \
  | sort -u)"
decl_ph="$(printf '%s\n' "$DECLARED_PLACEHOLDERS" | grep -v '^[[:space:]]*$' | sort -u)"
if [ "$found_ph" = "$decl_ph" ]; then
  if [ -z "$found_ph" ]; then
    say_ok ":= True placeholders: none remain (all de-vacuumed)"
  else
    say_ok ":= True placeholders == declared inventory ($(printf '%s\n' "$decl_ph" | grep -c .) sites)"
  fi
else
  say_fail "placeholder set mismatch (new/removed := True — fix code or update the CLAIMS block)."
  echo "        declared:"; printf '%s\n' "$decl_ph"   | sed 's/^/          /'
  echo "        found:";    printf '%s\n' "$found_ph"  | sed 's/^/          /'
fi

# (3) FiniteQMClosure field count
FQC="$SRC/SigmaLayer/FiniteQMClosure.lean"
n_fields="$(awk '/^structure FiniteQMClosure/{s=1;next} /^theorem unifiedFiniteQMClosure/{s=0} s' "$FQC" \
            | grep -cE '^  [a-z_]+ :')"
if [ "$n_fields" = "$FINITEQMCLOSURE_FIELDS" ]; then
  say_ok "FiniteQMClosure has $FINITEQMCLOSURE_FIELDS fields"
else
  say_fail "FiniteQMClosure field count: declared $FINITEQMCLOSURE_FIELDS, found $n_fields"
fi

# (4) backing theorems exist
while read -r thm; do
  [ -z "$thm" ] && continue
  # Test for OUTPUT, not xargs's exit status: once the file list exceeds one xargs batch,
  # every batch without a match makes xargs exit 123 even though another batch found the
  # declaration (first seen 2026-09-07, when the 608th module tipped the list over).
  if srcfiles | xargs grep -lE "^(theorem|lemma|def|noncomputable def)[[:space:]]+([A-Za-z0-9_'.]+\.)?$thm([[:space:](:{]|\$)" 2>/dev/null | grep -q .; then
    :
  else
    say_fail "backing theorem '$thm' not found as a declaration (CONNECTED claim orphaned?)"
  fi
done <<< "$DECLARED_BACKING_THEOREMS"
[ "$fail" -eq 0 ] && say_ok "all $(printf '%s\n' "$DECLARED_BACKING_THEOREMS" | grep -c .) backing theorems exist" || true

# (5) forbidden phrases in forward-claim docs
for doc in "${FORWARD_DOCS[@]}"; do
  [ -f "$doc" ] || { say_fail "forward-claim doc missing: $doc"; continue; }
  for phrase in "${FORBIDDEN_PHRASES[@]}"; do
    if grep -Fq "$phrase" "$doc"; then
      say_fail "forbidden phrase in $doc: \"$phrase\""
    fi
  done
done
[ "$fail" -eq 0 ] && say_ok "no forbidden A5-overclaim phrases in forward-claim docs" || true

# (5b) A5-mislabel aliases in the swept forward-claim docs
alias_fail=0
for doc in "${ALIAS_DOCS[@]}"; do
  [ -f "$doc" ] || { say_fail "alias-scan doc missing: $doc"; alias_fail=1; continue; }
  for alias in "${FORBIDDEN_ALIASES[@]}"; do
    if grep -Fq "$alias" "$doc"; then
      say_fail "A5-mislabel alias in $doc: \"$alias\" (use SO-1 for the sector-origin gap; A5 = projectability)"
      alias_fail=1
    fi
  done
done
[ "$alias_fail" -eq 0 ] && say_ok "no A5-mislabel aliases in the swept forward-claim docs (A5≠SO-1 kept distinct)" || true

# (6) epistemic-status scan: strong claim word + weak evidence on the same line
epi_fail=0
for doc in "${EPISTEMIC_DOCS[@]}"; do
  [ -f "$doc" ] || { say_fail "epistemic-scan doc missing: $doc"; epi_fail=1; continue; }

  # (6a) co-occurrence: a settled-claim word beside evidence that is not a proof.
  while IFS= read -r hit; do
    [ -z "$hit" ] && continue
    ln="${hit%%:*}"
    say_fail "epistemic overclaim $doc:$ln — a settled-claim word cites non-proof evidence; qualify it or mark it a conjecture"
    epi_fail=1
  done < <(grep -nE "$EPISTEMIC_STRONG" "$doc" 2>/dev/null \
           | grep -E "$EPISTEMIC_WEAK" \
           | grep -vE "$EPISTEMIC_EXEMPT" \
           | cut -d: -f1 | sed 's/$/:/')

  # (6b) blocklist: phrases never acceptable unless the line retracts them.
  for phrase in "${EPISTEMIC_BLOCKLIST[@]}"; do
    while IFS= read -r ln; do
      [ -z "$ln" ] && continue
      say_fail "forbidden epistemic phrase in $doc:$ln — \"$phrase\" (retract it or state the actual evidence)"
      epi_fail=1
    done < <(grep -nF "$phrase" "$doc" 2>/dev/null \
             | grep -vE "$EPISTEMIC_EXEMPT" \
             | cut -d: -f1)
  done
done
[ "$epi_fail" -eq 0 ] && say_ok "no epistemic overclaims (settled-claim words all cite proofs, not numerics/conjecture)" || true

# (7) symplectic-vocabulary inventory + parity discipline
# NOTE: batched through xargs, one grep per BATCH not per file. The per-file
# `while read` idiom used by checks (1)-(2) costs ~500 process spawns each, which is
# cheap on Linux CI and expensive enough on Windows to push this script past a
# five-minute timeout once two more passes were added (measured 2026-08-04).
found_vocab="$(srcfiles | tr '\n' '\0' \
  | xargs -0 grep -hoE "^(noncomputable )?(def|abbrev|structure) [A-Za-z0-9_']*([Ll]iouville|[Ss]ymplectic|[Kk]ahler|Kähler|[Hh]amiltonian)[A-Za-z0-9_']*" 2>/dev/null \
  | awk '{print $NF}' | sort -u)"
decl_vocab="$(printf '%s\n' "$DECLARED_SYMPLECTIC_VOCAB" | grep -v '^[[:space:]]*$' | sort -u)"
if [ "$found_vocab" = "$decl_vocab" ]; then
  say_ok "symplectic-vocabulary names == declared inventory ($(printf '%s\n' "$decl_vocab" | grep -c .) names, each with a recorded EVEN-parity justification)"
else
  say_fail "symplectic-vocabulary drift. A declaration name asserting Liouville/symplectic/Kähler is a CLAIM: add it to DECLARED_SYMPLECTIC_VOCAB with its arena's dimension parity (must be EVEN), or rename it after its construction."
  echo "        declared:"; printf '%s\n' "$decl_vocab" | sed 's/^/          /'
  echo "        found:";    printf '%s\n' "$found_vocab" | sed 's/^/          /'
fi

# (7b) the same vocabulary at structure-FIELD level
found_vfields="$(srcfiles | tr '\n' '\0' \
  | xargs -0 grep -hoE '^[[:space:]]+[A-Za-z0-9_]*([Ll]iouville|[Ss]ymplectic|[Kk]ahler|Kähler)[A-Za-z0-9_]*[[:space:]]*:[^=]' 2>/dev/null \
  | sed -E 's/^[[:space:]]+//; s/[[:space:]]*:.*//' | sort -u)"
decl_vfields="$(printf '%s\n' "$DECLARED_VOCAB_FIELDS" | grep -v '^[[:space:]]*$' | sort -u)"
if [ "$found_vfields" = "$decl_vfields" ]; then
  say_ok "symplectic-vocabulary FIELDS == declared inventory ($(printf '%s\n' "$decl_vfields" | grep -c .) fields)"
else
  say_fail "symplectic-vocabulary field drift. A structure field asserting Liouville/symplectic/Kähler is a claim too: add it to DECLARED_VOCAB_FIELDS with its justification, make it a Prop obligation, or rename it."
  echo "        declared:"; printf '%s\n' "$decl_vfields" | sed 's/^/          /'
  echo "        found:";    printf '%s\n' "$found_vfields" | sed 's/^/          /'
fi

# (7c) theorem/lemma names carrying the vocabulary
found_vthms="$(srcfiles | tr '\n' '\0' \
  | xargs -0 grep -hoE "^(theorem|lemma) [A-Za-z0-9_']*([Ll]iouville|[Ss]ymplectic|[Kk]ahler|Kähler|[Hh]amiltonian)[A-Za-z0-9_']*" 2>/dev/null \
  | awk '{print $NF}' | sort -u)"
decl_vthms="$(printf '%s\n' "$DECLARED_VOCAB_THEOREMS" | grep -v '^[[:space:]]*$' | sort -u)"
if [ "$found_vthms" = "$decl_vthms" ]; then
  say_ok "vocabulary-bearing THEOREM names == declared inventory ($(printf '%s\n' "$decl_vthms" | grep -c .) names; the one known misnomer is declared)"
else
  say_fail "vocabulary theorem drift. A theorem name asserting Liouville/symplectic/Kähler/Hamiltonian is a claim about what was PROVED: add it to DECLARED_VOCAB_THEOREMS with a justification, or rename it to what the statement establishes."
  echo "        declared:"; printf '%s\n' "$decl_vthms" | sed 's/^/          /'
  echo "        found:";    printf '%s\n' "$found_vthms" | sed 's/^/          /'
fi

# (7d) abstract-Sigma instantiation inventory + parity discipline
# A declaration whose RESULT type is KahlerOnticSetup is an instantiation site: it fixes
# the abstract Sigma and thereby OWES the parity claim the abstract structure cannot make.
# Signature scan: from a def/abbrev line to the first `:=`/`where` (or the decl line
# itself for one-liners), with parenthesised binder groups stripped so consumer arguments
# `(d : KahlerOnticSetup N)` do not count.
found_inst="$(srcfiles | tr '\n' '\0' | xargs -0 awk '
  function flush() {
    if (!inhdr) return
    s = buf
    while (match(s, /\([^()]*\)/)) { s = substr(s,1,RSTART-1) substr(s,RSTART+RLENGTH) }
    if (s ~ /:[^:]*KahlerOnticSetup/) print decl
    inhdr = 0
  }
  /^(noncomputable )?(def|abbrev) / {
    flush()
    decl = $0
    sub(/^(noncomputable )?(def|abbrev) /, "", decl); sub(/[^A-Za-z0-9_'"'"'].*$/, "", decl)
    buf = $0; inhdr = 1
    if ($0 ~ /:=| where/) flush()
    next
  }
  inhdr {
    buf = buf " " $0
    if ($0 ~ /:=|^ *where|[^A-Za-z]where$/) flush()
  }
  END { flush() }
' 2>/dev/null | sort -u)"
decl_inst="$(printf '%s\n' "$DECLARED_KAHLER_INSTANTIATIONS" | grep -v '^[[:space:]]*$' | sort -u)"
if [ "$found_inst" = "$decl_inst" ]; then
  say_ok "KahlerOnticSetup instantiations == declared inventory ($(printf '%s\n' "$decl_inst" | grep -c .) sites, each with a verified EVEN-parity Sigma)"
else
  say_fail "abstract-Sigma instantiation drift. A new KahlerOnticSetup instance fixes a concrete Sigma and OWES a parity justification: add it to DECLARED_KAHLER_INSTANTIATIONS with its Sigma's real dimension (must be EVEN)."
  echo "        declared:"; printf '%s\n' "$decl_inst" | sed 's/^/          /'
  echo "        found:";    printf '%s\n' "$found_inst" | sed 's/^/          /'
fi

# (7e) group-naming inventory: SU( mentions must be the declared explanatory sites
found_su="$(srcfiles | tr '\n' '\0' \
  | xargs -0 grep -cHE 'SU\(' 2>/dev/null \
  | grep -v ':0$' | sort)"
decl_su="$(printf '%s\n' "$DECLARED_SU_MENTIONS" | grep -v '^[[:space:]]*$' | sort)"
if [ "$found_su" = "$decl_su" ]; then
  say_ok "group naming: SU( mentions == declared explanatory sites ($(printf '%s\n' "$decl_su" | grep -c .) files) — everything else says U(N), matching the quantifier"
else
  say_fail "group-naming drift. The corpus quantifies over Matrix.unitaryGroup = U(N); a new 'SU(' mention must either become U(N) or be added to DECLARED_SU_MENTIONS with its equivalence justification (necessity-audit item 13 is the case history)."
  echo "        declared:"; printf '%s\n' "$decl_su" | sed 's/^/          /'
  echo "        found:";    printf '%s\n' "$found_su" | sed 's/^/          /'
fi

# (8) open-scope inventory: boundary claims are diffable, so they cannot go stale silently
found_scope="$(srcfiles | tr '\n' '\0' \
  | xargs -0 grep -cHE "$OPEN_SCOPE_PHRASES" 2>/dev/null \
  | grep -v ':0$' | sort)"
decl_scope="$(printf '%s\n' "$DECLARED_OPEN_SCOPE" | grep -v '^[[:space:]]*$' | sort)"
if [ "$found_scope" = "$decl_scope" ]; then
  say_ok "open-scope claims == declared inventory ($(printf '%s\n' "$decl_scope" | grep -c .) files) — re-read these when a BACKLOG row is discharged"
else
  say_fail "open-scope inventory drift. An honest-scope claim was added or removed: update DECLARED_OPEN_SCOPE, and CHECK whether a claim that stayed put has gone stale (that is the case this guard cannot see)."
  echo "        declared:"; printf '%s\n' "$decl_scope" | sed 's/^/          /'
  echo "        found:";    printf '%s\n' "$found_scope" | sed 's/^/          /'
fi

# (8b) scope-expiry ledger: a discharged BACKLOG row may not leave a boundary standing
expiry_fail=0
covered=""
while IFS='|' read -r sf stag; do
  [ -z "$sf" ] && continue
  covered="$covered $sf"
  if [ "$stag" != "none" ]; then
    if grep -qE "\| ~~${stag}~~" specs/BACKLOG.md 2>/dev/null; then
      say_fail "scope expiry: BACKLOG row ${stag} is struck DONE but ${sf} still carries the open boundary waiting on it — re-read the site, supersede the stale note at source, then re-tag it 'none' in DECLARED_SCOPE_WAITS"
      expiry_fail=1
    fi
  fi
done <<< "$DECLARED_SCOPE_WAITS"
# every open-scope file must carry a wait tag, so a new boundary cannot skip the ledger
while IFS=: read -r sf _; do
  [ -z "$sf" ] && continue
  case " $covered " in
    *" $sf "*) : ;;
    *) say_fail "scope expiry: $sf appears in DECLARED_OPEN_SCOPE but has no row in DECLARED_SCOPE_WAITS — classify its boundary (a BACKLOG row tag, or 'none' with a ledger note)"
       expiry_fail=1 ;;
  esac
done <<< "$DECLARED_OPEN_SCOPE"
[ "$expiry_fail" -eq 0 ] && say_ok "scope-expiry ledger: no boundary outlives its BACKLOG row (every open-scope file classified)" || true

# ------------------------------------------------------- LANDING-SURFACE GUARDS --
# The README is the surface a citing reader meets first, so it carries its own
# rules: the axiom claim must never appear unqualified, the register excludes em
# dashes, dated correction narratives belong in specs/archive, and the file must
# stay short enough to read in one screen.

# (9) "zero axioms" must be qualified in the same paragraph.
if [ -f README.md ]; then
  zero_bad=0
  while IFS= read -r para; do
    case "$para" in
      *"zero axiom"*)
        case "$para" in
          *logical*|*foundational*|*"physical posit"*) : ;;
          *) zero_bad=1 ;;
        esac ;;
    esac
  done <<< "$(awk 'BEGIN{RS="";ORS="\n"} {gsub(/\n/," "); print}' README.md)"
  if [ "$zero_bad" -eq 0 ]; then
    say_ok "README: no unqualified \"zero axioms\" claim"
  else
    say_fail "README says \"zero axioms\" without qualifying it (logical vs physical) in the same paragraph"
  fi

  # (10) register: no em dashes in the two landing documents.
  em_readme=$(grep -c '—' README.md || true)
  em_tour=0
  [ -f docs/TOUR.md ] && em_tour=$(grep -c '—' docs/TOUR.md || true)
  if [ "$em_readme" -eq 0 ] && [ "$em_tour" -eq 0 ]; then
    say_ok "landing surface: no em dashes in README or docs/TOUR.md"
  else
    say_fail "em dash found in README ($em_readme) or docs/TOUR.md ($em_tour); use commas, colons, parentheses, or separate sentences"
  fi

  # (11) no dated correction narrative in README.
  dated=$(grep -cE '(^|[^0-9])(19|20)[0-9]{2}-[0-9]{2}-[0-9]{2}([^0-9]|$)' README.md || true)
  if [ "$dated" -eq 0 ]; then
    say_ok "README: no dated correction lines (they belong in specs/archive)"
  else
    say_fail "README carries $dated dated line(s); move correction narrative to docs/TOUR.md or specs/archive/"
  fi

  # (12) size guard.
  readme_bytes=$(wc -c < README.md | tr -d ' ')
  if [ "$readme_bytes" -le 6144 ]; then
    say_ok "README size ${readme_bytes}B (limit 6144B)"
  else
    say_fail "README is ${readme_bytes}B, over the 6144B landing-surface limit"
  fi
fi

# (13) CITATION.cff C1 anchor: the "cite tag" line must name the newest C1
# tag. The line went stale three times (R2, R3, and the v1.4.x pair — found 2026-08-17);
# its own "update it in the same commit" instruction does not self-execute, so the guard
# executes it. Skips gracefully when tags are absent (shallow CI checkouts fetch none —
# the check then binds locally and on any full clone).
newest_c1=$(git tag -l 'v*-c1-*' 2>/dev/null | sort -V | tail -1)
if [ -n "$newest_c1" ] && [ -f CITATION.cff ]; then
  if grep -q "cite tag \`$newest_c1\`" CITATION.cff; then
    say_ok "CITATION.cff C1 anchor names the newest C1 tag ($newest_c1)"
  else
    say_fail "CITATION.cff C1 anchor is stale: newest C1 tag is $newest_c1 but the 'cite tag' line does not name it"
  fi
fi

echo
if [ "$fail" -eq 0 ]; then echo "check-claims: PASS"; exit 0
else echo "check-claims: FAIL — code and the canonical claims block disagree (fix code or update the CLAIMS block)"; exit 1; fi
