/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4

/-!
# AxiomAudit part: Extensions

**Category:** Special (axiom-posture regression pins; G9 split part).

CV + Thermo pins (finite-mode field content; thermodynamics track).

Split from the monolithic `Tests/AxiomAudit.lean` 2026-08-06 (BACKLOG G9):
blocks retain their original relative order; a pin lives here because its
constant's namespace classifies to this part. All parts share the umbrella's
resolution context (root import + the LF1-LF3 opens), so placement never
affects whether a pin compiles. Layer-local gate: `lake build
CsdLean4.Tests.AxiomAudit.Extensions`. Update discipline unchanged — see the
umbrella `Tests/AxiomAudit.lean` docstring and `AXIOMS.md §5`.
-/

@[expose] public section

namespace CSD.Tests.AxiomAudit

open CSD CSD.LF1 CSD.LF1.OnticSetup CSD.LF2 CSD.LF3


-- W4 (CV/ApproxCCR): the finite-dimensional obstruction to exact canonical
-- commutation. trace(QP - PQ) = 0 but trace(c•1) = c*card, so no finite matrices
-- satisfy [Q,P] = c•1 when c*card ≠ 0. The physics corollary is c = iℏ.
-- Foundational triple; CSD-free general matrix facts (the CSD reading is docstring
-- only). Motivates the finite-sector reading of position/momentum; does NOT derive CV-QM.
/-- info: 'CSD.CV.trace_commutator_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.trace_commutator_eq_zero

/-- info: 'CSD.CV.trace_scalar_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.trace_scalar_identity

/-- info: 'CSD.CV.no_exact_finite_ccr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.no_exact_finite_ccr

/-- info: 'CSD.CV.no_exact_finite_ccr_ihbar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.no_exact_finite_ccr_ihbar

-- CV-1 (CV/Position): the positive counterpart to W4 — a genuine finite position observable
-- Q_N = diag(x_j) on an N-point symmetric lattice. Hermitian, eigenvalues = the lattice points
-- (standard basis is the position eigenbasis), distinct for a≠0, bounded spectrum, centered (trace 0).
-- Foundational triple; Cat-1 general matrix facts (CSD reading is docstring only).
/-- info: 'CSD.CV.positionOp_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.positionOp_isHermitian

/-- info: 'CSD.CV.positionOp_mulVec_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.positionOp_mulVec_single

/-- info: 'CSD.CV.latticePoint_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.latticePoint_injective

/-- info: 'CSD.CV.abs_latticePoint_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.abs_latticePoint_le

/-- info: 'CSD.CV.positionOp_trace_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.positionOp_trace_eq_zero

-- CV-2/CV-3 (CV/Oscillator): the conjugate (Q,P) pair and the sharp approximate CCR. The N-level
-- truncated oscillator gives a†a = diag(n), aa† = diag(1..N-1,0), hence the truncated CCR
-- [a,a†] = 1 - N·|N-1⟩⟨N-1| (both sides trace 0, per W4). Q=(a+a†)/√2, P=(a-a†)/(i√2) are Hermitian,
-- [Q,P] = i·[a,a†], and [Q,P]·eₙ = i·eₙ exactly for every n ≠ N-1 (exact CCR on the low-energy
-- sector; the W4-forced defect is confined to the top level). Foundational triple; Cat-1.
/-- info: 'CSD.CV.truncated_ccr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.truncated_ccr

/-- info: 'CSD.CV.Q_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.Q_isHermitian

/-- info: 'CSD.CV.P_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.P_isHermitian

/-- info: 'CSD.CV.QP_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.QP_commutator

/-- info: 'CSD.CV.ccr_exact_on_bulk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.ccr_exact_on_bulk

-- CV-4 (CV/OscillatorSpectrum): the energy spectrum. H = a†a + ½ = diag(n+½), Hermitian, with the
-- Fock states as energy eigenstates (H·eₙ = (n+½)·eₙ). The energy Eₙ = n+½ is CUTOFF-INDEPENDENT
-- (oscEnergy has no N), so every finite-energy prediction below the ceiling — zero-point ½, uniform
-- gap 1, each level — is recovered exactly by the truncation. Foundational triple; Cat-1.
/-- info: 'CSD.CV.hamiltonian_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.hamiltonian_isHermitian

/-- info: 'CSD.CV.hamiltonian_mulVec_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.hamiltonian_mulVec_single

/-- info: 'CSD.CV.oscEnergy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.oscEnergy_gap

/-- info: 'CSD.CV.hamiltonian_groundEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.CV.hamiltonian_groundEnergy

-- TH1 (thermodynamics track): canonical typicality -- thermal equilibrium from
-- Fubini-Study volume. The FS first moment E[|psi><psi|] = (1/N) I (a genuine
-- twirl/Schur integral via FS U(N)-invariance, sign-flip + permutation
-- unitaries), and the average reduced state E[Tr_E |psi><psi|] = (1/d_S) I_S
-- (canonical typicality IN EXPECTATION, generalising maxEntangled_marginal_uniform).
-- Exponential concentration/Levy (the typical-state upgrade) is the NAMED
-- residual, not proved; the POLYNOMIAL (Chebyshev) tier is proved (Q24, below).
-- Foundational-triple; Gleason-free.
/-- info: 'CSD.Thermo.fs_first_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.fs_first_moment

/-- info: 'CSD.Thermo.canonical_typicality_expectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.canonical_typicality_expectation

-- Q24 (2026-08-21, specs/th1-concentration-scoping.md): the Chebyshev tier.
-- Fubini-Study second moments by pure twirl algebra -- a two-coordinate
-- Hadamard rotation plus the sign-flip and quarter-phase kills give
-- E[x_i^2] = 2*E[x_i x_j] per pair; with the integrated normalisation this
-- pins E[x_i^2] = 2/(N(N+1)), E[x_i x_j] = 1/(N(N+1)) (the Dirichlet values,
-- no simplex integrals). Downstream: exact second moment of any diagonal
-- statistic and polynomial-rate canonical typicality via Chebyshev
-- (meas_ge_le_variance_div_sq). The exponential (Levy/isoperimetry) tier
-- stays the recorded residual (MATHLIB-GAPS.md).
/-- info: 'CSD.Thermo.fs_x_sq_eq_two_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.fs_x_sq_eq_two_cross

/-- info: 'CSD.Thermo.fs_x_sq_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.fs_x_sq_moment

/-- info: 'CSD.Thermo.fs_x_cross_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.fs_x_cross_moment

/-- info: 'CSD.Thermo.fs_linear_sq_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.fs_linear_sq_moment

/-- info: 'CSD.Thermo.fs_chebyshev_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.fs_chebyshev_concentration

-- E3, THE EQUILIBRATION-ARC SPIKE (2026-08-22, Thermo/SectorRestriction.lean,
-- specs/equilibration-arc-plan.md). Run first because it was the item most likely to sink the
-- arc. VERDICT: the naive statement is FALSE, and these theorems record why.
-- projectiveLaw_restrict_saturated -- the POSITIVE half: a fibre-saturated constraint surface
-- (S = pi^-1 B, constraining only the base) pushes forward to the restricted Fubini-Study
-- measure. The honest generalisation of the unrestricted c = 1; it needs saturation because
-- the proof is a product computation.
-- ★★ projectiveLaw_restrict_sector_eq_zero -- the NO-GO: for a proper spectral sector the
-- restriction is the ZERO measure. Not a normalisation failure -- the constraint set is
-- Fubini-Study-NULL, so there is nothing to condition on. A microcanonical statement must
-- therefore either use positive-measure energy windows (whose conditioned law is NOT mu_FS on
-- any P(H_R)) or treat the sector as its own arena (making the mu_L relation a POSIT).
/-- info: 'CSD.Thermo.projectiveLaw_restrict_saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.projectiveLaw_restrict_saturated

/-- info: 'CSD.Thermo.projectiveLaw_restrict_sector_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.projectiveLaw_restrict_sector_eq_zero

/-- info: 'CSD.Thermo.kMuL_sector_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.kMuL_sector_eq_zero

-- E1, COMPLETE (2026-08-22/23, Thermo/ReducedSecondMoment.lean): the reduced state's moments.
-- H-TENSOR discipline: the bipartition is an EXPLICIT argument e : Fin N = Fin dA x Fin dB in
-- every signature, never inferred from a tensor API -- a silently chosen factorisation would
-- be a structural posit doing load-bearing work (a second D1).
-- blockPop = the subsystem populations, a LINEAR statistic in the moment map
-- (blockPop_eq_linear), so Q24's linear moments apply verbatim:
--   fs_blockPop_mean : E[(rho_A)_aa] = d_B/N  (= 1/d_A)
--   fs_blockPop_sq   : E[(rho_A)_aa^2] = (d_B^2 + d_B)/(N(N+1))
-- ★ fs_redOff_cross_vanish -- the novel ingredient: the genuinely four-index expectations
-- vanish, because a coordinate occurring an odd number of times is killed by the sign flip
-- (signFlip_smul_rayDensity_ne is its companion: a flip touching neither index does nothing).
-- Still NOT proved here (and not asserted): the trace-norm form, which needs the matrix-norm
-- API rather than moments, and the identification of these entries with Matrix.traceRight of
-- the projector, which is index bookkeeping in a different vocabulary.
/-- info: 'CSD.Thermo.fs_blockPop_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.fs_blockPop_mean

/-- info: 'CSD.Thermo.fs_blockPop_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.fs_blockPop_sq

/-- info: 'CSD.Thermo.signFlip_smul_rayDensity_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.signFlip_smul_rayDensity_ne

/-- info: 'CSD.Thermo.fs_redOff_cross_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.fs_redOff_cross_vanish

-- ★★ fs_redOff_normSq (2026-08-23): E|(rho_A)_{a a'}|^2 = d_B/(N(N+1)) for a /= a'. Expanding
-- the modulus of the sum into real and imaginary parts, the b = b' terms are the landed cross
-- moment E[x_i x_j] and the b /= b' terms vanish by fs_redOff_cross_vanish.
/-- info: 'CSD.Thermo.fs_redOff_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.fs_redOff_normSq

-- ★★ THE HILBERT-SCHMIDT ASSEMBLY (2026-08-23) -- E1's target, previously the named remainder.
-- fs_hsDeviationNormSq : E||rho_A - I_A/d_A||_2^2 = (d_A + d_B)/(N+1) - 1/d_A, the Lubkin-Page
-- purity average. The d_A diagonal entries contribute fs_hsDeviation_diag_sq (where the mean
-- population is EXACTLY 1/d_A, so the cross term collapses against the constant) and the
-- d_A(d_A - 1) off-diagonal entries contribute fs_hsDeviation_off_sq. The cardinality identity
-- N = d_A d_B is read off the bipartition e itself (card_eq_mul_of_tensorEquiv), not assumed --
-- H-TENSOR again: what the equivalence carries, its arithmetic carries too.
-- fs_hsDeviation_typicality is the usable form: MARKOV on that second moment (not Chebyshev --
-- the functional is quadratic; Chebyshev applies to the linear populations individually).
/-- info: 'CSD.Thermo.fs_hsDeviation_diag_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.fs_hsDeviation_diag_sq

/-- info: 'CSD.Thermo.fs_hsDeviation_off_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.fs_hsDeviation_off_sq

/-- info: 'CSD.Thermo.fs_hsDeviationNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.fs_hsDeviationNormSq

/-- info: 'CSD.Thermo.fs_hsDeviation_typicality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.fs_hsDeviation_typicality

-- E4 (2026-08-23, Thermo/Equilibration.lean): equilibration as a CONDITIONAL theorem, the arc
-- instantiation of Mathlib/Dynamics/CorrelationDecay.lean on E1's observables.
-- BOTH theorems are conditionals and the antecedent is the content: IF the flow preserves mu_FS
-- AND its correlations for that observable decay with a summable envelope, THEN the time averages
-- converge in L^2 to the Fubini-Study average. NEITHER hypothesis is proved or exhibited for any
-- Sigma -- that is E5's job, and until a witness exists these are conditionals with an
-- unpopulated antecedent. The correlation hypothesis is taken at ONE LAG, the form a physical
-- estimate produces.
-- blockPop_timeAverage_tendsto  : time-averaged populations -> d_B/N = 1/d_A (fs_blockPop_mean).
-- hsDeviationNormSq_timeAverage_tendsto : E4 composed with E1 -- the time-averaged Hilbert-
-- Schmidt deviation -> the Lubkin-Page value (d_A+d_B)/(N+1) - 1/d_A (fs_hsDeviationNormSq).
-- Discrete time (a continuous flow enters by sampling); no Sigma-dynamics is built, so the D1
-- residue is untouched.
/-- info: 'CSD.Thermo.blockPop_timeAverage_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.blockPop_timeAverage_tendsto

/-- info: 'CSD.Thermo.hsDeviationNormSq_timeAverage_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.hsDeviationNormSq_timeAverage_tendsto

-- E5's sharpness check (2026-08-23, Thermo/Equilibration.lean): E4's antecedent is EMPTY for
-- periodic Sigma-flows whenever the subsystem is nontrivial (dA >= 2).  Q24 arithmetic against
-- the periodic no-go: a periodic map forces <x^2> = <x>^2, but fs_blockPop_sq and
-- fs_blockPop_mean give (d_B^2+d_B)/(N(N+1)) and d_B/N, which agree exactly when N = d_B, i.e.
-- d_A = 1 -- no subsystem at all.  A unitary on CP^{N-1} generates a relatively compact group, so
-- its correlations are almost periodic and cannot decay either; the finite-order case proved here
-- is the part of that available without a recurrence argument (the general version is argued in
-- the module docstring and in equilibration-arc-plan.md E5, and is NOT proved).
/-- info: 'CSD.Thermo.not_hasCorrelationDecay_blockPop_of_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.not_hasCorrelationDecay_blockPop_of_periodic

-- E6 COMPLETE (2026-08-23, Thermo/Equilibration.lean): the ALMOST-PERIODIC no-go in full.
-- not_hasCorrelationDecay_blockPop_of_unitary -- for d_A >= 2 and ANY unitary U, E4's antecedent
-- is FALSE along p |-> U . p, for every summable envelope.  No periodicity hypothesis.
-- Three proved ingredients: (i) exists_le_pow_mem_of_compactSpace (powers of U recur in the
-- compact group Matrix.unitaryGroup), (ii) the UNIFORM transfer abs_corr_smul_sub_le, and
-- (iii) integral_mul_self_eq_of_recurrent (decay reduces to recurrence).  blockPop_variance_ne
-- supplies the Q24 contradiction and is shared with the periodic version.
-- WHY UNIFORM rather than dominated convergence: FirstCountableTopology does NOT synthesize for
-- Matrix.unitaryGroup, so continuous_of_dominated is unavailable.  The estimate
-- |blockPop (V.p) a - blockPop p a| <= 2 * matDev V holds UNIFORMLY IN THE STATE, with matDev the
-- ENTRYWISE l^1 deviation of V from 1 -- l^1 rather than l^2 so the proof is a triangle
-- inequality plus coord_norm_le, with no Cauchy-Schwarz and no square roots.
-- norm_toEuclideanLin_unitary is the general isometry statement behind CanonicalTypicality's
-- per-gate signFlip_normSq / perm_normSq / hadamard_normSq.
-- READ AS A LIMITATION, NOT A REFUTATION: E4's machinery is sound; its antecedent is simply not
-- populated by finite-dimensional unitary Sigma-dynamics, so equilibration there rests on the
-- TYPICALITY results (E1/E2), not on mixing.
/-- info: 'CSD.Thermo.blockPop_variance_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.blockPop_variance_ne

/-- info: 'CSD.Thermo.abs_blockPop_smul_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.abs_blockPop_smul_sub_le

/-- info: 'CSD.Thermo.abs_corr_smul_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.abs_corr_smul_sub_le

/-- info: 'CSD.Thermo.not_hasCorrelationDecay_blockPop_of_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.not_hasCorrelationDecay_blockPop_of_unitary

-- W1 COMPLETED (2026-08-24, Mathlib/Dynamics/CompactGroupNoMixing.lean + LF4/KahlerFlowNoMixing.lean).
-- q12-fibre-mechanism-scoping.md's W1 says NO flow the corpus defines can supply E4's mixing
-- hypothesis.  It was HALF A THEOREM: the unitary base action was proved (above), the T^2 fibre
-- shift kFlow was asserted by analogy ("the identical argument applies"), and only
-- kProjectedFlow = id was covered (by the periodic case).  Both halves are now theorems.
-- ★★ not_hasCorrelationDecay_of_compactGroup is the GENERAL form, extracted from the unitary
-- proof: for a flow Psi U with U in a COMPACT GROUP, no observable of nonzero variance has a
-- summable decay envelope, given only that V |-> int f(x) f(Psi V x) is continuous at 1.
-- W1 is therefore no longer an enumeration of the three flows the corpus happens to have today --
-- it is a structural statement that covers any compact-group flow added later.
-- ★ Stated with a bare Psi and hpow : (Psi U)^[n] = Psi (U^n), NOT a MulAction, because the two
-- consumers are a multiplicative group action and an ADDITIVE torus shift; to_additive then lets
-- one proof serve both.  exists_le_pow_mem_of_compactSpace gained @[to_additive] for the same
-- reason (twin: exists_le_nsmul_mem_of_compactSpace).
-- not_hasCorrelationDecay_blockPop_of_unitary was REFACTORED to be a corollary rather than a
-- parallel proof (CONVENTIONS §8.3b), which is what gives the general lemma its second consumer.
-- ★ The kFlow half was cheap because the EXACT correlation is never needed: shifting the fibre
-- replaces the character e(x) by e(v)e(x), so the observable moves by Re((e(v)-1)e(x)) and the
-- correlation by at most ||e(v)-1|| -- a continuous modulus vanishing at 0, which is all
-- continuousAt_correlation_of_abs_sub_le_add asks for.  Every Fubini argument is dodged; only the
-- VARIANCE needs the product structure, via Measure.map_fst_prod/map_snd_prod.
-- fibreObs reuses MeasureTheory.circObs, built as E5's mixing WITNESS for the doubling map; here
-- the same function certifies that the fibre flow CANNOT mix.  The difference is entirely the map.
-- ⚠️ A LIMITATION ON THE ROUTE, NOT ON CSD.  Mixing systems exist (circ_hasCorrelationDecay) and
-- are exactly the ones that are not compact-group translations.  What is ruled out is deriving the
-- race from ASYMPTOTIC mixing of any dynamics the corpus currently has.  Q12-d route 2
-- (HasCorrelationDecayUpTo, finite horizon) is untouched and remains the recommended escape.
/-- info: 'MeasureTheory.not_hasCorrelationDecay_of_compactGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureTheory.not_hasCorrelationDecay_of_compactGroup

/-- info: 'MeasureTheory.not_hasCorrelationDecay_of_compactAddGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureTheory.not_hasCorrelationDecay_of_compactAddGroup

/-- info: 'CSD.LF4.not_hasCorrelationDecay_kFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.LF4.not_hasCorrelationDecay_kFlow

-- Q12-d ROUTE 2 CLOSED FOR kFlow (2026-08-24, LF4/KahlerFlowFiniteHorizon.lean).
-- W1 kills the ASYMPTOTIC mixing hypothesis; the scoping doc's recommended escape is route 2 --
-- weaken it to FINITE-HORIZON decorrelation (HasCorrelationDecayUpTo), on the physical grounds
-- that a real environment decorrelates on a timescale, and that a unitary flow on a large space
-- can wander a long time before it recurs.  ★★ exists_lag_le_envelope says the corpus's own fibre
-- flow does NOT get that room.
-- The mechanism is QUANTITATIVE RECURRENCE.  Dirichlet's approximation theorem
-- (AddCircle.exists_norm_nsmul_le, Mathlib) returns j*sh to within 1/(n+1) of the identity at some
-- lag j <= n, for EVERY shift.  So the correlation is back near its lag-zero value 1/2 at a lag
-- bounded by a number depending only on how close you want to get.
-- ★ WHAT IS UNIFORM IS THE POINT: the lag bound n depends on delta ALONE -- not on the shift sh,
-- not on the base point p0, and NOT ON THE HORIZON T.  Route 2's picture is "a big system wanders
-- before coming back"; a torus shift has no such room, and the bound is blind to every parameter
-- one might hope to tune.  Enlarging T buys nothing because the return already happened inside it.
-- exists_lag_envelope_ge_quarter is the same statement with a number in it (envelope >= 1/4).
-- Non-vacuous: eps = 1 satisfies HasCorrelationDecayUpTo (|f| <= 1), so the hypothesis is
-- satisfiable and "eps j >= 1/2 - delta at some small lag" is a real constraint, not an empty one.
-- ⚠️ SCOPE.  This is about kFlow, NOT about finite-horizon decorrelation in general: route 2's
-- engine (blockPop_timeAverage_le_of_finiteHorizon) is untouched and still correct -- what is ruled
-- out is INSTANTIATING its antecedent on the Kahler fibre shift.  Nothing here says CSD cannot have
-- a de-isolation flow with finite-horizon decorrelation; it says no flow currently in the corpus is
-- one.  With W1 that leaves Q12-d with NO route the corpus's present Sigma-vocabulary can supply.
/-- info: 'CSD.LF4.exists_lag_le_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.LF4.exists_lag_le_envelope

/-- info: 'CSD.LF4.exists_lag_envelope_ge_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.LF4.exists_lag_envelope_ge_quarter

-- Q12-d BRICK (i) (2026-08-24, LF4/KahlerFibreMixing.lean): the fibre torus DOES admit a mixing
-- map.  W1 plus the finite-horizon result are easy to misread as "Sigma cannot mix"; that reading
-- is WRONG, and this is the counterexample on the corpus's OWN fibre.
-- ★★ torusDouble_hasCorrelationDecay: the doubling endomorphism y |-> 2y of KTorus has circEnv as
-- an envelope -- 1 at lag zero, 0 at EVERY other lag.  Not merely decay: exact decorrelation.
-- ★ WHY IT ESCAPES W1, precisely: not_hasCorrelationDecay_of_compactGroup rules out flows whose
-- iterates are POWERS OF AN ELEMENT OF A COMPACT GROUP.  kFlow is one (translations are T^2 acting
-- on itself).  torusDouble is an ENDOMORPHISM; its iterates are y |-> 2^n y, powers in the
-- multiplicative monoid of naturals -- discrete and NON-compact.  No compact group, no recurrence.
-- So W1 constrains the CHOICE OF MAP, not the ontic space.  Sigma is unchanged: KTorus is the
-- fibre the Kahler instance already has.  Same fibre and same observable as
-- not_hasCorrelationDecay_kFlow, opposite verdicts.
-- The proof is free: torusObs reads only the first angle and torusDouble acts coordinatewise, so
-- every correlation collapses to the 1-D integral and E5's circ_hasCorrelationDecay answers it;
-- the second factor integrates out via Measure.map_fst_prod.  Nothing about doubling is re-proved.
-- torusObs_variance_ne is the non-triviality check (the observable is not a.e. constant), so this
-- is a genuine witness and not the degenerate case integral_mul_self_eq_of_recurrent forces.
-- ⚠️ THREE THINGS THIS DOES NOT SETTLE.  (1) It does NOT replace kFlow: kFlow is the PHASE
-- translation (free evolution) and it is correct that a phase translates; torusDouble is a
-- candidate for the DE-ISOLATION map, which Q12-d asks for and the corpus otherwise lacks.
-- (2) torusDouble is NOT INVERTIBLE -- a symplectic/Hamiltonian Sigma-flow would be, so this
-- witnesses that the MIXING half of Q12-d is satisfiable on T^2, not yet a physically admissible
-- de-isolation dynamics.  ★ DISCHARGED 2026-09-01 by Mathlib/Dynamics/CatMapWitness.lean:
-- cat_hasCorrelationDecay gives the same envelope for Arnold's cat map, which IS a bijection
-- (bijective_cat).  ⚠️ Two claims in the sentence this replaces were WRONG.  (a) "the extra cost
-- is Haar-invariance of a toral automorphism, which Mathlib does not provide" (MATHLIB-ABSENT(AddCircle.map_toralAutomorphism_volume)): Mathlib provides
-- it -- AddMonoidHom.measurePreserving, the to_additive twin of MonoidHom.measurePreserving,
-- takes continuity + surjectivity + equal total mass, and measurePreserving_cat is three lines.
-- (b) "the character argument has the same shape": the doubling witness contains NO character
-- argument -- it is a translation/sign-flip that relies on the map KILLING a torsion point, which
-- a bijection cannot do (A^t rho = 0 => rho = 0).  The cat-map witness therefore uses genuine
-- character orthogonality, the thing CorrelationDecayWitness's own header says it avoided.
-- (3) ⚠️ MIXING IS NOT THE RACE.  Q12-d still needs first-passage times EXPONENTIAL AT MOMENT-MAP
-- RATES.  That link (hitting times of small sets in mixing systems are asymptotically exponential,
-- Galves-Schmitt/Abadi) is rated research-grade and not upstream in W2.  THAT, not Sigma's
-- vocabulary, is what actually blocks Q12-d.
/-- info: 'CSD.LF4.torusDouble_hasCorrelationDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.LF4.torusDouble_hasCorrelationDecay

-- ★★ THE INVERTIBLE WITNESS (CatMapWitness.lean, 2026-09-01).  Arnold's cat map (x,y) |-> (2x+y,
-- x+y) on T^2: a bijection (det = 1), Haar-preserving, with vanishing correlations at every
-- nonzero lag for the observable Re e^{2pi i x}.  Route: characters transport by the TRANSPOSE
-- catZ, a nontrivial character integrates to zero (translate to where it is -1), and the orbit
-- catZ^[u] (1,0) has both coordinates >= 1 for u >= 1 -- a two-line omega induction on the
-- Fibonacci-positive recursion, so no eigenvalue theory for the concrete matrix.
-- ⚠️ Scope: one observable, not Ergodic and not mixing-in-general (that needs decay for EVERY
-- character plus L^2-density on T^2; Mathlib's torus ergodicity is 1-D and it defines no mixing).
-- ⚠️ Unblocks no live frontier item: Q12-d's mixing formulation was retired 2026-08-24.  What it
-- settles is caveat (2) above -- the obstruction was the choice of map, not the ontic space.
/-- info: 'MeasureTheory.bijective_cat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureTheory.bijective_cat

/-- info: 'MeasureTheory.measurePreserving_cat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureTheory.measurePreserving_cat

/-- info: 'MeasureTheory.integral_chi_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureTheory.integral_chi_eq_zero

/-- info: 'MeasureTheory.integral_catObs_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureTheory.integral_catObs_pair

/-- info: 'MeasureTheory.cat_hasCorrelationDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureTheory.cat_hasCorrelationDecay

/-- info: 'MeasureTheory.cat_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureTheory.cat_nontrivial

/-- info: 'CSD.LF4.torusObs_variance_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.LF4.torusObs_variance_ne

-- KAC'S FORMULA (2026-08-24, Mathlib/Dynamics/Kac.lean): the mean return time is 1/measure.
-- Mathlib has Poincare recurrence and ergodicity but NOT this, and no return times at all.
-- tsum_measure_lt_returnTime: for an ergodic measure-preserving map of a probability space and any
-- A of positive measure, sum_n mu {x in A : n < n_A x} = 1.  That sum is the expectation of the
-- first return time over A, so conditioned on starting in A the mean return time is exactly 1/mu A.
-- ★ THE PROOF AVOIDS THE TOWER.  The textbook argument builds the Kakutani skyscraper and needs the
-- pieces f^k(A_n) disjoint and exhausting -- the awkward part to formalise.  This telescopes
-- instead, using no IMAGES at all, only preimages, where measure preservation applies directly:
-- f^-1(notYet n) splits into (A cap f^-1 notYet n) and notYet (n+1), and measure preservation turns
-- its measure back into mu(notYet n).  Ergodicity kills the tail via Poincare recurrence plus
-- PreErgodic.ae_empty_or_univ on the strictly-invariant "meets A infinitely often" set.
-- ⚠️ returnTime is ENat-VALUED AND THAT IS NOT COSMETIC: with a natural-number junk value the
-- bridge lemma is FALSE -- a point that never returns would have n_A = 0, so n < n_A fails, while
-- it does belong to every notYet n.  The two sides disagree exactly on the never-returning set.
-- That set is null here, but the identity is wanted POINTWISE, so top is the honest value.
-- ★ WHY IT IS THE RIGHT PIECE: Kac is REGIME-CORRECT for the record layer.  It holds for ANY set of
-- positive measure, with no rarity hypothesis -- unlike the hitting-time limit theorems
-- (Galves-Schmitt/Abadi) which need mu A -> 0 and therefore CANNOT be instantiated on a Born
-- partition, whose cells have measures summing to one.
-- ⚠️ IT GIVES THE RATES, NOT THE LAW.  Mean return time to a cell of Born weight b_i is 1/b_i,
-- derived from the dynamics rather than posited.  The EXPONENTIAL LAW does not follow, and by
-- Q12-c2 exact Born needs an exactly exponential law.  See the Q12-d row for the recommendation.
-- kac_doubling is the non-vacuity check: the hypotheses are satisfiable, and satisfied by the very
-- map brick (i) exhibits (AddCircle.ergodic_nsmul at n = 2).
/-- info: 'MeasureTheory.tsum_measure_lt_returnTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureTheory.tsum_measure_lt_returnTime

/-- info: 'MeasureTheory.tsum_measure_lt_returnTime_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureTheory.tsum_measure_lt_returnTime_div

/-- info: 'CSD.LF4.kac_doubling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.LF4.kac_doubling

-- Q12-d route 2 (2026-08-23, Thermo/Equilibration.lean): the statement E6 does NOT block.
-- blockPop_timeAverage_le_of_finiteHorizon -- if the population's correlations are within eps on
-- lags BELOW T, the time average at horizon T sits within (2/T) sum_{u<T} eps u of the
-- maximally-mixed value.  No summability, no limit, and therefore no conflict with E6.
-- E4's conclusion is NOT lost for finite-dimensional unitary dynamics; its ASYMPTOTIC FORM is.
-- ⚠️ Still conditional and still not exhibited for any Sigma-flow.  Q12-d as originally scoped
-- (derive the race from a MIXING flow) remains blocked -- see q12-fibre-mechanism-scoping.md W1.
-- The MIXING route stayed blocked; the successor question was later executed by a different route
-- (constructed shear coupling, 2026-08-27, RecordLayer/ShearDeIsolation.lean, pinned in the
-- SigmaLayer part) -- so "blocked" here scopes the mixing derivation, not the whole question.
/-- info: 'CSD.Thermo.blockPop_timeAverage_le_of_finiteHorizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.blockPop_timeAverage_le_of_finiteHorizon

-- E2 (2026-08-23, Thermo/EnergyWindow.lean), RE-SCOPED BY E3's VERDICT. The original "E1 on
-- the unit sphere of a spectral sector" is refuted (an exact sector is Fubini-Study-NULL,
-- SectorRestriction.lean), so the surviving route is a POSITIVE-MEASURE ENERGY WINDOW.
-- For a diagonal Hamiltonian the energy expectation is the LINEAR statistic sum lam_k x_k, so
-- Q24's moments and Chebyshev bound control the window directly.
-- ★★ energyWindow_ne_zero -- the window provably carries weight once it is wider than the
-- fluctuation scale (Var/eps^2 < 1). This is exactly the hypothesis E3 made load-bearing, and
-- it is QUANTITATIVE rather than assumed.
-- ★★ micro_redOff_cross_vanish + map_signFlip_microMeasure -- THE STRUCTURAL FINDING:
-- conditioning breaks U(N) invariance, but NOT uniformly. A sign flip fixes every moment
-- coordinate, hence fixes the energy, hence preserves the window -- so the sign-flip half of
-- the twirl toolkit survives conditioning and the four-index vanishing still holds. The
-- permutations and the Hadamard rotation move coordinates and change the energy, so the moment
-- VALUES do not transfer; conditional moments are a microcanonical density-of-states problem
-- and are NOT attempted.
/-- info: 'CSD.Thermo.energyWindow_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.energyWindow_ne_zero

/-- info: 'CSD.Thermo.map_signFlip_microMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.map_signFlip_microMeasure

/-- info: 'CSD.Thermo.micro_redOff_cross_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.micro_redOff_cross_vanish

-- TH2: the second law as coarse-grained entropy monotonicity. Pinching
-- (dephasing to the pointer-basis diagonal) never decreases the von Neumann
-- entropy -- S(rho) <= S(pinch rho) -- via Klein's inequality against the
-- diagonal and the cross-term identity Tr(rho log(pinch rho)) = -S(pinch rho).
-- The fine-grained unitary step conserves entropy (vonNeumannEntropy_conj_unitary);
-- the coarse-graining step produces it: the H-theorem form of the second law.
-- Honest scope: strict-positivity (Klein support) hypothesis; a specific
-- coarse-graining, not a universal second law; the pure-state instance is
-- LF6-B.3. Foundational-triple.
/-- info: 'CSD.Thermo.vonNeumannEntropy_le_pinching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.vonNeumannEntropy_le_pinching

/-- info: 'CSD.Thermo.entropy_reversible_then_coarsegrain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.entropy_reversible_then_coarsegrain

/-- info: 'CSD.Thermo.entropy_production_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.entropy_production_nonneg

-- TH3: temperature, free energy, and the Gibbs variational principle. The Gibbs
-- state ρ_β = exp(-βH)/Z (built via the Hermitian functional calculus) minimises
-- the free energy F(ρ) = Re Tr(ρH) - T·S(ρ) among all density operators, with
-- minimum F(ρ_β) = -T log Z. Proof: β(F(ρ) - F(ρ_β)) = D(ρ ‖ ρ_β) ≥ 0 by Klein,
-- using the crux log(ρ_β) = -βH - (log Z)·1 (cfc_eq_conj_diagonal on the
-- H-eigenbasis). Foundational-triple; the variational characterisation of
-- thermal equilibrium. Requires [Nonempty n].
/-- info: 'CSD.Thermo.cfc_log_gibbsState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.cfc_log_gibbsState

/-- info: 'CSD.Thermo.gibbsState_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.gibbsState_posDef

/-- info: 'CSD.Thermo.gibbsState_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.gibbsState_trace

/-- info: 'CSD.Thermo.gibbs_free_energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.gibbs_free_energy_eq

/-- info: 'CSD.Thermo.gibbs_free_energy_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.gibbs_free_energy_min

-- TH4: Landauer's principle (Reeb-Wolf bound). A system coupled by a global
-- unitary to a bath in the Gibbs state obeys β·ΔQ ≥ S(ρ_S) − S(ρ_S') -- the
-- entropy removed from the system is at most β times the heat dumped into the
-- bath. Chain: entropy conservation (conj_unitary + kronecker) + subadditivity
-- ⇒ S(ρ_S)−S(ρ_S') ≤ S(ρ_B')−S(τ_B); the bath Clausius inequality
-- (relEntropy_nonneg + the TH3 Gibbs log identity) bounds that by β·ΔQ. One-bit
-- corollary: erasing a maximally-mixed bit to a definite state costs
-- ΔQ ≥ T log 2 = kT ln 2. Foundational-triple.
/-- info: 'CSD.Thermo.bath_clausius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.bath_clausius

/-- info: 'CSD.Thermo.landauer_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.landauer_bound

/-- info: 'CSD.Thermo.landauer_one_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.landauer_one_bit

-- TH5a (2026-09-13), Thermo/Jarzynski.lean: the Jarzynski equality in two-point-measurement
-- form. A closed system starts in the Gibbs state of H_0, the energy is read (Born weight = Gibbs
-- weight, gibbsWeight_eq_re_born), a unitary U drives it while the Hamiltonian becomes H_1, the
-- energy is read again; the work is the difference of the two readings. The exponential average
-- of the work is Z_1/Z_0 = exp(-beta Delta F) (jarzynski, jarzynski_freeEnergy): the Gibbs factor
-- cancels inside exp(-beta W) and the transition matrix |<e_1 j, U e_0 i>|^2 is doubly stochastic
-- (unitarity in both orders). Jensen on convexOn_exp gives the second law of the driven process,
-- Delta F <= <W> (mean_work_ge_freeEnergy_sub). Foundational-triple.
/-- info: 'CSD.Thermo.sum_norm_sq_col_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.sum_norm_sq_col_eq_one

/-- info: 'CSD.Thermo.sum_norm_sq_row_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.sum_norm_sq_row_eq_one

/-- info: 'CSD.Thermo.tpmUnitary_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.tpmUnitary_apply

/-- info: 'CSD.Thermo.tpmTransition_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.tpmTransition_eq

/-- info: 'CSD.Thermo.sum_tpmTransition_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.sum_tpmTransition_left

/-- info: 'CSD.Thermo.sum_tpmTransition_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.sum_tpmTransition_right

/-- info: 'CSD.Thermo.sum_gibbsWeight_eigenvalues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.sum_gibbsWeight_eigenvalues

/-- info: 'CSD.Thermo.gibbsState_mulVec_eigenvectorBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.gibbsState_mulVec_eigenvectorBasis

/-- info: 'CSD.Thermo.gibbsWeight_eq_re_born' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.gibbsWeight_eq_re_born

/-- info: 'CSD.Thermo.sum_tpmLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.sum_tpmLaw

/-- info: 'CSD.Thermo.jarzynski' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.jarzynski

/-- info: 'CSD.Thermo.jarzynski_freeEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.jarzynski_freeEnergy

/-- info: 'CSD.Thermo.mean_work_ge_freeEnergy_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.mean_work_ge_freeEnergy_sub

-- TH5b (2026-09-13), Thermo/Crooks.lean: the Crooks fluctuation theorem. The reverse protocol
-- (Gibbs state of H_1, drive by U^*, read in the eigenbasis of H_0) has the transposed transition
-- matrix (tpmTransition_star, microscopic reversibility) and minus the work; on every outcome
-- pair P_F(i,j) Z_0 = P_R(j,i) Z_1 exp(beta W) (crooks_pairwise), i.e. P_F = P_R exp(beta (W -
-- Delta F)) in TH3's free energies, with the ratio form on pairs of positive transition
-- probability. The work distribution workDist (a probability law on the finite set of work
-- values, sum_workDist) satisfies P_F(w) = P_R(-w) exp(beta (w - Delta F)) for every real w
-- (crooks, reindexing the pairs along Prod.swap); Jarzynski read on the histogram
-- (jarzynski_workDist). Foundational-triple.
/-- info: 'CSD.Thermo.tpmUnitary_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.tpmUnitary_star

/-- info: 'CSD.Thermo.tpmTransition_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.tpmTransition_star

/-- info: 'CSD.Thermo.tpmWork_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.tpmWork_symm

/-- info: 'CSD.Thermo.crooks_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.crooks_pairwise

/-- info: 'CSD.Thermo.crooks_pairwise_freeEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.crooks_pairwise_freeEnergy

/-- info: 'CSD.Thermo.crooks_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.crooks_ratio

/-- info: 'CSD.Thermo.workDist_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.workDist_nonneg

/-- info: 'CSD.Thermo.sum_workValues_workDist_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.sum_workValues_workDist_mul

/-- info: 'CSD.Thermo.sum_workDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.sum_workDist

/-- info: 'CSD.Thermo.crooks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.crooks

/-- info: 'CSD.Thermo.jarzynski_workDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.jarzynski_workDist

-- TH5c (2026-09-14), Thermo/ETH.lean: the eigenstate thermalisation hypothesis as a HYPOTHESIS
-- FIELD (SatisfiesETH: the diagonal elements <e_n, A e_n> are within eps of f(E_n)) and what
-- follows from it. ETH itself is random-matrix theory and is NOT proved (BACKLOG #21). Dephasing:
-- the Schrodinger unitary in the eigenbasis is the diagonal of phases (schrodingerUnitary_eq_conj,
-- via Matrix.exp_conj + exp_diagonal on the spectral theorem), its powers act on the
-- eigencoordinates by powers of the phases, so the sampled Heisenberg expectation is a
-- trigonometric polynomial (heisenbergObs_pow); a unit-modulus geometric sequence with ratio != 1
-- has Cesaro average -> 0 (tendsto_cesaro_geom, geom_sum_eq), a finite sum of them averages to
-- its ratio-one coefficients (tendsto_cesaro_trigPoly), hence ★★
-- tendsto_birkhoffAverage_heisenbergObs: under Nonresonant sampling the Birkhoff average
-- (Mathlib's birkhoffAverage, the same object as Equilibration.lean's) converges to the DIAGONAL
-- ENSEMBLE sum |c_n|^2 <e_n, A e_n>. No mixing anywhere -- Equilibration.lean proves unitary
-- dynamics cannot mix; dephasing is the mechanism. nonresonant_of_nondegenerate: a non-degenerate
-- spectrum with 0 < |tau (E_n - E_m)| < 2 pi is nonresonant (Complex.exp_eq_one_iff). Then ETH:
-- the diagonal ensemble is within eps of the |c_n|^2-average of f (weighted-average lemma with
-- the hypothesis only on NONZERO weights -- zero-weight eigencomponents may sit outside the
-- window), within eps + eta of f(E) on an energy window where f is eta-flat, and the
-- microcanonical average over the window is within eps + eta of f(E) too; ★★ eth_time_average:
-- the time average converges to a value within 2(eps + eta) of the microcanonical value.
-- Foundational-triple.
/-- info: 'CSD.Thermo.schrodingerUnitary_eq_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.schrodingerUnitary_eq_conj

/-- info: 'CSD.Thermo.schrodingerUnitary_pow_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.schrodingerUnitary_pow_mulVec

/-- info: 'CSD.Thermo.heisenbergObs_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.heisenbergObs_pow

/-- info: 'CSD.Thermo.tendsto_cesaro_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.tendsto_cesaro_geom

/-- info: 'CSD.Thermo.tendsto_cesaro_trigPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.tendsto_cesaro_trigPoly

/-- info: 'CSD.Thermo.tendsto_birkhoffAverage_heisenbergObs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.tendsto_birkhoffAverage_heisenbergObs

/-- info: 'CSD.Thermo.nonresonant_of_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.nonresonant_of_nondegenerate

/-- info: 'CSD.Thermo.abs_diagonalEnsemble_sub_le_of_eth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.abs_diagonalEnsemble_sub_le_of_eth

/-- info: 'CSD.Thermo.abs_diagonalEnsemble_sub_le_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.abs_diagonalEnsemble_sub_le_of_window

/-- info: 'CSD.Thermo.abs_microcanonicalDiag_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.abs_microcanonicalDiag_sub_le

/-- info: 'CSD.Thermo.eth_time_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.eth_time_average


-- W7 (2026-09-11), Thermo/SigmaSecondLaw.lean: TH2, data processing and TH4 instantiated on
-- preparations under Sigma-flows (W3 barycentre + W6 lifted-flow evolution). The de-isolation
-- channel IS the pointer-basis pinching (deisolationChannel_apply_eq_pinch); entropy is conserved
-- along the ontic flow and does not decrease under pinching the flowed state (the second law on
-- Sigma) nor under de-isolation (reduced flowed state = pinching); de-isolation cannot increase
-- the trace distance of two preparations; Landauer's bound for a product preparation whose bath
-- preparation has the Gibbs barycentre. Hypotheses inherited from TH2/TH4 (full support).
/-- info: 'CSD.Thermo.vonNeumannEntropy_congr_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.vonNeumannEntropy_congr_of_eq

/-- info: 'CSD.Thermo.deisolationChannel_apply_eq_pinch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.deisolationChannel_apply_eq_pinch

/-- info: 'CSD.Thermo.isProbabilityMeasure_projectiveLaw_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.isProbabilityMeasure_projectiveLaw_flow

/-- info: 'CSD.Thermo.vonNeumannEntropy_flow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.vonNeumannEntropy_flow_eq

/-- info: 'CSD.Thermo.vonNeumannEntropy_le_pinching_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.vonNeumannEntropy_le_pinching_flow

/-- info: 'CSD.Thermo.traceDist_traceRight_flow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.traceDist_traceRight_flow_le

/-- info: 'CSD.Thermo.vonNeumannEntropy_le_deisolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.vonNeumannEntropy_le_deisolation

/-- info: 'CSD.Thermo.barycenter_flow_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.barycenter_flow_prod

/-- info: 'CSD.Thermo.landauer_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CSD.Thermo.landauer_flow

-- OscillatorBorn (EFT Stage 0: the truncated CV mode as a record-layer measurement, 2026-07-25). The
-- oscillator Hamiltonian is diagonal → number basis = standard basis → the mode's number/energy
-- measurement IS the record-layer measurement. numberMeasurement_prob (= ‖⟨n|ψ⟩‖²),
-- numberMeasurement_frequency (Born = LLN over the unknown microstate, inherited), numberBornProb_embed
-- (cutoff-independence: raising the truncation N→M≥N leaves each level's Born prob unchanged). The
-- gate step toward the EFT direction (QM→CV→EFT); single mode at finite cutoff, continuum not taken.
/-- info: 'CSD.CV.numberMeasurement_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.numberMeasurement_prob

/-- info: 'CSD.CV.numberMeasurement_frequency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.numberMeasurement_frequency

/-- info: 'CSD.CV.numberBornProb_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.numberBornProb_embed

-- FieldModes (EFT Stage 1: a free scalar field at a cutoff as a product of modes, 2026-07-25). Field
-- Hilbert space = tensor product of K truncated modes, indexed by occupation configs Fin K → Fin N.
-- fieldHamiltonian_mulVec_single (free field = sum of oscillators, diagonal, eigenvalue ∑ oscEnergy),
-- fieldEnergy_cutoff_independent, sum_fieldBornProb_unit (config Born distribution), norm_sq_tprodState
-- (product state ‖⊗ψₖ‖²=∏‖ψₖ‖² — composite/tensor structure), and modeMarginal_tprod_unit (MODE-WISE
-- BORN: the marginal of a product state = the single-mode Born weight ‖ψ_{k₀} n‖²). Free field, cutoff.
/-- info: 'CSD.CV.fieldHamiltonian_mulVec_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.fieldHamiltonian_mulVec_single

/-- info: 'CSD.CV.norm_sq_tprodState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.norm_sq_tprodState

/-- info: 'CSD.CV.modeMarginal_tprod_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.modeMarginal_tprod_unit

-- Dispersion (EFT Stage 2a: relativistic dispersion ω(m,p) = √(p²+m²), 2026-07-27). The mode
-- frequencies that make the mode sum a RELATIVISTIC field: omega_sq_sub_sq is the MASS SHELL
-- ω²−p²=m² (the Lorentz-invariant content, and why m is called the mass); abs_le_omega (|p| ≤ ω —
-- excitations do not outrun the light cone); abs_mass_le_omega + omega_zero (the MASS GAP |m| ≤ ω,
-- attained at rest); omega_massless (ω = |p| exactly, the light cone); omega_le_newtonian (ω ≤ m +
-- p²/2m, the non-relativistic limit as a clean INEQUALITY, no asymptotics); omega_mono. The field:
-- relFieldHamiltonian_mulVec_single + _isHermitian (still DIAGONAL in the configuration basis, so
-- the OscillatorBorn record-layer account carries over verbatim — only the eigenvalues change),
-- relFieldEnergy_quantum (THE HEADLINE: one quantum in mode k₀ costs exactly ω(m, p k₀), so the
-- excitations ARE relativistic particles of mass m — the dispersion is about the particle content,
-- not a parameter choice), relFieldEnergy_vacuum (zero-point ½∑ω), relFieldEnergy_cutoff_independent.
/-- info: 'CSD.CV.omega_sq_sub_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.omega_sq_sub_sq

/-- info: 'CSD.CV.abs_le_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.abs_le_omega

/-- info: 'CSD.CV.abs_mass_le_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.abs_mass_le_omega

/-- info: 'CSD.CV.omega_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.omega_zero

/-- info: 'CSD.CV.omega_massless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.omega_massless

/-- info: 'CSD.CV.omega_le_newtonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.omega_le_newtonian

/-- info: 'CSD.CV.omega_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.omega_mono

/-- info: 'CSD.CV.relFieldHamiltonian_mulVec_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.relFieldHamiltonian_mulVec_single

/-- info: 'CSD.CV.relFieldHamiltonian_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.relFieldHamiltonian_isHermitian

/-- info: 'CSD.CV.relFieldEnergy_quantum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.relFieldEnergy_quantum

/-- info: 'CSD.CV.relFieldEnergy_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.relFieldEnergy_vacuum

/-- info: 'CSD.CV.relFieldEnergy_cutoff_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.relFieldEnergy_cutoff_independent

-- ModeLocality (EFT Stage 2b: commuting algebras of disjoint mode sets, 2026-07-27). The HAAG-
-- KASTLER kinematic locality axiom at the finite cutoff: commute_of_disjointSupport -- operators
-- supported on DISJOINT mode sets commute (A*B = B*A), so observables of disjoint regions are
-- jointly measurable and the record layer can assign them outcomes simultaneously. Proof = the
-- uniqueness of the intermediate configuration (one surviving term per product, equal in pairs by
-- the support conditions). NOT VACUOUS: modeOp_supportedOn exhibits SupportedOn {k₀} for every
-- single-mode matrix, and commute_modeOp is the concrete instance at distinct modes.
-- HONEST SCOPE (see the file's "does NOT claim" section): this is SUBSYSTEM locality, spatial only
-- under the position-space reading of the modes (CV/Position.lean). Continuum microcausality
-- [φ(x),φ(y)]=0 at spacelike separation is NOT proved and does NOT hold exactly at a finite cutoff;
-- it needs the continuum limit, deliberately deferred (CV/ApproxCCR.no_exact_finite_ccr).
/-- info: 'CSD.CV.commute_of_disjointSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.commute_of_disjointSupport

/-- info: 'CSD.CV.modeOp_supportedOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.modeOp_supportedOn

/-- info: 'CSD.CV.commute_modeOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.commute_modeOp

-- CV-5 free-field Floquet + CV-6 dynamical locality (2026-08-07). CV-5: the free field's
-- stroboscopic step is an explicit diagonal-phase unitary, and freeFieldU_eq_exp proves it
-- IS the matrix exponential exp(-(i tau) . H_field) -- "generated by the field Hamiltonian"
-- is a theorem, not a reading. CV-6: Heisenberg conjugation by the (mode-additive) free
-- evolution preserves SupportedOn, so the Haag-Kastler kinematic axiom is DYNAMICALLY
-- stable: disjointly supported observables still commute after ANY number of periods.
-- HONEST SCOPE: free (mode-diagonal) drive only; interacting-drive spreading is
-- BOUNDED by CV-8 (SupportSpreading: coupling-graph light cone + K=N=2 witness) and
-- PRICED by CV-9 (InteractionPrice: linear in the coupling).
/-- info: 'CSD.CV.freeFieldU_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.freeFieldU_eq_exp

/-- info: 'CSD.CV.heisenberg_freeFieldU_pow_supportedOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.heisenberg_freeFieldU_pow_supportedOn

/-- info: 'CSD.CV.commute_heisenberg_freeFieldU_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.commute_heisenberg_freeFieldU_pow

-- CV-7 interacting drive + CV-8 local algebras & the light cone (2026-08-07). CV-7: a
-- DIAGONAL (density-density) interaction commutes with H_free, so the interacting step is
-- EXACT (one phaseDiagU, no Trotter) and interactingU_eq_exp proves it IS
-- exp(-(i tau).(H_field + lam.V)). CV-8: SupportedOn S is a unital *-subalgebra
-- (SupportedOn.mul = the closure keystone); conjugation by a T-supported unitary spreads
-- at most onto S UNION T, disjoint couplings act TRIVIALLY, and the light cone: after n
-- interacting periods support sits in the coupling graph's n-ball (one edge per period);
-- observables outside each other's light cones still commute. NON-VACUOUS:
-- spreadKick_not_supportedOn -- at K=N=2 the pair kick moves modeOp 0 off the single-mode
-- algebra (evolved entries 1 vs -1), so the cone bounds a real phenomenon.
/-- info: 'CSD.CV.interactingU_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.interactingU_eq_exp

/-- info: 'CSD.CV.SupportedOn.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.SupportedOn.mul

/-- info: 'CSD.CV.heisenberg_graphInteractingU_pow_supportedOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.heisenberg_graphInteractingU_pow_supportedOn

/-- info: 'CSD.CV.commute_heisenberg_graphInteractingU_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.commute_heisenberg_graphInteractingU_pow

/-- info: 'CSD.CV.spreadKick_not_supportedOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.spreadKick_not_supportedOn

-- CV-9 small-coupling pricing (2026-08-07). The Duhamel engine (generalized to any finite
-- index) prices ANY Hermitian perturbation -- diagonal or hopping, no closed-form step
-- needed: ||exp(-(i tau).(H+lam V)) - freeFieldU|| <= |tau||lam| ||V||; the diagonal drive
-- specializes to |tau|(|lam| C) via l2_opNorm_diagonal_le; Heisenberg stability (C*-identity
-- ||U||=1 + submultiplicativity) then puts the interacting Heisenberg observable of an
-- S-supported A within 2|tau||lam|C||A|| of an S-SUPPORTED operator (the free-evolved one,
-- CV-6): LOCALITY VIOLATION IS PRICED LINEARLY IN THE COUPLING -- the CV rhyme of the
-- record half-life bound mu <= n.eps. Bounds are inequalities; attainment not claimed.
/-- info: 'CSD.CV.freeField_perturbed_exp_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.freeField_perturbed_exp_dist_le

/-- info: 'CSD.CV.interactingU_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.interactingU_dist_le

/-- info: 'CSD.CV.heisenberg_interactingU_near_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.heisenberg_interactingU_near_supported

-- CV-10 finite-cutoff power counting (2026-08-07). The honest EFT kernel: grade an
-- interaction by operator content and track the cutoff scaling of the CV-9 price.
-- Norm-growth bricks WITHOUT spectral asymptotics: ||a||^2 = ||a^dag a|| = ||N-hat|| <= N
-- (C*-identity + the diagonal bound), so ||Q|| <= sqrt(2N); embedding into the field is
-- norm-nonincreasing (l2_opNorm_modeOp_le: modeOp is block-diagonal over spectators).
-- The grade-m interaction Q_k^m then has price <= |tau||lam| sqrt(2N)^m (exponent = the
-- grade), and with the coupling renormalized as lam0/sqrt(2N)^m the price is <= |tau||lam0|
-- UNIFORM IN THE CUTOFF: relevant/irrelevant as a theorem about price-bound scaling.
-- HONEST SCOPE: upper bounds on the certified price only -- no lower bounds, no divergence
-- claim, no RG, nothing continuum (ApproxCCR.no_exact_finite_ccr stands).
/-- info: 'CSD.CV.Q_l2_opNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.Q_l2_opNorm_le

/-- info: 'CSD.CV.l2_opNorm_modeOp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.l2_opNorm_modeOp_le

/-- info: 'CSD.CV.gradedInteraction_price_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.gradedInteraction_price_le

/-- info: 'CSD.CV.gradedInteraction_renormalized_price_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.gradedInteraction_renormalized_price_le

-- SH diagnostics meet Stage 3 (2026-08-08, CV/ChaosBounds.lean). The OTOC LIGHT-CONE GATE:
-- for A supported on R and a static probe B on T, the out-of-time-order commutator is
-- EXACTLY zero at every period where the coupling graph's n-ball of R is still disjoint
-- from T -- scrambling provably cannot begin before A's cone reaches the probe (CV-8
-- re-expressed as the standard diagnostic; exact but one-directional, no growth claim).
-- The ECHO PRICE: Loschmidt decay between free and interacting drives <= 2n|tau||lam|C --
-- the third linear-pricing rhyme (records mu <= n.eps; locality 2|tau||lam|C||A||; echo).
-- Free-field SFF = explicit exponential sum (the integrable baseline).
/-- info: 'CSD.CV.otoc_graphInteractingU_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.otoc_graphInteractingU_eq_zero

/-- info: 'CSD.CV.one_sub_loschmidtEcho_interacting_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.one_sub_loschmidtEcho_interacting_le

/-- info: 'CSD.CV.sff_freeFieldU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.sff_freeFieldU

-- CV-11 non-diagonal light cone (2026-08-09, CV/LocalAlgebraClosed.lean). The local algebra
-- is packaged (Submodule/Subalgebra) and TOPOLOGICALLY CLOSED (finite-dim subspace), so
-- exp of a T-supported matrix is T-supported (partial sums in the algebra + closedness):
-- SupportedOn.exp. KickData.ofGenerator then admits ANY skew-Hermitian edge-supported
-- generator -- hopping terms included -- as a local kick, and the kicked drive's n-period
-- Heisenberg support is confined to the kickFold ball (in-period chaining recorded
-- honestly by the fold); observables with disjoint fold-balls still commute. HONEST
-- SCOPE: kicked drives; the full-exponential cone is Lieb-Robinson, the PROMOTED Stage-5
-- headline (eft-stage4-plan.md horizon note), gated on CV-11 + CV-12.
/-- info: 'CSD.CV.SupportedOn.exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.SupportedOn.exp

/-- info: 'CSD.CV.heisenberg_kickedStep_pow_supportedOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.heisenberg_kickedStep_pow_supportedOn

/-- info: 'CSD.CV.commute_heisenberg_kickedStep_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.commute_heisenberg_kickedStep_pow

-- CV-13 the finite free propagator (2026-08-09, CV/Propagator.lean). THE CHAIN'S FIRST
-- COMPUTED CORRELATION FUNCTION: <vac| Q_k(n) Q_l |vac> = (1/2) e^{-i n tau} delta_{kl}
-- -- diagonal in the mode index (free modes do not mix) and oscillating at the excitation
-- energy, so the dispersion appears as an OBSERVABLE TIME DEPENDENCE, not a spectrum
-- label. Route: one-quantum intermediate state (the only survivor from the vacuum),
-- phaseDiagU_pow for the n-period drive, the CV-6 Heisenberg entry formula for the phase
-- difference, and fieldEnergy_excCfg_sub = 1 for the spacing. norm_freeTwoPoint: modulus
-- period-independent (the free propagator does not decay). The interacting correction is
-- PRICED (twoPoint_interacting_dist_le, via CV-9's Duhamel bound + CV-12's unitary
-- telescoping + the entrywise bound). HONEST SCOPE: quadrature two-point function at a
-- finite cutoff, not a general Wightman function; the relativistic reading is the same
-- computation with relFieldHamiltonian (spacing 1 -> omega(m,p_l)), recorded residue.
/-- info: 'CSD.CV.freeTwoPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.freeTwoPoint_eq

/-- info: 'CSD.CV.norm_freeTwoPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.norm_freeTwoPoint

/-- info: 'CSD.CV.twoPoint_interacting_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.twoPoint_interacting_dist_le

-- CV-14 boost covariance of the mass shell (2026-08-09, CV/Boost.lean). The 1+1D boost
-- at rapidity chi is a genuine one-parameter GROUP (boostE_add/boostP_add: rapidities add,
-- via the cosh/sinh addition formulas), it preserves E^2 - p^2 (cosh^2 - sinh^2 = 1), and
-- therefore the boosted dispersion pair satisfies the SAME mass shell with the SAME mass:
-- boost_mass_shell. Sharp form boost_omega: the boosted energy IS omega at the boosted
-- momentum -- the dispersion relation is boost-covariant on the nose. boost_forward
-- (|p| <= omega + |sinh| <= cosh) keeps the forward shell: no physical mode is boosted to
-- negative energy. HONEST SCOPE: ONE-PARTICLE KINEMATIC covariance at the dispersion
-- level; NO boost action on the mode lattice is claimed (a finite mode lattice is not
-- boost-invariant -- standard cutoff honesty, stated in the module).
/-- info: 'CSD.CV.boost_mass_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.boost_mass_shell

/-- info: 'CSD.CV.boost_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.boost_omega

/-- info: 'CSD.CV.boostE_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.boostE_add

-- CV-15 the renormalization-trivial class (2026-08-09, CV/CutoffStability.lean). The
-- COMPLEMENT of CV-10: interactions defined by OCCUPATION NUMBERS through a cutoff-uniform
-- kernel g need no renormalization at all. embedCfg carries a cutoff-N configuration into
-- cutoff M >= N; both the free energy and the interaction are cutoff-independent there, so
-- interactingU_cutoff_independent: the two drives have EQUAL matrix elements between
-- corresponding configurations at the SAME coupling (diagonal equal, off-diagonal zero on
-- both sides) -- raising the cutoff does not move predictions on configurations that
-- already existed. And natDensityCoupling_price_uniform: the CV-9 price is |tau||lam|C
-- with C independent of N and K, versus CV-10's sqrt(2N)^m growth for quadrature-graded
-- interactions. RELEVANT/IRRELEVANT IS NOW A THEOREM ON BOTH SIDES. HONEST SCOPE: cutoff
-- STABILITY of this class on the shared low-energy sector, not a renormalization group;
-- matching for interactions that need it is CV-16 (gated); no continuum.
/-- info: 'CSD.CV.interactingU_cutoff_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.interactingU_cutoff_independent

/-- info: 'CSD.CV.natDensityCoupling_price_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.natDensityCoupling_price_uniform

-- CV-16 decimation between cutoffs (2026-08-09, CV/Decimation.lean). The GATED RG row,
-- resolved by running its feasibility pass first (the CV-10 discipline) -- and the pass
-- found the row's PLANNED statement unattainable. Positive half: compressCfg_interactingU
-- -- decimating the cutoff-M drive of an occupation-defined coupling gives EXACTLY the
-- cutoff-N drive of the same coupling, so for that class the RG map is the identity on
-- couplings (CV-15 in decimation language, matching as a matrix identity). NO-GO half:
-- compress_hopU_not_unitary / exists_unitary_compress_not_unitary -- a unitary at cutoff 3
-- decimates to diag(1,0) at cutoff 2, NOT unitary. The failure is LOSS OF NORM, not a
-- wrong parameter value, so no coupling redefinition repairs it: the effective low-cutoff
-- dynamics of a support-spreading drive is NECESSARILY NON-UNITARY. Consequence recorded
-- in the module: an honest RG statement must be about CHANNELS AND OBSERVABLES WITH AN
-- ERROR BUDGET (CP map + correlator agreement up to a bound), needing a leakage estimate
-- the corpus does not have -- research-grade, deferred, not attempted. NO flow, NO fixed
-- points, NO beta function claimed.
/-- info: 'CSD.CV.compressCfg_interactingU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.compressCfg_interactingU

/-- info: 'CSD.CV.exists_unitary_compress_not_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.exists_unitary_compress_not_unitary

-- CV-17/CV-18 the linear Lieb-Robinson bound (2026-08-09, CV/LiebRobinson.lean). Stage 5's
-- first two bricks, for a skew-Hermitian generator S = -iH so the propagators are unitary.
-- CV-17: hasDerivAt_heisenbergFlow -- the Heisenberg flow solves d/dt A(t) = [A(t), S].
-- The split (commutator_deriv_eq): writing S = S_X + T with S_X commuting with the probe B,
-- f(t) = [A(t), B] obeys f' = [f, S_X] + [[A(t), T], B]; the S_X term is a pure conjugation
-- carrying no growth, and the Jacobi cancellation A[S_X,B] - [S_X,B]A = 0 is what puts it
-- there. CV-18: conjugating that term away and applying the mean-value inequality (the
-- DuhamelBound pattern) gives ||[A(t),B]|| <= 4|t| ||T|| ||A|| ||B|| -- INFORMATION CANNOT
-- LEAVE A REGION INSTANTANEOUSLY, at a rate set by the coupling ACROSS THE CUT alone, not
-- by the total energy. On the field, CV-8's commute_of_disjointSupport supplies [A,B] = 0.
-- HONEST SCOPE: this is the LINEAR bound. The exponential form e^{-mu(d - v|t|)}, with a
-- velocity and a distance, needs the iteration over chains and the path count = CV-19,
-- gated research (eft-stage5-plan.md). Nothing here claims a velocity.
/-- info: 'CSD.CV.hasDerivAt_heisenbergFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.hasDerivAt_heisenbergFlow

/-- info: 'CSD.CV.commutator_deriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.commutator_deriv_eq

/-- info: 'CSD.CV.norm_commutator_heisenbergFlow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.norm_commutator_heisenbergFlow_le

/-- info: 'CSD.CV.norm_commutator_field_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.norm_commutator_field_le

-- CV-19 PARTIAL: the Gronwall (exponential-in-time) Lieb-Robinson bound (2026-08-09,
-- CV/LiebRobinson.lean). The gated row's feasibility pass found a concrete route to a
-- strictly stronger result than CV-18, so that much was taken: the Jacobi re-split
-- (leak_jacobi) turns the leakage term into (current commutator).T plus a source
-- proportional to [T,B], which is exactly Gronwall shape, and Mathlib's
-- norm_le_gronwallBound_of_norm_deriv_right_le closes it:
-- ||[A(t),B]|| <= gronwallBound 0 (2||T||) (2||A|| ||[T,B]||) t, i.e.
-- (||A|| ||[T,B]||/||T||)(e^{2||T||t} - 1). The prefactor ||[T,B]|| is the part of the
-- coupling that REACHES the probe, so a coupling commuting with B contributes exactly
-- nothing at any time (commutator_eq_zero_of_coupling_commutes) -- the seed of a light
-- cone. NOT PROVED, and the module says so: the spatial form e^{-mu(d - v|t|)}. No
-- velocity is defined, no lattice distance appears, and the chain iteration with its
-- path count is not attempted. That is the remaining CV-19 frontier.
/-- info: 'CSD.CV.norm_commutator_gronwall_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.norm_commutator_gronwall_le

/-- info: 'CSD.CV.commutator_eq_zero_of_coupling_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.commutator_eq_zero_of_coupling_commutes

/-- info: 'CSD.CV.norm_conj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.norm_conj_eq

-- CV-19 second pass: the combinatorial half of the SPATIAL cone (2026-08-09,
-- CV/LiebRobinson.lean). The Heisenberg flow is the exponential generating series of the
-- nested commutators ad_S^k(A). For a generator that is a sum of edge-supported terms,
-- adIter_supportedOn_graphBall shows those iterates stay inside the coupling graph's
-- k-ball: a term whose edge MISSES the current region commutes with the observable and
-- drops out (commute_of_disjointSupport), so k steps reach at most k edges. Hence
-- commutator_adIter_eq_zero: ad_S^k(A) commutes with B EXACTLY while the k-ball has not
-- reached B's region -- which is what makes a Lieb-Robinson series start at the graph
-- distance rather than at zero. STILL NOT PROVED, and the module says so: the spatial
-- form itself. It needs the analytic half (flow = sum_k (-t)^k/k! ad^k(A) plus a tail
-- estimate); no velocity is defined and no such series is claimed here.
/-- info: 'CSD.CV.adIter_supportedOn_graphBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.adIter_supportedOn_graphBall

/-- info: 'CSD.CV.commutator_adIter_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.commutator_adIter_eq_zero

-- CV-19 COMPLETED: the SPATIAL Lieb-Robinson bound (2026-08-09, CV/LiebRobinson.lean).
-- The two halves assembled. Analytic half: flowRemainder is the flow minus the first d
-- terms of its adjoint series, hasDerivAt_flowRemainder shows d/dt R_{k+1} = -ad_S(R_k)
-- (the Taylor terms differentiate into one another and cancel), and norm_flowRemainder_le
-- bounds ||R_k(t)|| <= (2||S|| |t|)^k ||A|| by induction with the mean-value inequality.
-- Combinatorial half: every discarded term commutes with B exactly, since k nested
-- commutators reach at most k graph edges. Hence norm_commutator_spatial_le:
-- ||[A(t),B]|| <= 2||A|| ||B|| (2||S|| |t|)^d for every d whose ball has not reached B.
-- For 2||S|| |t| < 1 this DECAYS GEOMETRICALLY IN THE GRAPH DISTANCE: propagation speed is
-- bounded by the coupling strength. HONEST SCOPE: the geometric form, not the textbook
-- factorial form (2||S|| |t|)^d/d! -- recovering that means replacing the mean-value step
-- by an integral estimate, recorded as the remaining strengthening. No velocity constant
-- is extracted or claimed optimal.
/-- info: 'CSD.CV.norm_flowRemainder_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.norm_flowRemainder_le

/-- info: 'CSD.CV.hasDerivAt_flowRemainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.hasDerivAt_flowRemainder

/-- info: 'CSD.CV.norm_commutator_spatial_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.norm_commutator_spatial_le

-- The factorial strengthening (2026-08-09, CV/LiebRobinson.lean): the recorded remaining
-- delta on CV-19, taken. norm_flowRemainder_le_factorial replaces the mean-value step by an
-- integral estimate (FTC on the remainder + norm_integral_le_integral_norm +
-- integral_mono_on + integral_pow), sharpening ||R_k(t)|| to (2||S||t)^k/k! ||A||. Hence
-- norm_commutator_spatial_factorial_le: ||[A(t),B]|| <= 2||A|| ||B|| (2||S||t)^d/d! for
-- every d whose ball has not reached B. The factorial is what makes the bound decay in the
-- graph distance at EVERY time rather than only below 2||S||t = 1 -- the textbook
-- Lieb-Robinson shape. No velocity constant is extracted or claimed optimal.
/-- info: 'CSD.CV.norm_flowRemainder_le_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.norm_flowRemainder_le_factorial

-- CV-20 (Stage 6 opener, 2026-08-13): the velocity, made explicit. The Stage-5
-- non-claim discharged: pow_pow_le_exp_mul_factorial (d^d <= e^d d!, one term of
-- the exponential series) + pow_div_factorial_le_exp_neg give
-- norm_commutator_velocity_le -- outside the cone v*t <= d with v = 2e^2 ||S||,
-- ||[A(t),B]|| <= 2||A|| ||B|| e^{-d}: exponential decay in the graph distance
-- with the velocity constant explicit. Optimality of the constant NOT claimed.
/-- info: 'CSD.CV.pow_div_factorial_le_exp_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.pow_div_factorial_le_exp_neg

/-- info: 'CSD.CV.norm_commutator_velocity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.norm_commutator_velocity_le

-- CV-21 (Stage 6, 2026-08-13): vacuum clustering -- the statics companion to
-- the cone. diag_entry_mul_of_disjointSupport: (A*B)(v,v) = A(v,v)*B(v,v) for
-- disjointly supported A, B at ANY configuration (unique-intermediate argument,
-- the commute_of_disjointSupport engine); vacuum_clustering instantiates at
-- vacCfg: <vac|AB|vac> = <vac|A|vac><vac|B|vac> -- no vacuum correlations
-- across disjoint mode sets at the cutoff.
/-- info: 'CSD.CV.diag_entry_mul_of_disjointSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.diag_entry_mul_of_disjointSupport

/-- info: 'CSD.CV.vacuum_clustering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.vacuum_clustering

-- CV-22 (Stage 6 close, 2026-08-13): the four-point Wick table, pattern-
-- resolved (the gated feasibility pass PASSED at the sanctioned scope).
-- eqFourPoint_same: <vac|Q_k^4|vac> = 3/4 (three pairings; needs 2 < N --
-- the two-quantum level enters); the three two-pair arrangements = 1/4
-- (one surviving pairing, via clustering + disjoint-mode commutation);
-- a mode appearing once kills the expectation (all four positions).
-- Exactly Wick's values Sum_pairings Prod G with G = (1/2)delta.
/-- info: 'CSD.CV.modeOpQ_sq_vac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.modeOpQ_sq_vac

/-- info: 'CSD.CV.eqFourPoint_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.eqFourPoint_same

/-- info: 'CSD.CV.eqFourPoint_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.eqFourPoint_pair

/-- info: 'CSD.CV.eqFourPoint_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.eqFourPoint_alt

/-- info: 'CSD.CV.eqFourPoint_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.eqFourPoint_outer

/-- info: 'CSD.CV.eqFourPoint_single₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.eqFourPoint_single₁

/-- info: 'CSD.CV.eqFourPoint_single₄' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.eqFourPoint_single₄

/-- info: 'CSD.CV.norm_commutator_spatial_factorial_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CSD.CV.norm_commutator_spatial_factorial_le

-- H7 level 1 (CV/CarrierPersistence.lean, 2026-08-12): carrier persistence
-- priced by locality — exact in the cone-complement (an equality, not a
-- bound), einselection of the configuration basis under the whole diagonal
-- family, the telescoped Duhamel bound, and the window headline (zero until
-- the cone arrives, the derived rate after).
/-- info: 'CSD.CV.heisenberg_perturbed_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.heisenberg_perturbed_pow_eq

/-- info: 'CSD.CV.heisenberg_diagonal_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.heisenberg_diagonal_pow_eq

/-- info: 'CSD.CV.heisenberg_perturbed_pow_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.heisenberg_perturbed_pow_dist_le

/-- info: 'CSD.CV.carrier_persistence_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.carrier_persistence_window

-- Q3 (2026-08-12): the diagnostics beyond the light-cone gate — the linear
-- OTOC growth cap (slow scrambling) and the free field's exact SFF revival
-- at τ = 2π (the integrable baseline).
/-- info: 'CSD.CV.otoc_interactingU_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.otoc_interactingU_le

/-- info: 'CSD.CV.freeField_phase_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.freeField_phase_two_pi

/-- info: 'CSD.CV.sff_freeFieldU_revival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sff_freeFieldU_revival

-- CV-24 (2026-08-17, CV/ThermalPropagator.lean, Stage 7): the thermal tier at the cutoff --
-- the first join of the Thermo and CV verticals, and the corpus's FIRST KMS statement.
-- thermalFieldState is THE TH3 gibbsState instantiated on fieldHamiltonian (not a separately
-- posited Boltzmann matrix); the diagonal Hamiltonian gives the closed form via
-- cfc_eq_conj_diagonal at U = 1, with the configuration-basis partition function reconciled
-- to TH3's eigenvalue form through the trace normalisation. The partition function
-- factorises over modes (Z = z^K), the thermal mode marginal reduces field expectations to
-- single-mode Gibbs averages, and thermal_kms is EXACT: at finite dimension with diagonal H,
-- complex-time evolution is entrywise and the KMS identity is the Boltzmann weight
-- transport w_c = w_d e^{-beta(Ec-Ed)} plus an index shuffle -- no analytic continuation,
-- no approximation. The thermal propagator: modes do not mix (offdiag = 0), the diagonal is
-- a single-mode Boltzmann average of one up-step and one down-step with the TRUNCATION EDGE
-- EXPLICIT (the top level has no up-step -- the eqFourPoint_same honesty at every level),
-- and the beta -> infinity limit recovers freeTwoPoint exactly (zero-point energies cancel,
-- geometric weights, ground level dominates; finite sums, no dominated convergence).
-- Scope: free (mode-diagonal) drive, matching freeTwoPoint; no continuum limit
-- (no_exact_finite_ccr stands); no thermodynamic limit in K. Proof-engineering notes: the
-- Pi.div module-system defeq wall (Complex.mulAux unexposed) bridged via Pi.div_apply; the
-- unannotated-binder nat-default trap on oscEnergy sums; Fin-literal ite_eq_left conditions
-- stated via show-ascriptions (the B5-geom idiom family).
/-- info: 'CSD.CV.thermalFieldState_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.thermalFieldState_eq

/-- info: 'CSD.CV.fieldPartition_eq_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.fieldPartition_eq_pow

/-- info: 'CSD.CV.thermalExpect_modeOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.thermalExpect_modeOp

/-- info: 'CSD.CV.thermal_kms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.thermal_kms

/-- info: 'CSD.CV.thermalTwoPoint_offdiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.thermalTwoPoint_offdiag

/-- info: 'CSD.CV.thermalTwoPoint_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.thermalTwoPoint_diag

/-- info: 'CSD.CV.thermalTwoPoint_tendsto_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.thermalTwoPoint_tendsto_vacuum

-- CV-23a (2026-08-17, CV/Propagator.lean, Stage 7): Wick's four-point theorem PACKAGED --
-- the eqFourPoint coincidence table assembled into the single pairing-sum formula
-- 1/4(d_kl d_mp + d_km d_lp + d_kp d_lm), one statement over every mode pattern, per the
-- CONVENTIONS 8.3b discipline (the existing table strengthened in place, no new capstone
-- file). The 2 < N hypothesis is load-bearing exactly where the table says: at N = 2 the
-- all-equal pattern is 1/4 not the Gaussian 3/4. CV-23b (time-separated four-point) and
-- CV-23c (2n-point, gated on the six-point pass) remain queued.
/-- info: 'CSD.CV.eqFourPoint_wick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.eqFourPoint_wick

-- CV-23b (2026-08-17, CV\Wick.lean, Stage 7): Wick's four-point theorem at DISTINCT times --
-- the eqFourPoint_wick pairing sum with the phases on. twoPointKernel n m = (1/2)e^{-i n tau}
-- e^{+i m tau} is the stroboscopic kernel, kept in two-factor form so Nat-subtraction never
-- appears; timeTwoPoint_eq is the two-time propagator delta_kl * K(n,m). The four-point
-- coincidence table transfers verbatim (singleton modes die; the two-pair patterns give the
-- kernel product of the paired TIMES -- the arrangement now carries content the equal-time
-- table could not see: pair/alt/outer pick different time pairings), and the all-equal
-- pattern is the three-pairing sum. The load-bearing identity: the level-2 walk 0->1->2->1->0
-- carries (1/2)e^{-i(t1+t2-t3-t4)} and the two cross-pairings are EACH a quarter of that one
-- exponent -- their sum IS the walk term, which is why Wick survives truncation exactly
-- above threshold (2 < N load-bearing exactly where eqFourPoint_same says; at N = 2 the walk
-- dies). Equal periods recover eqFourPoint_wick through twoPointKernel_self = 1/2; all
-- periods 0 recover eqFourPoint at the definition level. Scope: free drive only; no
-- continuum limit; the 2n-point theorem NOT claimed (CV-23c, gated on the six-point pass).
/-- info: 'CSD.CV.timeTwoPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.timeTwoPoint_eq

/-- info: 'CSD.CV.timeFourPoint_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.timeFourPoint_same

/-- info: 'CSD.CV.timeFourPoint_wick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.timeFourPoint_wick

/-- info: 'CSD.CV.timeFourPoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.timeFourPoint_zero

-- CV-23c GATE (2026-08-17, CV\Wick.lean, Stage 7): the six-point pass -- RESULT: PASSED.
-- The all-equal sixth moment <Q^6> = 15/8 = 5!!(1/2)^3 for 3 < N via the Q^3 column at the
-- vacuum (the plan's ||Q^3 e0||^2 anchor in walk-collapse form: mass (3/2)/sqrt2 on the
-- one-quantum configuration, sqrt3/2 on the three-quantum configuration), plus the mixed
-- pattern <Q_k^4 Q_l^2> = 3/8 by clustering into eqFourPoint_same. fin_cases-free; the
-- idiom scaled by exactly ONE RUNG (one new configuration exc3Cfg, one entry-ladder level
-- Q_two_three/Q_three_two, one reachability lemma modeOp_Q_apply_exc2) -- linear growth,
-- no combinatorial blowup, exactly as the feasibility check predicted. Threshold honesty
-- one rung up: at N = 3 the level-3 walk dies and the all-equal value is 9/8, not 15/8
-- (documented, guarded by 3 < N). The general 2n-point theorem is NOT claimed -- the gate
-- un-gates that work (L residue, queue decision). Proof-engineering snag for the ledger:
-- rw of a naked Nat-literal equation (show (6:N) = 3+3) in a goal containing complex
-- numerals corrupts the OfNat/AtLeastTwo instance terms (the raw 6 lives inside 8's
-- instance) -- do pow-expansions in a standalone have with no other numerals, then rw the
-- matrix-level equation.
/-- info: 'CSD.CV.modeOpQ_six_vac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeOpQ_six_vac

/-- info: 'CSD.CV.modeOpQ_four_two_vac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeOpQ_four_two_vac

-- CV-23c CLOSURE (2026-08-17, CV\Wick.lean, Stage 7): the 2n-point theorem, pattern-resolved.
-- The moment ladder: <0|Q^{2n}|0> = (2n-1)!! (1/2)^n EXACTLY for n < N -- the vacuum moments
-- of the truncated quadrature are Gaussian below threshold, with (2n-1)!! counting Wick's
-- pairings. The threshold is n < N shaped exactly as the row scoped: a 2n-step return walk
-- reaches at most level n, so the cutoff is invisible iff n < N. Proof = the commutator
-- recursion <Q^{2n+2}> = (2n+1)/2 <Q^{2n}> against truncated_ccr ([a,a+] = 1 - N topProj):
-- the rank-one defect is sandwiched as <0|Q^j topProj Q^i|0> with i+j = 2n < 2(N-1), so at
-- most one factor reaches the top level and the walk band (Q_pow_apply_vac_of_lt) kills it.
-- Odd moments vanish by walk parity. modeOp is multiplicative (modeOp_mul/modeOp_pow, new
-- API), so the ladder transports verbatim to the field; grouped patterns factorise by
-- clustering (modeOpQ_pow_mul_pow_vac), longer grouped words iterate it, and interleavings
-- reduce via commute_modeOp. NOT claimed: the one-shot sum-over-perfect-matchings formula
-- for an arbitrary 2n-letter word (the four-point case has it: eqFourPoint_wick). The
-- generic ring identity commutator_pow_expand ([A,B^m] telescoped) landed as a helper.
/-- info: 'CSD.CV.Q_pow_two_mul_vac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Q_pow_two_mul_vac

/-- info: 'CSD.CV.modeOpQ_pow_two_mul_vac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeOpQ_pow_two_mul_vac

/-- info: 'CSD.CV.modeOpQ_pow_two_mul_add_one_vac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeOpQ_pow_two_mul_add_one_vac

/-- info: 'CSD.CV.modeOpQ_pow_mul_pow_vac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeOpQ_pow_mul_pow_vac

-- CV-23d / BACKLOG #36(b)(i) (2026-09-19, CV/WickGeneral.lean): Wick at equal time for an
-- ARBITRARY word of quadratures. wordOp l is the product of the mode quadratures in the written
-- order; any word is one mode's block times the word with the mode removed (the interleaving
-- commutes out), a word is supported on its modes, clustering across disjoint supports gives the
-- product of single-mode moments, and below threshold each is the Gaussian moment
-- (count-1)!!/2^(count/2) -- the sum over pairings in multiplicity form. Odd counts vanish.
/-- info: 'CSD.CV.wordOp_eq_modeOp_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.wordOp_eq_modeOp_pow_mul

/-- info: 'CSD.CV.wordOp_supportedOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.wordOp_supportedOn

/-- info: 'CSD.CV.wordOp_vac_eq_prod_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.wordOp_vac_eq_prod_pow

/-- info: 'CSD.CV.wordOp_vac_eq_prod_wickMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.wordOp_vac_eq_prod_wickMoment

/-- info: 'CSD.CV.wordOp_vac_eq_zero_of_odd_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.wordOp_vac_eq_zero_of_odd_count

/-- info: 'CSD.CV.wordOp_replicate_vac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.wordOp_replicate_vac

-- CV-27 / BACKLOG #36(b)(iii) (2026-09-20, CV/FeynmanVertex.lean): Feynman diagrams at the
-- cutoff. The interaction-picture vertex is the free Heisenberg vertex; the perturbed lattice
-- propagator is the sum of its Dyson series; the one-vertex vacuum amplitude of any monomial
-- vertex is the pairing sum of its legs (equal-time Wick), and the two-vertex vacuum amplitude
-- of a quadratic vertex is the three-pairing kernel sum under the ordered double integral
-- (four-point time-separated Wick): the connected bubble for distinct modes, the disconnected
-- double tadpole plus two bubbles for one mode.
/-- info: 'CSD.CV.interactionPicture_neg_I_smul_fieldHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.interactionPicture_neg_I_smul_fieldHamiltonian

/-- info: 'CSD.CV.hasSum_dysonTerm_fieldHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasSum_dysonTerm_fieldHamiltonian

/-- info: 'CSD.CV.dysonTerm_one_vac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dysonTerm_one_vac

/-- info: 'CSD.CV.dysonTerm_one_vac_wordOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dysonTerm_one_vac_wordOp

/-- info: 'CSD.CV.dysonTerm_two_vac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dysonTerm_two_vac

/-- info: 'CSD.CV.vertexPair_eq_timeFourPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.vertexPair_eq_timeFourPoint

/-- info: 'CSD.CV.dysonTerm_two_vac_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dysonTerm_two_vac_quadratic

/-- info: 'CSD.CV.dysonTerm_two_vac_quadratic_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dysonTerm_two_vac_quadratic_of_ne

/-- info: 'CSD.CV.dysonTerm_two_vac_quadratic_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dysonTerm_two_vac_quadratic_self

-- CV-28 / BACKLOG #36(b)(iv) (2026-09-20, CV/WickTime.lean): Wick at the cutoff for EVERY word
-- at EVERY real time. The vacuum expectation of Q_{k1}(t1) ... Q_{km}(tm) below the threshold
-- count k / 2 < N is the pairing sum in first-contraction form, the contraction being the
-- propagator line delta_{kl} (1/2) e^{-it} e^{+is}. Proof: the annihilator row of the leftmost
-- quadrature commuted through the word, the truncated CCR at each later insertion of its mode,
-- the rank-one defect killed by the walk band. Recovers CV-23b at stroboscopic times and
-- CV-23d at equal time; the second-order vacuum diagrams of every monomial vertex.
/-- info: 'CSD.CV.mul_map_prod_sub_map_prod_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mul_map_prod_sub_map_prod_mul

/-- info: 'CSD.CV.quadratureAt_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.quadratureAt_apply

/-- info: 'CSD.CV.annihilation_quadratureAt_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.annihilation_quadratureAt_commutator

/-- info: 'CSD.CV.timeQ_eq_modeOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.timeQ_eq_modeOp

/-- info: 'CSD.CV.timeQ_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.timeQ_support

/-- info: 'CSD.CV.modeOp_annihilation_timeQ_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeOp_annihilation_timeQ_commutator

/-- info: 'CSD.CV.wickSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.wickSum

/-- info: 'CSD.CV.timeWord_apply_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.timeWord_apply_eq_zero_of_lt

/-- info: 'CSD.CV.timeWord_mul_topProj_mul_timeWord_vac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.timeWord_mul_topProj_mul_timeWord_vac

/-- info: 'CSD.CV.timeWord_cons_vac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.timeWord_cons_vac

/-- info: 'CSD.CV.timeWord_vac_eq_wickSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.timeWord_vac_eq_wickSum

/-- info: 'CSD.CV.timeWord_vac_eq_wickSum'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.timeWord_vac_eq_wickSum'

/-- info: 'CSD.CV.wickSum_eq_zero_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.wickSum_eq_zero_of_odd

/-- info: 'CSD.CV.wickSum_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.wickSum_four

/-- info: 'CSD.CV.timeFourPoint_eq_wickSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.timeFourPoint_eq_wickSum

/-- info: 'CSD.CV.wickSum_map_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.wickSum_map_zero

/-- info: 'CSD.CV.dysonTerm_two_vac_wordOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dysonTerm_two_vac_wordOp

-- BACKLOG #36(b)(iv') (2026-09-20, CV/WickTime.lean): the matching-indexed form. wickSum IS
-- Fin.pairingSum of the contraction on the positions, so the vacuum expectation of a word is
-- the sum over perfect matchings of its insertions of the product of propagator lines.
/-- info: 'CSD.CV.wickSum_eq_pairingSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.wickSum_eq_pairingSum

/-- info: 'CSD.CV.timeWord_vac_eq_pairingSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.timeWord_vac_eq_pairingSum

-- CV-26 (2026-08-18, CV\ChannelRG.lean): channel-level RG at the cutoff -- the statement the
-- Stage-4 no-go said had to replace unitary RG matching. The coarse-graining is MODE TRACING
-- (keep the spectators, discard mode k), built as the Stinespring channel of the mode-split
-- permutation isometry, so CPTP is free and the DPI applies. CR-2
-- (coarseChannel_free_intertwine) is EXACT: the traced mode's phase meets its own conjugate in
-- every surviving entry and cancels, so at zero coupling the RG step incurs no error at all --
-- the whole CR-3 budget is the price of the interaction. CR-3 (channelRG_dist_le) is the
-- capstone: D(C(U^n rho U^n+), U_eff^n C(rho) U_eff^n+) <= 2n |tau| |lam| C for every density
-- operator, with 2 from the CR-1 bridge, n from the CV-12 telescoping, and |tau||lam|C from
-- the CV-9 Duhamel price; the DPI is what lets the channel be applied AFTER the estimate.
-- Scope: ONE coarse-graining step, not a flow -- no iteration, no fixed point, no beta
-- function; no level decimation (compressCfg is trace-decreasing, needs a leakage arm the
-- corpus lacks); uniform in distance (the cone-refined budget is deferred). Executes
-- specs\channel-rg-scoping.md exactly as scoped, both missing links discharged.
/-- info: 'CSD.CV.coarseChannel_apply_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.coarseChannel_apply_entry

/-- info: 'CSD.CV.coarseChannel_free_intertwine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.coarseChannel_free_intertwine

/-- info: 'CSD.CV.spectatorU_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spectatorU_pow

/-- info: 'CSD.CV.channelRG_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.channelRG_dist_le

-- P1 first arc (2026-08-19, CV\ArenaBridge.lean): THE ARENA BRIDGE -- operator locality
-- carried onto the projective record arena, the twice-observed category bottleneck of
-- eft-pillars-plan P1. arenaObs A p = re tr(rho_p A) reads a matrix observable as a
-- FUNCTION on the arena; arenaObs_kick is the bridge identity (Schrodinger on the arena
-- IS Heisenberg on the operator); arenaObs_sub_le is CR-1's Hoelder-lite doing the
-- category translation (arena observables are 1-Lipschitz in the operator norm).
-- Statics: arenaObs_kick_of_disjointSupport -- an arena observable of mode set S is
-- EXACTLY invariant under any kick supported on disjoint T (Haag-Kastler on the arena).
-- Dynamics: arena_lightcone -- the previously UNSTATABLE theorem: a kick outside the
-- graph d-ball of R changes any region-R arena observable after time t by at most the
-- CV-20 factorial tail 2(2||S||t)^d/d! ||A||. Far interventions cannot reach the
-- epistemic regions faster than the cone. Scope: base arena only (fibred T^2 extension
-- and the field-structured-flow definitional layer are the recorded P1 remainder).
/-- info: 'CSD.CV.arenaObs_kick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_kick

/-- info: 'CSD.CV.arenaObs_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_sub_le

/-- info: 'CSD.CV.arenaObs_kick_of_disjointSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_kick_of_disjointSupport

/-- info: 'CSD.CV.arena_lightcone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arena_lightcone

-- P1 definitional layer (2026-08-19, CV\FieldStructuredFlow.lean): what it MEANS for a
-- flow to have field structure -- a skew generator presented as a sum of edge-supported
-- pieces (on-site terms as self-edges), with the induced one-parameter families on the
-- operators (flow_add) and on the record arena (arenaFlow_add, via the kick group law
-- arenaKick_mul). The characterisation P1 asked for: FieldStructuredFlow.lightcone --
-- EVERY field-structured flow's arena action has the Lieb-Robinson cone, as a property
-- of the structure, not of a chosen drive. Non-vacuity tied to the corpus's own drives:
-- freeFieldStructured_flow_eq identifies the structured free flow with freeFieldU at
-- accumulated phase, and graphStructured_flow_eq identifies the structured graph flow
-- with interactingU at the graph potential (same coupling; no-self-loops needed only for
-- the identification, not the structure). So the EFT chain's drives are instances and
-- the arena cone applies to them with no further hypotheses.
/-- info: 'CSD.CV.FieldStructuredFlow.lightcone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.FieldStructuredFlow.lightcone

/-- info: 'CSD.CV.FieldStructuredFlow.arenaFlow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.FieldStructuredFlow.arenaFlow_add

/-- info: 'CSD.CV.freeFieldStructured_flow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.freeFieldStructured_flow_eq

/-- info: 'CSD.CV.graphStructured_flow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.graphStructured_flow_eq

-- P1 close (2026-08-20, CV\FibredArenaBridge.lean): THE FIBRE-ACTIVE EXTENSION -- the
-- record arena fibred by the flat torus (FibredFieldArena = FieldArena x RecordFibre,
-- RecordFibre defeq LF4.KTorus), with the record write as the ShearWitness skew stroke
-- (recordStroke: fibre translated by g(arenaObs A .), a base-dependent shift factoring
-- through a region-supported arena observable). Statics: fibredObs_kick_of_disjoint-
-- Support (fibre-carrying observables exactly invariant under disjoint kicks) and
-- recordStroke_comm_kick (kicks outside the read region commute with record writing,
-- exactly). Dynamics: record_lightcone -- kick outside the graph d-ball of the read
-- region, evolve under ANY field-structured flow, write the record, read any Lipschitz
-- fibre observable: the readout moves by at most Lh*Lg * 2(2||S||t)^d/d! * ||A|| (the
-- rigid fibre rotation cancels between the two histories). The record cell -- a fibre
-- fact, and the fibre is where the corpus places record content for N >= 3 (one natural
-- class of base candidate refuted, not every candidate) -- cannot be steered from
-- outside the cone. Scope: stroke-shaped fibre activity (base-coupled fibre VELOCITY
-- is declared out of scope in the module and in check-claims' wait ledger).
/-- info: 'CSD.CV.fibredObs_kick_of_disjointSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.fibredObs_kick_of_disjointSupport

/-- info: 'CSD.CV.recordStroke_comm_kick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.recordStroke_comm_kick

/-- info: 'CSD.CV.record_lightcone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.record_lightcone

-- P4 (2026-08-20, CV\DispersionEarned.lean): THE DISPERSION EARNED -- the converse the
-- necessity audit recorded as proved nowhere. cone_preserving_is_boost: a linear map of
-- the (E,p) plane preserving both light rays forward with unit determinant IS a boost
-- (cosh/sinh derived, chi = -arsinh b). boost_covariance_selects_omega: rest energy
-- m > 0 + boost-covariant graph forces omega = sqrt(p^2+m^2) -- one orbit through the
-- rest point covers every momentum; no continuity/evenness/measurability assumed.
-- cone_symmetry_characterises_omega: the iff (backward = the corpus's own boost_omega
-- via omega_cone_covariant, so the hypothesis is non-vacuous by theorem, not by toy).
-- massless_covariance_not_selecting: at m = 0 selection fails (omega = id is covariant
-- with rest energy 0 but is not |p|), so the mass gap is sharp. Kinematic level;
-- no lattice boost action, no LR-cone identification (module scope block).
/-- info: 'CSD.CV.boost_covariance_selects_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.boost_covariance_selects_omega

/-- info: 'CSD.CV.cone_preserving_is_boost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cone_preserving_is_boost

/-- info: 'CSD.CV.cone_symmetry_characterises_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cone_symmetry_characterises_omega

/-- info: 'CSD.CV.massless_covariance_not_selecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.massless_covariance_not_selecting

-- P2 (2026-08-20, CV\CompositeArena.lean): THE COMPOSITE ARENA -- two sectors compose by
-- mode concatenation (FieldArena (K1+K2) N; configSplit), the join is the Segre/Kronecker
-- map (arenaJoin, norm multiplicative), and the algebra forcing transports. Statics:
-- leftOp/rightOp are SupportedOn their mode blocks (P1 machinery applies for free), so
-- composite_no_signalling -- a right-sector kick leaves every left-sector observable
-- invariant EXACTLY, for ALL states including entangled ones (instance of the P1 statics,
-- not a consequence of the join). Transport: arenaDM_join (rho tensor factorises),
-- arenaObs_join_left/right (exact marginals), arenaObs_join_mul (product expectations factor
-- on joins; NOT local tomography, which is TensorTomography.lean's RecordLocallyTomographic --
-- relabelled 2026-09-02), arenaKick_join (product dynamics restrict). Entanglement: bell_not_join -- the
-- Bell ray is NOT a join (composite strictly larger than the pair; the arena-side
-- signature of tensor vs Cartesian). Forcing: composite_generate (the mode-local
-- subalgebras generate, arena-natively) + compositeArenaForced (the landed
-- compositeAlgReconstruction CONSUMED at the arena's own algebras, pinned on tmuls by
-- compositeArenaForced_tmul). Scope: homogeneous field sectors (module scope block).
/-- info: 'CSD.CV.composite_no_signalling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.composite_no_signalling

/-- info: 'CSD.CV.bell_not_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.bell_not_join

/-- info: 'CSD.CV.arenaObs_join_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_join_mul

/-- info: 'CSD.CV.arenaKick_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaKick_join

/-- info: 'CSD.CV.composite_generate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.composite_generate

/-- info: 'CSD.CV.compositeArenaForced_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.compositeArenaForced_tmul

-- P5-attainment (2026-08-20, CV\PriceAttainment.lean): THE LINEAR PRICE IS ATTAINED --
-- CV-9's declared boundary closed. The commutator functional (any S-supported B
-- commutes with a disjoint probe, so a single computable commutator lower-bounds the
-- distance to the WHOLE supported subalgebra) evaluated on the K=N=2 witness: the
-- interacting drive is a diagonal phase, the free phases cancel between the two
-- commutator paths (energy is mode-additive), the coupling phase survives (it reads
-- both modes), and the commutator entry has modulus 2|sin(tau*lam/2)| EXACTLY
-- (comm_entry_norm). price_lower_bound: every {0}-supported operator is at least
-- |sin(tau*lam/2)| from the interacting Heisenberg observable. price_linear_attained:
-- the sandwich tau*lam/pi <= dist <= 2*tau*lam (Jordan below, CV-9 above) -- the price
-- is linear on BOTH sides; "costs at most" is now "costs exactly" up to [1/pi, 2].
-- Scope: one witness (attainment is an existence claim; module scope block).
/-- info: 'CSD.CV.comm_entry_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.comm_entry_norm

/-- info: 'CSD.CV.price_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.price_lower_bound

/-- info: 'CSD.CV.price_linear_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.price_linear_attained

-- Q27 first brick (2026-08-20, CV\EntangledWeights.lean): WHAT ENTANGLEMENT DOES TO THE
-- WEIGHTS -- local observations are reduced-state expectations. reducedDM (right partial
-- trace of arenaDM read on the pair index) is a genuine density operator for EVERY
-- composite point (reducedDM_posSemidef / reducedDM_trace). The bridge:
-- arenaObs_leftOp_eq_reduced -- arenaObs (leftOp A) x = re tr(reducedDM x * A) for every
-- composite point x, entangled included; local arena observations ARE mixed-Born pairings
-- against the reduced state. Contrast: reducedDM_join -- on a product point the reduced
-- state is the pure local state arenaDM p, so departure from rank-one is exactly
-- entanglement's contribution. The Bell answer: reducedDM_bell -- the Bell ray's reduced
-- state is the equal mixture (1/2)(|x0><x0| + |x1><x1|); corollaries bell_local_weight0/1:
-- each correlated pattern's local weight is exactly 1/2 (maximal mixing; no remote labels
-- survive -- composite_no_signalling read as a consequence). Scope: weights delivered in
-- the re tr(reducedDM * A) mixed-Born form on the field-configuration index; the
-- Fin-indexed LF2 mixed-tier transport is declared index plumbing, not claimed;
-- sequential/record-conditioned versions are Q25 (module scope block).
/-- info: 'CSD.CV.reducedDM_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.reducedDM_posSemidef

/-- info: 'CSD.CV.reducedDM_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.reducedDM_trace

/-- info: 'CSD.CV.arenaObs_leftOp_eq_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_leftOp_eq_reduced

/-- info: 'CSD.CV.reducedDM_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.reducedDM_join

/-- info: 'CSD.CV.reducedDM_bell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.reducedDM_bell

/-- info: 'CSD.CV.bell_local_weight₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.bell_local_weight₀

/-- info: 'CSD.CV.bell_local_weight₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.bell_local_weight₁

-- ST-1, the influence preorder on records (BACKLOG #38): the causal relation the coupling
-- graph defines on read regions, spacelike records jointly measurable and unsteerable, and
-- the joint record law as the medium's product law.

/-- info: 'CSD.CV.graphBall_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.graphBall_add

/-- info: 'CSD.CV.eventuallyInfluences_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.eventuallyInfluences_refl

/-- info: 'CSD.CV.eventuallyInfluences_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.eventuallyInfluences_trans

/-- info: 'CSD.CV.isPreorder_eventuallyInfluences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.isPreorder_eventuallyInfluences

/-- info: 'CSD.CV.influences_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.influences_refl

/-- info: 'CSD.CV.influences_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.influences_trans

/-- info: 'CSD.CV.spacelike_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spacelike_of_le

/-- info: 'CSD.CV.not_influences_of_spacelike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.not_influences_of_spacelike

/-- info: 'CSD.CV.commute_record_of_spacelike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.commute_record_of_spacelike

/-- info: 'CSD.CV.arenaObs_heisenberg_kick_of_spacelike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_heisenberg_kick_of_spacelike

/-- info: 'CSD.CV.recordStroke_heisenberg_comm_kick_of_spacelike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.recordStroke_heisenberg_comm_kick_of_spacelike

/-- info: 'CSD.CV.recordStroke_channels_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.recordStroke_channels_comm

/-- info: 'CSD.CV.measurePreserving_fibreShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.measurePreserving_fibreShift

/-- info: 'CSD.CV.map_recordStroke₂_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.map_recordStroke₂_prod

-- ST-2, the entanglement distance (BACKLOG #38): mutual information of two sectors of the
-- composite arena, its vanishing on product points, twice the entanglement entropy on pure
-- states, and the separation functional -log I with its monotonicity.

/-- info: 'CSD.CV.mutualInfo_congr_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mutualInfo_congr_matrix

/-- info: 'CSD.CV.mutualInfo_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mutualInfo_nonneg

/-- info: 'CSD.CV.mutualInfo_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mutualInfo_kronecker

/-- info: 'CSD.CV.pureDensity_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pureDensity_mul_self

/-- info: 'CSD.CV.mutualInfo_pureDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mutualInfo_pureDensity

/-- info: 'CSD.CV.entDist_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.entDist_antitone

/-- info: 'CSD.CV.entDist_eq_zero_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.entDist_eq_zero_of_one_le

/-- info: 'CSD.CV.mutualInfo_compositeDM_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mutualInfo_compositeDM_join

/-- info: 'CSD.CV.entDist_mutualInfo_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.entDist_mutualInfo_join

/-- info: 'CSD.CV.mutualInfoTri_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mutualInfoTri_mono

-- The causal order on record events (BACKLOG #38, CV/RecordCausalOrder.lean, 2026-10-02): ST-1
-- relates REGIONS with a budget supplied separately, so its relation is graded; an EVENT carries
-- its own time, and then the budget is inside the relation. CausalPrecedes is reflexive,
-- transitive (the legs' periods add) and ANTISYMMETRIC (equal times force a zero budget, where
-- the cone is the region itself), so record events carry a PARTIAL ORDER -- a causal set. The
-- same geometric hypothesis that makes two events unordered also protects the first's record
-- from any unitary kick on the second's region, exactly. The order is that of an ASSUMED graph.
/-- info: 'CSD.CV.causalPrecedes_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.causalPrecedes_refl

/-- info: 'CSD.CV.causalPrecedes_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.causalPrecedes_trans

/-- info: 'CSD.CV.causalPrecedes_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.causalPrecedes_antisymm

/-- info: 'CSD.CV.isPartialOrder_causalPrecedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.isPartialOrder_causalPrecedes

/-- info: 'CSD.CV.causalPrecedes_same_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.causalPrecedes_same_region

/-- info: 'CSD.CV.eventSpacelike_of_spacelike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.eventSpacelike_of_spacelike

/-- info: 'CSD.CV.arenaObs_kick_of_eventSpacelike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_kick_of_eventSpacelike


-- THE TWO CONES (BACKLOG #98, out of #39, CV/TwoCones.lean, 2026-10-04): the corpus had two cone
-- structures that were never related - the RECORD cone (graphBall plus record_lightcone's
-- Lieb-Robinson bound, whose error is (2|S|t)^d/d!) and the KINEMATIC cone of DispersionEarned,
-- where cone_preserving_is_boost earns the boost group and cone_symmetry_characterises_omega then
-- selects omega = sqrt(p^2+m^2). Three facts about the starting point, read off the corpus: there
-- was NO cone object anywhere (record_lightcone is a theorem name; DispersionEarned's "cone" is the
-- pair of light RAYS entering as hypotheses), there was NO map from sites to space (graphBall is on
-- Fin K with integer hops, and Fin K is read as a MOMENTUM label in Dispersion.lean versus a SITE
-- label in SupportSpreading.lean), and the factorial bound needed was already in Mathlib as
-- Stirling.le_factorial_stirling. forwardCone is the missing object; SiteEmbedding POSITS the
-- spatial arrangement with a bound hop on an edge's length.
-- exists_dist_le_of_mem_graphBall is the geometric containment by induction on hops, and
-- mem_forwardCone_of_mem_graphBall is #98's statement: with a time step tau the n-step record cone
-- embeds in the forward cone of slope hop/tau. Its contrapositive discharges record_lightcone's
-- Disjoint hypothesis geometrically. pow_div_factorial_le turns Stirling into x^d/d! <= (e x/d)^d,
-- so lr_bound_le_half_pow: once d >= lrVelocity*t the error is at most 2^-d, with
-- lrVelocity = 4e|S| AS the slope in hops per unit time. record_influence_le_of_separated is the
-- capstone: Euclidean separation in the embedding gives geometric suppression of the record.
-- On the kinematic side forwardCone_eq_nonnegSpan makes the cone the non-negative span of its two
-- null rays, so mapsTo_forwardCone_of_rays: fixing both rays preserves the cone; and
-- forwardCone_rays_is_boost rescales x -> x/v to reach cone_preserving_is_boost, so a unimodular
-- ray-preserving map of the slope-v cone IS a boost. slope_cone_symmetry_characterises_omega then
-- shows the slope is IMMATERIAL to P4: any v > 0 forces omega = sqrt(p^2+m^2), so the
-- Lieb-Robinson velocity may be the kinematic cone's slope without changing the dispersion.
-- NOT claimed: any IDENTIFICATION of the two cones (that needs a continuum limit the corpus does
-- not have), that lrVelocity is a limiting speed or a sharp constant, that the embedding or the
-- time step is derived rather than posited, more than one spatial dimension on the kinematic side,
-- or any position/momentum duality - the (E,p)/(t,x) reading is a relabelling, as
-- DispersionEarned's own header says. Foundational-triple throughout.
/-- info: 'CSD.CV.forwardCone_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.forwardCone_mono

/-- info: 'CSD.CV.exists_dist_le_of_mem_graphBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.exists_dist_le_of_mem_graphBall

/-- info: 'CSD.CV.mem_forwardCone_of_mem_graphBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mem_forwardCone_of_mem_graphBall

/-- info: 'CSD.CV.notMem_forwardCone_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.notMem_forwardCone_of_lt

/-- info: 'CSD.CV.disjoint_graphBall_of_notMem_forwardCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.disjoint_graphBall_of_notMem_forwardCone

/-- info: 'CSD.CV.disjoint_graphBall_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.disjoint_graphBall_of_separated

/-- info: 'CSD.CV.pow_div_factorial_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pow_div_factorial_le

/-- info: 'CSD.CV.lrVelocity_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.lrVelocity_nonneg

/-- info: 'CSD.CV.lr_bound_le_half_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.lr_bound_le_half_pow

/-- info: 'CSD.CV.record_influence_le_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.record_influence_le_of_separated

/-- info: 'CSD.CV.forwardCone_eq_nonnegSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.forwardCone_eq_nonnegSpan

/-- info: 'CSD.CV.mapsTo_forwardCone_of_rays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mapsTo_forwardCone_of_rays

/-- info: 'CSD.CV.forwardCone_rays_is_boost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.forwardCone_rays_is_boost

/-- info: 'CSD.CV.slope_cone_symmetry_characterises_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.slope_cone_symmetry_characterises_omega

-- BACKLOG #111: THE LONGEST CAUSAL CHAIN IS A LORENTZIAN DISTANCE ON RECORD EVENTS
-- (CV/CausalDistance.lean, 2026-10-05, the first of the two geometry bricks priced in the
-- records-to-spacetime answer of 2026-10-04). RecordCausalOrder.lean gives a partial order on
-- record events and #98 gives a cone with a boost symmetry; NEITHER GIVES A DISTANCE - before this
-- file the event order carried no interval, no chain length and no numerical separation at all.
-- strictPrecedes E is strict causal precedence as a relation chains run on, transitive because the
-- order is ANTISYMMETRIC (isTrans_strictPrecedes: a strict step cannot return). causalDist E e1 e2
-- is the LENGTH OF THE LONGEST CAUSAL CHAIN, the supremum of chainLengths, well defined because
-- chainLengths_le / bddAbove_chainLengths: a chain's events are DISTINCT (a strict chain cannot
-- repeat) and all lie between the endpoints in time, so there are at most
-- 2^K * (e2.time + 1 - e1.time) of them -- causalDist_le states that bound, and the finiteness
-- doing the work is THE ARENA'S, not an assumption about the order. causalDist_add_le: THE REVERSE
-- TRIANGLE INEQUALITY, causalDist e1 e2 + causalDist e2 e3 <= causalDist e1 e3 for e1 <= e2 <= e3 --
-- the signature of LORENTZIAN geometry and the discrete twin paradox, since a path by way of e2 is
-- never longer than the longest path, so the longest chain is the STRAIGHT one (a metric satisfies
-- the inequality the other way round); proved by chain concatenation, the longest chains being
-- attained (causalDist_mem_chainLengths, Nat.sSup_mem on a bounded nonempty set) and smashed.
-- causalDist_pos_iff: the distance is POSITIVE EXACTLY ON THE STRICTLY CAUSALLY RELATED PAIRS, so it
-- vanishes exactly on the spacelike-or-equal ones, with causalDist_self and
-- causalDist_eq_zero_of_not_causalPrecedes the two ways of vanishing; and
-- causalDist_le_of_causalPrecedes_right, monotonicity into the causal future.
-- NOT claimed: THE METRIC - order plus LENGTH is not order plus VOLUME, and the classical route from
-- a causal order to a Lorentzian metric (Hawking-King-McCarthy and Malament for manifolds, "order
-- plus number equals geometry" for causal sets) fixes the conformal factor from a VOLUME ELEMENT,
-- which this corpus does not have on the event order (its measure lives on Sigma and weights events
-- by Born probability, which is not a spacetime volume); any EMBEDDING - that a discrete order with
-- a volume is approximated by a Lorentzian manifold is a PROGRAMME (sprinkling; the Hauptvermutung
-- is open) and no statement says the event order is a spacetime or that causalDist approximates a
-- proper time; anything independent of the coupling graph - everything is relative to a fixed E,
-- exactly as ST-1 is; and any continuum limit, curvature or dimension estimator. Note that
-- causalDist is 0 on unrelated pairs by construction (sSup of the empty set is 0 in the naturals),
-- the usual convention for a Lorentzian distance, so it is NOT a metric and its vanishing does not
-- imply equality - that is causalDist_pos_iff's content and not a defect. Foundational-triple.
/-- info: 'CSD.CV.mem_strictPrecedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mem_strictPrecedes

/-- info: 'CSD.CV.causalPrecedes_of_strictPrecedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.causalPrecedes_of_strictPrecedes

/-- info: 'CSD.CV.ne_of_strictPrecedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ne_of_strictPrecedes

/-- info: 'CSD.CV.isTrans_strictPrecedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.isTrans_strictPrecedes

/-- info: 'CSD.CV.chainLengths_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainLengths_le

/-- info: 'CSD.CV.bddAbove_chainLengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.bddAbove_chainLengths

/-- info: 'CSD.CV.causalDist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.causalDist_le

/-- info: 'CSD.CV.zero_mem_chainLengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.zero_mem_chainLengths

/-- info: 'CSD.CV.one_mem_chainLengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.one_mem_chainLengths

/-- info: 'CSD.CV.nonempty_chainLengths_of_causalPrecedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.nonempty_chainLengths_of_causalPrecedes

/-- info: 'CSD.CV.causalDist_mem_chainLengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.causalDist_mem_chainLengths

/-- info: 'CSD.CV.causalDist_eq_zero_of_not_causalPrecedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.causalDist_eq_zero_of_not_causalPrecedes

/-- info: 'CSD.CV.causalDist_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.causalDist_self

/-- info: 'CSD.CV.causalDist_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.causalDist_pos_iff

/-- info: 'CSD.CV.causalDist_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.causalDist_add_le

/-- info: 'CSD.CV.causalDist_le_of_causalPrecedes_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.causalDist_le_of_causalPrecedes_right

-- THE TWO-WING COUPLING GRAPH: CAUSAL SEPARATION AT EVERY PERIOD COUNT (BACKLOG #131, OBLIGATION
-- (3), THE CAUSAL-SEPARATION HALF - CV/TwoWingCone.lean, 2026-10-10): RecordInfluence states the
-- record cone for an ARBITRARY coupling graph E; #131's experiment supplies a particular one, four
-- modes (each wing's system and its own pointer) with NO A-B EDGE, which is the sense in which the
-- two wings are spacelike. ONE FACT DRIVES EVERYTHING: graphNeighborhood twoWingGraph wingAModes =
-- wingAModes, A's mode set is CLOSED under the graph's one-step neighbourhood because the only edge
-- touching it has both endpoints inside it. So graphBall twoWingGraph wingAModes n = wingAModes for
-- EVERY n - A's cone never grows - and the same for B.
-- spacelike_twoWing: the two wings are Spacelike at EVERY period count, so causal separation here is
-- NOT a bound that degrades with time and every theorem of RecordInfluence applies at every n with
-- no budget to track. not_eventuallyInfluences_twoWing: neither wing EVER influences the other, in
-- the graded relation's existential form. commute_record_twoWing: the two wings' evolved observables
-- commute at every n, so THE RECORD LAYER MAY ASSIGN BOTH WINGS OUTCOMES AT ONCE, which is what a
-- two-wing experiment needs in order to HAVE a joint outcome. arenaObs_kick_twoWing and
-- recordStroke_comm_kick_twoWing: A B-WING INTERVENTION CANNOT STEER A'S READING OR A'S RECORD WRITE,
-- EXACTLY and at every period count - no Lieb-Robinson error term, because the evolved observable's
-- support stays inside A's cone on the nose.
-- NON-VACUITY: the theorems are stated for any wing-supported observable and any wing-supported
-- unitary, so they would be empty if the wing algebras were trivial. supportedOn_wingAModes_modeOp
-- gives every single-mode operator at A's system mode, supportedOn_wingBModes_phaseDiagU gives a
-- diagonal phase unitary reading B's system mode only, and recordStroke_comm_kick_twoWing_witness is
-- the unsteerability statement at that explicit pair.
-- NOT claimed. THE GRAPH IS SUPPLIED, AS #131 INTENDS: twoWingGraph is a MODELLING CHOICE, the
-- experiment's layout, and the adjacency is put in by hand rather than derived - nothing here shows
-- that spatial separation EMERGES, which is C-1 and which #131 says explicitly would not be
-- established even with all five obligations met. THIS IS Influences, WHICH IS PERMITTED INFLUENCE:
-- everything proved is of the form "outside the cone implies nothing happens", and the converse is
-- not proved and is not true in general. THIS IS THE CV ARENA, NOT YET LF4.KSigma: the fibre IS
-- LF4.KTorus (the same type, no transport needed) but the base is the projectivisation over
-- FieldConfig 4 2 rather than CPN 16, and carrying these statements across the index equivalence is
-- NOT the thin transport the audit expected - dmVec, arenaObs, arenaKick and SupportedOn are all
-- indexed by FieldConfig K N specifically, so the carry needs the CV arena API generalised over its
-- index type, which CompositeArena.lean already records as owed (row 133, not done here).
-- AND THE RECORD-LAYER STATEMENT IS ABOUT A DIFFERENT OBJECT: these theorems are about a WING-LOCAL
-- OBSERVABLE on the field arena, while the record layer's wing reading under option I1 is a
-- COARSENING OF A JOINT CODE - momentContext's rate is the moment map in the configuration basis, a
-- reading of the WHOLE configuration rather than of either wing - so the record-layer counterpart of
-- unsteerability is the MARGINAL statement (LF6.toReal_measure_preimage_wingAEvent_eq_of_setting) and
-- the two are not the same theorem; a genuinely wing-local ContextField is row 134, and it bears on
-- row 132 since under I1 the two wings share one selector.
-- Foundational-triple.
/-- info: 'CSD.CV.disjoint_wingModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.disjoint_wingModes

/-- info: 'CSD.CV.graphNeighborhood_wingAModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.graphNeighborhood_wingAModes

/-- info: 'CSD.CV.graphNeighborhood_wingBModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.graphNeighborhood_wingBModes

/-- info: 'CSD.CV.graphBall_wingAModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.graphBall_wingAModes

/-- info: 'CSD.CV.graphBall_wingBModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.graphBall_wingBModes

/-- info: 'CSD.CV.spacelike_twoWing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spacelike_twoWing

/-- info: 'CSD.CV.not_influences_twoWing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.not_influences_twoWing

/-- info: 'CSD.CV.not_eventuallyInfluences_twoWing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.not_eventuallyInfluences_twoWing

/-- info: 'CSD.CV.commute_record_twoWing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.commute_record_twoWing

/-- info: 'CSD.CV.arenaObs_kick_twoWing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_kick_twoWing

/-- info: 'CSD.CV.recordStroke_comm_kick_twoWing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.recordStroke_comm_kick_twoWing

/-- info: 'CSD.CV.supportedOn_wingAModes_modeOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.supportedOn_wingAModes_modeOp

/-- info: 'CSD.CV.supportedOn_wingBModes_phaseDiagU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.supportedOn_wingBModes_phaseDiagU

/-- info: 'CSD.CV.recordStroke_comm_kick_twoWing_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.recordStroke_comm_kick_twoWing_witness


-- ONE ARENA: THE FIELD ARENA IS SIGMA, UP TO THE INDEX OF ITS CONFIGURATIONS (BACKLOG #133, and the
-- last structural gap in #131 - CV/ArenaIndexBridge.lean, 2026-10-11): #131 asks for four properties
-- "within the SAME dynamical model". Born weights, record stability, no-signalling and the CHSH
-- violation are statements about LF4.KSigma 16; causal separation (CV/TwoWingCone.lean) is a statement
-- about FibredFieldArena 4 2. Those are the same space, since FieldConfig 4 2 has 16 elements - but
-- until now that was a REMARK, because Projectivization.map has no inverse and the corpus had no
-- equivalence of projectivizations. Projectivization.congr supplies it and this file uses it.
-- configEquiv is the index change; fieldSpaceEquiv the induced LINEAR ISOMETRY, so norms and inner
-- products and therefore every Born weight are untouched; arenaEquiv the arena identification with
-- continuity and measurability; fibredArenaEquiv the fibred one, the fibre needing NO transport at all
-- because CV.RecordFibre and LF4.KTorus are the SAME TYPE; twoWingArenaEquiv the instance #131 needs.
-- sigmaRecordStroke and sigmaFibredKick are the CV record write and the CV mode-local intervention
-- TRANSPORTED TO SIGMA, and sigmaRecordStroke_comm_sigmaFibredKick_twoWing says a B-wing intervention
-- cannot steer A's record write AS A STATEMENT ABOUT SIGMA, at every period count.
-- NOT claimed. THE TRANSPORTED OPERATIONS ARE DEFINED THROUGH THE EQUIVALENCE, so the transported
-- theorem is TwoWingCone's conjugated and NO NEW MATHEMATICS IS IN IT; what it buys is the one thing
-- #131 was missing, that all four properties are now statements about LF4.KSigma 16, so "within the
-- same dynamical model" is a fact about the corpus rather than a remark about two spaces being
-- isomorphic. IT DOES NOT IDENTIFY CV'S RECORD WRITE WITH THE RECORD LAYER'S OWN: recordStroke is a
-- base-dependent shift of the fibre read through an arena observable while RecordLayer.sigmaShift is a
-- constant translation of the record coordinate, and they are different maps. NO MEASURE PRESERVATION
-- IS CLAIMED: measurable_arenaEquiv says the identification is measurable, not that it carries
-- fsMeasure or epistemicMeasure anywhere, and the transported statements here are POINTWISE which is
-- why they need nothing more. AND THE CV ARENA API IS STILL FieldConfig-INDEXED: #133 also asks for
-- arenaObs, arenaDM, arenaKick and SupportedOn to be GENERALISED over the index type, which would let
-- the CV notions themselves be read on Sigma rather than transported wholesale - that is the difference
-- between "one arena" (this file) and "one API" (the rest of the row).
-- Foundational-triple.
/-- info: 'CSD.CV.measurable_arenaEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.measurable_arenaEquiv

/-- info: 'CSD.CV.continuous_arenaEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_arenaEquiv

/-- info: 'CSD.CV.measurable_fibredArenaEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.measurable_fibredArenaEquiv

/-- info: 'CSD.CV.sigmaRecordStroke_comm_sigmaFibredKick_twoWing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sigmaRecordStroke_comm_sigmaFibredKick_twoWing


-- THE TWO-WING CONE FROM THE FLOW'S OWN FACTORISATION (BACKLOG #139, taken the way CSD's own
-- foundations prefer - CV/TwoWingFactorisation.lean, 2026-10-11): TwoWingCone gets the wings' causal
-- separation from a SUPPLIED coupling graph, which left #131 with one arena and TWO DYNAMICS - the
-- cone from graphInteractingU, the Born weights and CHSH value from LF6.localDeisolationFlow, and
-- nothing relating them. CSD does not want two: CSD-CHARTER.md says "there is one flow and one
-- microstate", and the corpus gives the same discharge condition for Posit 1 and Posit 10, derive it
-- from the de-isolation dynamics. The fully principled route is one Hamiltonian generating both, which
-- is the H_int frontier (R-016) and has no cheap brick; THIS FILE TAKES THE REACHABLE FORM OF THE SAME
-- IDEA, dropping the second interaction and reading the separation off the measurement flow itself.
-- THE POINT: localFlowUnitary is reindex (vnUnitary 2 (x) vnUnitary 2) and
-- localDeisolation_factorises says the dilation is V_A (x) V_B, so THE MEASUREMENT INTERACTION IS
-- ALREADY A PRODUCT OF PER-WING UNITARIES. A product unitary has disjoint per-wing support and
-- disjoint supports commute, so the separation is a property of the MEASUREMENT, with NO GRAPH AND NO
-- PERIOD COUNT.
-- leftModes_two_two and rightModes_two_two: CompositeArena's mode blocks at K1 = K2 = 2 ARE
-- TwoWingCone's wing mode sets, so the two files are about the same regions and nothing has been
-- re-indexed between them (by decide). supportedOn_heisenberg_pow_of_factorised: THE EVOLVED
-- A-OBSERVABLE STAYS A-LOCAL AT EVERY POWER of a factorised flow - this is what replaces the cone,
-- there being no ball to grow because the B-factor acts trivially on an A-supported observable
-- (heisenberg_eq_of_disjoint) and the A-factor cannot leave A's modes. arenaObs_kick_of_factorised and
-- recordStroke_comm_kick_of_factorised: a B-wing intervention cannot steer A's reading or A's record
-- write AFTER ANY NUMBER OF APPLICATIONS of the measurement interaction, exactly.
-- supportedOn_wingAModes_leftOp and supportedOn_wingBModes_rightOp are non-vacuity through
-- CompositeArena's leftOp/rightOp.
-- WHAT THIS CHANGES FOR #131: it changes WHAT IS ASSUMED. The standing caveat is that adjacency is
-- SUPPLIED through E; here there is no E, and the separation follows from the measurement interaction
-- being a product over the wings - the assumption moves from "the graph has no A-B edge" to "the
-- apparatus couples each wing to its own pointer", a statement about the experiment rather than about
-- an auxiliary graph.
-- NOT claimed. IT IS STILL AN ASSUMPTION: localDeisolation_factorises holds BY CONSTRUCTION, LF6-A.3
-- having chosen a product dilation, so locality is still put in, just somewhere more physical -
-- deriving it is R-016 and nothing here touches that. WEAKER THAN A CONE, AND DELIBERATELY: a product
-- unitary gives STATIC locality (disjoint supports commute) and not a propagating bound with a
-- velocity, which is the right statement for one measurement since the question is whether the two
-- wings' records can influence each other; a propagating cone matters only for a dynamics that is NOT
-- a product, and TwoWingCone keeps the graded version for that case - neither file supersedes the
-- other. AND THE INDEX ALIGNMENT WITH LF6 IS CHECKED BUT NOT FORMALISED: jointDilEquiv regroups
-- ((sA,pA),(sB,pB)) to ((sA,sB),(pA,pB)) so the dilated space is four Fin 2 factors grouped per wing,
-- and FieldConfig 4 2 is four Fin 2 factors indexed by mode, and under modes 0,1 = (sysA, ptrA) and
-- 2,3 = (sysB, ptrB) the de-isolation's tensor split IS the wing mode split - which is why
-- wingAModes = {0,1} was the right choice. CARRYING localFlowUnitary ITSELF ACROSS THAT ALIGNMENT IS
-- BOOKKEEPING THIS FILE DOES NOT DO: the theorems are stated for ANY wing-factorised flow and
-- instantiated at leftOp/rightOp, NOT at localFlowUnitary, so "the de-isolation flow satisfies the
-- hypothesis" is a checked claim about index conventions and not a theorem. #131's two-dynamics gap is
-- therefore NARROWED, NOT CLOSED.
-- Foundational-triple.
/-- info: 'CSD.CV.leftModes_two_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.leftModes_two_two

/-- info: 'CSD.CV.rightModes_two_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rightModes_two_two

/-- info: 'CSD.CV.supportedOn_heisenberg_pow_of_factorised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.supportedOn_heisenberg_pow_of_factorised

/-- info: 'CSD.CV.arenaObs_kick_of_factorised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_kick_of_factorised

/-- info: 'CSD.CV.recordStroke_comm_kick_of_factorised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.recordStroke_comm_kick_of_factorised

/-- info: 'CSD.CV.supportedOn_wingAModes_leftOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.supportedOn_wingAModes_leftOp

/-- info: 'CSD.CV.supportedOn_wingBModes_rightOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.supportedOn_wingBModes_rightOp


-- THE DE-ISOLATION FLOW IS THE WING-FACTORISED FLOW (BACKLOG #139 SECOND HALF; CLOSES #131'S
-- TWO-DYNAMICS GAP - CV/DeisolationFactorised.lean, 2026-10-12): TwoWingFactorisation proved the cone
-- for ANY wing-factorised flow and instantiated it at CompositeArena's leftOp/rightOp, leaving the
-- index alignment with LF6 checked by hand and recorded as a claim about conventions. This file
-- formalises it, so "the cone comes from the measurement interaction" stops being a reading of two
-- index conventions and becomes a theorem.
-- THE ALIGNMENT: LF6.jointFlowEquiv is jointDilEquiv.trans finProdFinEquiv and jointDilEquiv's SOURCE
-- is (sys_A x ptr_A) x (sys_B x ptr_B) - per wing - so localFlowUnitary is a per-wing Kronecker
-- product wearing a Fin (4*4) label, while FieldConfig 4 2 is four two-level modes. The identification
-- is three steps: wingIndexEquiv (a two-mode configuration IS a (system, pointer) pair, piFinTwoEquiv),
-- wingSplitEquiv (CompositeArena's configSplit followed by that, per wing) and configFlowEquiv (the
-- whole way across, composing with jointFlowEquiv).
-- reindex_localFlowUnitary_eq_joinU: THE DE-ISOLATION FLOW, READ ON THE FOUR-MODE CONFIGURATION SPACE,
-- IS CompositeArena's PRODUCT UNITARY joinU wingU wingU - the jointFlowEquiv cancels against its own
-- inverse and what is left is the per-wing Kronecker product read through configSplit, which is exactly
-- what compositeReindex does, so the measurement interaction and the composite arena's product dynamics
-- are THE SAME MATRIX. joinU_wingU_eq_mul: and a product unitary is the product of its two wing
-- factors, so the de-isolation flow meets the hypothesis of TwoWingFactorisation's theorems, with
-- wingLeftU_mul_wingRightU_eq_reindex_localFlowUnitary chaining the two.
-- arenaObs_kick_deisolation and recordStroke_comm_kick_deisolation: A B-WING INTERVENTION CANNOT STEER
-- A'S READING OR A'S RECORD WRITE, AT EVERY POWER OF THE DE-ISOLATION FLOW. No coupling graph is
-- supplied and no period budget is tracked, because the interaction does not couple the wings at all.
-- WHAT THIS CLOSES: #131's two-dynamics gap. Causal separation and the Born/record/CHSH statements are
-- now about the SAME INTERACTION, localFlowUnitary, up to the index relabelling written out above - the
-- experiment no longer takes its causal structure from one dynamics and its statistics from another.
-- NOT claimed. LOCALITY IS STILL ASSUMED, JUST ONCE AND PHYSICALLY:
-- localDeisolation_factorises holds BY CONSTRUCTION, LF6-A.3 having chosen a product dilation, so what
-- is derived is "the cone follows from the product form" and NOT "the product form follows from
-- anything" - deriving that is R-016, untouched. ONE THREAD REMAINS, AND IT IS ABOUT THE PROJECTIVE
-- ACTION RATHER THAN ABOUT WHICH DYNAMICS: these statements are about arenaKick of the pulled-back
-- unitary on FieldArena 4 2, while LF6.localDeisolationFlow is localFlowUnitary acting on CPN (4*4),
-- and those agree up to ArenaIndexBridge's arenaEquiv - the identity
-- arenaKick (pullback) = arenaEquiv.symm o localDeisolationFlow o arenaEquiv is NOT PROVED HERE. It is
-- bookkeeping about a projective action with no choice left in it, and it is recorded on #139 rather
-- than claimed. AND STATIC, NOT PROPAGATING, inherited from TwoWingFactorisation: a product unitary
-- gives disjoint-support commutation and not a velocity, with TwoWingCone keeping the graded version
-- for a coupled dynamics.
-- Foundational-triple.
/-- info: 'CSD.CV.wingU_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.wingU_apply

/-- info: 'CSD.CV.reindex_localFlowUnitary_eq_joinU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.reindex_localFlowUnitary_eq_joinU

/-- info: 'CSD.CV.wingLeftU_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.wingLeftU_val

/-- info: 'CSD.CV.wingRightU_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.wingRightU_val

/-- info: 'CSD.CV.joinU_wingU_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.joinU_wingU_eq_mul

/-- info: 'CSD.CV.supportedOn_wingAModes_wingLeftU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.supportedOn_wingAModes_wingLeftU

/-- info: 'CSD.CV.supportedOn_wingBModes_wingRightU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.supportedOn_wingBModes_wingRightU

/-- info: 'CSD.CV.wingLeftU_mul_wingRightU_eq_reindex_localFlowUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.wingLeftU_mul_wingRightU_eq_reindex_localFlowUnitary

/-- info: 'CSD.CV.arenaObs_kick_deisolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_kick_deisolation

/-- info: 'CSD.CV.recordStroke_comm_kick_deisolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.recordStroke_comm_kick_deisolation


-- AND THE LAST THREAD, CLOSED (BACKLOG #131's final caveat - CV/DeisolationFactorised.lean, second
-- section, 2026-10-12): the cone theorems are about arenaKick of the pulled-back unitary on
-- FieldArena 4 2, while LF6.localDeisolationFlow acts on CPN (4*4). flowFieldSpaceEquiv is the
-- identification of the STATE SPACES aligned with the de-isolation's own wing split - NOT
-- ArenaIndexBridge's fieldSpaceEquiv, whose index change is an arbitrary Fintype.equivFinOfCardEq and
-- therefore carries no wing structure - and flowArenaEquiv is the induced arena identification through
-- Projectivization.congr. flowFieldSpaceEquiv_toEuclideanLin: the pulled-back unitary acts as the
-- de-isolation unitary through the identification, by a coordinate computation in which reindexing the
-- matrix and reindexing the vector cancel, the sum being reindexed by configFlowEquiv.
-- flowArenaEquiv_arenaKick: THE IDENTIFICATION INTERTWINES THE CV KICK WITH THE DE-ISOLATION FLOW, so
-- every statement proved about arenaKick (wingLeftU * wingRightU) is a statement about
-- LF6.localDeisolationFlow transported - the CV cone and the LF6 Born/record/CHSH statements are about
-- the SAME MAP, not merely the same space.
-- NOT claimed. This is bookkeeping about a projective action and contains no new physics; what it
-- removes is the last place where #131's conjunction rested on an unformalised identification. Two
-- things remain true of that row and neither is a gap in its mathematics: NO CAPSTONE CONJOINS THE
-- FIVE PROPERTIES, DELIBERATELY, because the author's instruction was that the existence claim not be
-- proved by packaging the desired conclusions as fields of a structure; and LOCALITY IS STILL ASSUMED
-- ONCE AND PHYSICALLY, localDeisolation_factorises holding by construction since LF6-A.3 chose a
-- product dilation, with deriving it being R-016.
-- Foundational-triple.
/-- info: 'CSD.CV.flowFieldSpaceEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.flowFieldSpaceEquiv_apply

/-- info: 'CSD.CV.flowFieldSpaceEquiv_toEuclideanLin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.flowFieldSpaceEquiv_toEuclideanLin

/-- info: 'CSD.CV.flowArenaEquiv_arenaKick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.flowArenaEquiv_arenaKick


-- THE CV ARENA API OVER AN ARBITRARY FINITE INDEX (BACKLOG #133 first deliverable -
-- CV/ArenaBridge.lean generalised in place, 2026-10-12): the rank-one density, the arena observable
-- and the unitary kick never used the mode structure of FieldConfig K N - only that the index is a
-- finite type with decidable equality - and keeping them special-cased is what made FieldArena K N and
-- LF4.CPN M two arenas with no shared vocabulary. GenArena is the generic arena and FieldArena K N is
-- its instance at the configuration space, so unitVec, dmVec, arenaDM, arenaObs and arenaKick now read
-- over any finite index and EVERY EXISTING STATEMENT ELSEWHERE IN THE CORPUS IS UNCHANGED: the full
-- build has zero downstream errors, which is what the row asked for when it said "with the old names
-- as abbreviations, so nothing downstream breaks".
-- arenaObs_kick_conj is the bridge identity stated index-generically, with the conjugation written out.
-- NOT claimed. SupportedOn IS NOT GENERALISED AND CANNOT BE: its content is that an operator does not
-- move the modes outside a region, which is a statement about the index BEING a function space, so the
-- statics and light-cone sections stay FieldConfig-indexed and that is not a gap. heisenberg IS ALSO
-- STILL FieldConfig-INDEXED (its companion lemmas are about mode support), which is why the bridge
-- identity splits in two - arenaObs_kick_conj generically and arenaObs_kick in heisenberg form at the
-- configuration space. AND THE TRANSPORT LEMMAS ARE NOT HERE: the row also asks for arenaObs_reindex
-- and arenaKick_reindex along an index equivalence, which is what would let a CV reading be carried
-- between arenas rather than merely stated over either; that is the row's remaining half.
-- Foundational-triple.
/-- info: 'CSD.CV.arenaObs_kick_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_kick_conj

-- BACKLOG #133: transport along an index equivalence (CV/ArenaIndexBridge.lean, CV/ArenaBridge.lean)

/-- info: 'CSD.CV.idxArenaEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.idxArenaEquiv

/-- info: 'CSD.CV.idxUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.idxUnitary

/-- info: 'CSD.CV.idxArenaEquiv_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.idxArenaEquiv_mk

/-- info: 'CSD.CV.idxArenaEquiv_eq_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.idxArenaEquiv_eq_mk

/-- info: 'CSD.CV.unitVec_idxSpaceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.unitVec_idxSpaceEquiv

/-- info: 'CSD.CV.dmVec_idxSpaceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dmVec_idxSpaceEquiv

/-- info: 'CSD.CV.arenaDM_idxArenaEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaDM_idxArenaEquiv

/-- info: 'CSD.CV.arenaObs_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_reindex

/-- info: 'CSD.CV.toEuclideanLin_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.toEuclideanLin_reindex

/-- info: 'CSD.CV.arenaKick_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaKick_reindex

/-- info: 'CSD.CV.arenaKick_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaKick_mk

/-- info: 'CSD.CV.arenaEquiv_eq_idxArenaEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaEquiv_eq_idxArenaEquiv

/-- info: 'CSD.CV.arenaObs_arenaEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_arenaEquiv

/-- info: 'CSD.CV.arenaKick_arenaEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaKick_arenaEquiv


/-! #183: the signal exchange — a two-site hop as a `FieldStructuredFlow`, exact transfer with phase `−i` at `τ_hop = πħ/2J`, the Rabi return at `2 τ_hop`, the receiver's readout `1` vs `0`, partial transfer before `τ_hop` (`CV/SignalExchange.lean`). -/

/-- info: 'CSD.CV.vacC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.vacC

/-- info: 'CSD.CV.excA' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.excA

/-- info: 'CSD.CV.excB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.excB

/-- info: 'CSD.CV.excA_ne_excB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.excA_ne_excB

/-- info: 'CSD.CV.vacC_ne_excA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.vacC_ne_excA

/-- info: 'CSD.CV.vacC_ne_excB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.vacC_ne_excB

/-- info: 'CSD.CV.msgConfig' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.msgConfig

/-- info: 'CSD.CV.msgConfig_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.msgConfig_zero

/-- info: 'CSD.CV.msgConfig_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.msgConfig_one

/-- info: 'CSD.CV.msgConfig_siteB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.msgConfig_siteB

/-- info: 'CSD.CV.hopX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopX

/-- info: 'CSD.CV.oneExc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.oneExc

/-- info: 'CSD.CV.hopX_mul_hopX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopX_mul_hopX

/-- info: 'CSD.CV.hopX_mul_oneExc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopX_mul_oneExc

/-- info: 'CSD.CV.single_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.single_conjTranspose

/-- info: 'CSD.CV.hopX_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopX_conjTranspose

/-- info: 'CSD.CV.hopGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopGen

/-- info: 'CSD.CV.hopGen_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopGen_skew

/-- info: 'CSD.CV.supportedOn_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.supportedOn_pair

/-- info: 'CSD.CV.hopFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopFlow

/-- info: 'CSD.CV.hopFlow_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopFlow_val

/-- info: 'CSD.CV.hopAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopAngle

/-- info: 'CSD.CV.smul_hopGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.smul_hopGen

/-- info: 'CSD.CV.hopFlow_val_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopFlow_val_eq

/-- info: 'CSD.CV.hopFlow_mulVec_excA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopFlow_mulVec_excA

/-- info: 'CSD.CV.hopFlow_mulVec_vacC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopFlow_mulVec_vacC

/-- info: 'CSD.CV.basisVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.basisVec

/-- info: 'CSD.CV.basisVec_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.basisVec_apply

/-- info: 'CSD.CV.basisVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.basisVec_ne_zero

/-- info: 'CSD.CV.msgPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.msgPoint

/-- info: 'CSD.CV.msgPoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.msgPoint_zero

/-- info: 'CSD.CV.msgPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.msgPoint_one

/-- info: 'CSD.CV.occB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occB

/-- info: 'CSD.CV.arenaObs_single_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_single_mk

/-- info: 'CSD.CV.toEuclideanLin_hopFlow_excA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.toEuclideanLin_hopFlow_excA

/-- info: 'CSD.CV.toEuclideanLin_hopFlow_vacC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.toEuclideanLin_hopFlow_vacC

/-- info: 'CSD.CV.norm_transferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_transferred

/-- info: 'CSD.CV.receiver_readout_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.receiver_readout_one

/-- info: 'CSD.CV.receiver_readout_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.receiver_readout_zero

/-- info: 'CSD.CV.hopTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopTime

/-- info: 'CSD.CV.roundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.roundTrip

/-- info: 'CSD.CV.hopTime_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopTime_pos

/-- info: 'CSD.CV.roundTrip_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.roundTrip_pos

/-- info: 'CSD.CV.hopAngle_hopTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopAngle_hopTime

/-- info: 'CSD.CV.hopAngle_roundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopAngle_roundTrip

/-- info: 'CSD.CV.transfer_at_hopTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transfer_at_hopTime

/-- info: 'CSD.CV.return_at_roundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.return_at_roundTrip

/-- info: 'CSD.CV.arenaFlow_hopTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaFlow_hopTime

/-- info: 'CSD.CV.arenaFlow_roundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaFlow_roundTrip

/-- info: 'CSD.CV.receiver_distinguishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.receiver_distinguishes

/-- info: 'CSD.CV.partial_transfer_before_hopTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.partial_transfer_before_hopTime

/-- info: 'CSD.CV.influence_of_message' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.influence_of_message

/-- info: 'CSD.CV.signal_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.signal_exchange


/-! #184: radar coordinates from two clock readings on the domain `τ₋ ≤ τ₊` — origin shift fixes the separation, unit rescaling is absorbed by the calibration constant, endpoint errors `≤ δ` give coordinate errors `≤ δ` and `≤ c₀ δ` (`CV/RadarCoordinates.lean`). -/

/-- info: 'CSD.CV.RadarReadings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings

/-- info: 'CSD.CV.RadarReadings.radarTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarTime

/-- info: 'CSD.CV.RadarReadings.radarSep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarSep

/-- info: 'CSD.CV.RadarReadings.radarDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarDist

/-- info: 'CSD.CV.RadarReadings.emit_le_radarTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.emit_le_radarTime

/-- info: 'CSD.CV.RadarReadings.radarTime_le_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarTime_le_ret

/-- info: 'CSD.CV.RadarReadings.radarSep_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarSep_nonneg

/-- info: 'CSD.CV.RadarReadings.radarSep_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarSep_eq_zero_iff

/-- info: 'CSD.CV.RadarReadings.radarDist_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarDist_nonneg

/-- info: 'CSD.CV.RadarReadings.radarTime_sub_radarSep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarTime_sub_radarSep

/-- info: 'CSD.CV.RadarReadings.radarTime_add_radarSep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarTime_add_radarSep

/-- info: 'CSD.CV.RadarReadings.ext_of_radar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.ext_of_radar

/-- info: 'CSD.CV.RadarReadings.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.shift

/-- info: 'CSD.CV.RadarReadings.radarTime_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarTime_shift

/-- info: 'CSD.CV.RadarReadings.radarSep_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarSep_shift

/-- info: 'CSD.CV.RadarReadings.radarDist_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarDist_shift

/-- info: 'CSD.CV.RadarReadings.rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.rescale

/-- info: 'CSD.CV.RadarReadings.radarTime_rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarTime_rescale

/-- info: 'CSD.CV.RadarReadings.radarSep_rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarSep_rescale

/-- info: 'CSD.CV.RadarReadings.radarDist_rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarDist_rescale

/-- info: 'CSD.CV.RadarReadings.radarDist_rescale_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarDist_rescale_eq

/-- info: 'CSD.CV.RadarReadings.abs_radarTime_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.abs_radarTime_sub_le

/-- info: 'CSD.CV.RadarReadings.abs_radarSep_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.abs_radarSep_sub_le

/-- info: 'CSD.CV.RadarReadings.abs_radarDist_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.abs_radarDist_sub_le

/-- info: 'CSD.CV.RadarReadings.radarSep_eq_of_duration_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarSep_eq_of_duration_eq

/-- info: 'CSD.CV.RadarReadings.ofDuration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.ofDuration

/-- info: 'CSD.CV.RadarReadings.radarSep_ofDuration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarSep_ofDuration

/-- info: 'CSD.CV.RadarReadings.radarSep_roundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radarSep_roundTrip

/-- info: 'CSD.CV.RadarReadings.radar_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.RadarReadings.radar_coordinates


/-! #190: the scheduled chain — the local hop on an edge supported on its edge, the edge flow in closed form, a `Schedule` of field-structured flows with its two-time law, the chain's schedule with visible edges, exact transfer with the accumulated phase `(−i)^m`, the receivers' readouts, and the graph distance on the path graph (`CV/ChainExchange.lean`). -/

/-- info: 'CSD.CV.swapHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.swapHop

/-- info: 'CSD.CV.swapProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.swapProj

/-- info: 'CSD.CV.swapHop_mul_swapHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.swapHop_mul_swapHop

/-- info: 'CSD.CV.swapHop_mul_swapProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.swapHop_mul_swapProj

/-- info: 'CSD.CV.swapHop_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.swapHop_conjTranspose

/-- info: 'CSD.CV.swapHop_supportedOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.swapHop_supportedOn

/-- info: 'CSD.CV.chainGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainGen

/-- info: 'CSD.CV.edgeFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.edgeFlow

/-- info: 'CSD.CV.edgeFlow_val_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.edgeFlow_val_eq

/-- info: 'CSD.CV.toEuclideanLin_edgeFlow_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.toEuclideanLin_edgeFlow_single

/-- info: 'CSD.CV.toEuclideanLin_edgeFlow_single_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.toEuclideanLin_edgeFlow_single_of_eq

/-- info: 'CSD.CV.edgeFlow_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.edgeFlow_transfer

/-- info: 'CSD.CV.FieldStructuredFlow.off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.FieldStructuredFlow.off

/-- info: 'CSD.CV.FieldStructuredFlow.flow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.FieldStructuredFlow.flow_zero

/-- info: 'CSD.CV.FieldStructuredFlow.off_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.FieldStructuredFlow.off_flow

/-- info: 'CSD.CV.Schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Schedule

/-- info: 'CSD.CV.Schedule.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Schedule.completed

/-- info: 'CSD.CV.Schedule.propagator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Schedule.propagator

/-- info: 'CSD.CV.Schedule.evolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Schedule.evolve

/-- info: 'CSD.CV.Schedule.evolve_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Schedule.evolve_self

/-- info: 'CSD.CV.Schedule.evolve_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Schedule.evolve_comp

/-- info: 'CSD.CV.Schedule.evolve_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Schedule.evolve_zero

/-- info: 'CSD.CV.Schedule.propagator_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Schedule.propagator_of_nonpos

/-- info: 'CSD.CV.Schedule.propagator_at_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Schedule.propagator_at_stage

/-- info: 'CSD.CV.chainSchedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainSchedule

/-- info: 'CSD.CV.chainSchedule_edges_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainSchedule_edges_of_lt

/-- info: 'CSD.CV.chainSchedule_edges_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainSchedule_edges_of_le

/-- info: 'CSD.CV.chain_transfer_completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chain_transfer_completed

/-- info: 'CSD.CV.chain_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chain_transfer

/-- info: 'CSD.CV.chain_transfer_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chain_transfer_last

/-- info: 'CSD.CV.propagator_vac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.propagator_vac

/-- info: 'CSD.CV.occAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAt

/-- info: 'CSD.CV.chainMsg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainMsg

/-- info: 'CSD.CV.chainMsgConfig_apply_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainMsgConfig_apply_of_ne

/-- info: 'CSD.CV.chainArenaFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainArenaFlow

/-- info: 'CSD.CV.chainReadout_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainReadout_one

/-- info: 'CSD.CV.chainReadout_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainReadout_zero

/-- info: 'CSD.CV.receiver_distinguishes_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.receiver_distinguishes_chain

/-- info: 'CSD.CV.excitation_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.excitation_position

/-- info: 'CSD.CV.pathGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pathGraph

/-- info: 'CSD.CV.mem_pathGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mem_pathGraph

/-- info: 'CSD.CV.chainSchedule_edges_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainSchedule_edges_subset

/-- info: 'CSD.CV.pathGraph_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pathGraph_one

/-- info: 'CSD.CV.mem_graphBall_pathGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mem_graphBall_pathGraph

/-- info: 'CSD.CV.graphDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.graphDist

/-- info: 'CSD.CV.graphDist_le_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.graphDist_le_of_mem

/-- info: 'CSD.CV.le_graphDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.le_graphDist

/-- info: 'CSD.CV.graphDist_pathGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.graphDist_pathGraph

/-- info: 'CSD.CV.scheduled_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.scheduled_chain


/-! #192: chronological precedence — the sub-relation of `CausalPrecedes` whose strict part demands a strictly later period, a partial order; distinct simultaneous events incomparable; the strict part excludes same-period transitions and is irreflexive and transitive; the chrono chain lengths and `chronoDist`, bounded by the elapsed periods and by `causalDist`, with the reverse triangle inequality (`CV/ChronoPrecedes.lean`). -/

/-- info: 'CSD.CV.ChronoPrecedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ChronoPrecedes

/-- info: 'CSD.CV.ChronoPrecedes.causalPrecedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ChronoPrecedes.causalPrecedes

/-- info: 'CSD.CV.chronoPrecedes_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoPrecedes_refl

/-- info: 'CSD.CV.chronoPrecedes_of_causalPrecedes_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoPrecedes_of_causalPrecedes_of_lt

/-- info: 'CSD.CV.chronoPrecedes_iff_of_time_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoPrecedes_iff_of_time_ne

/-- info: 'CSD.CV.not_chronoPrecedes_of_time_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.not_chronoPrecedes_of_time_eq

/-- info: 'CSD.CV.chronoPrecedes_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoPrecedes_trans

/-- info: 'CSD.CV.chronoPrecedes_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoPrecedes_antisymm

/-- info: 'CSD.CV.isPartialOrder_chronoPrecedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.isPartialOrder_chronoPrecedes

/-- info: 'CSD.CV.strictChrono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.strictChrono

/-- info: 'CSD.CV.mem_strictChrono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mem_strictChrono

/-- info: 'CSD.CV.time_lt_of_strictChrono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.time_lt_of_strictChrono

/-- info: 'CSD.CV.strictChrono_of_causalPrecedes_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.strictChrono_of_causalPrecedes_of_lt

/-- info: 'CSD.CV.strictChrono_le_strictPrecedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.strictChrono_le_strictPrecedes

/-- info: 'CSD.CV.isTrans_strictChrono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.isTrans_strictChrono

/-- info: 'CSD.CV.isIrrefl_strictChrono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.isIrrefl_strictChrono

/-- info: 'CSD.CV.time_add_le_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.time_add_le_of_chain

/-- info: 'CSD.CV.time_add_length_le_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.time_add_length_le_of_chain

/-- info: 'CSD.CV.chronoChainLengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoChainLengths

/-- info: 'CSD.CV.chronoChainLengths_le_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoChainLengths_le_elapsed

/-- info: 'CSD.CV.chronoChainLengths_subset_chainLengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoChainLengths_subset_chainLengths

/-- info: 'CSD.CV.bddAbove_chronoChainLengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.bddAbove_chronoChainLengths

/-- info: 'CSD.CV.chronoDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoDist

/-- info: 'CSD.CV.chronoDist_le_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoDist_le_elapsed

/-- info: 'CSD.CV.chronoDist_le_causalDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoDist_le_causalDist

/-- info: 'CSD.CV.zero_mem_chronoChainLengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.zero_mem_chronoChainLengths

/-- info: 'CSD.CV.one_mem_chronoChainLengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.one_mem_chronoChainLengths

/-- info: 'CSD.CV.nonempty_chronoChainLengths_of_chronoPrecedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.nonempty_chronoChainLengths_of_chronoPrecedes

/-- info: 'CSD.CV.chronoDist_mem_chronoChainLengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoDist_mem_chronoChainLengths

/-- info: 'CSD.CV.chronoDist_eq_zero_of_not_chronoPrecedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoDist_eq_zero_of_not_chronoPrecedes

/-- info: 'CSD.CV.chronoDist_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoDist_self

/-- info: 'CSD.CV.chronoDist_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoDist_pos_iff

/-- info: 'CSD.CV.chronoDist_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chronoDist_add_le


/-! #194: the detuned exchange — the carrier of the first internally activated write: `H(Δ) = J X + Δ n_B = (Δ/2) P + Ω Y` with `Y² = P`, the flow in closed form by two commuting closed-form exponentials, the detuned Rabi readout `(J/Ω)² sin²(Ωt/ħ)` with its loss `(Δ/2)²/Ω²` attained at the detuned hop time, the vacuum fixed, energy conservation on the carrier, the receiver's occupancy history and its time integral with the flow's group law and its derivative, and joint continuity of the arena density, observables and kicks by descent through `mk'` (`CV/DetunedExchange.lean`). -/

/-- info: 'CSD.CV.continuous_arenaDM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_arenaDM

/-- info: 'CSD.CV.continuous_arenaObs_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_arenaObs_prod

/-- info: 'CSD.CV.continuous_arenaObs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_arenaObs

/-- info: 'Continuous.arenaObs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Continuous.arenaObs

/-- info: 'CSD.CV.continuous_arenaKick_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_arenaKick_prod

/-- info: 'Continuous.arenaKick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Continuous.arenaKick

/-- info: 'CSD.CV.arenaKick_eq_smul'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaKick_eq_smul'

/-- info: 'CSD.CV.arenaKick_measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaKick_measurePreserving

/-- info: 'CSD.CV.arenaObs_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_add

/-- info: 'CSD.CV.arenaObs_real_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_real_smul

/-- info: 'CSD.CV.arenaObs_single_eq_momentMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_single_eq_momentMap

/-- info: 'CSD.CV.FieldStructuredFlow.flow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.FieldStructuredFlow.flow_zero

/-- info: 'CSD.CV.FieldStructuredFlow.arenaFlow_zero'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.FieldStructuredFlow.arenaFlow_zero'

/-- info: 'CSD.CV.FieldStructuredFlow.arenaFlow_measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.FieldStructuredFlow.arenaFlow_measurePreserving

/-- info: 'CSD.CV.occA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occA

/-- info: 'CSD.CV.zOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.zOp

/-- info: 'CSD.CV.oneExc_eq_occA_add_occB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.oneExc_eq_occA_add_occB

/-- info: 'CSD.CV.occB_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occB_conjTranspose

/-- info: 'CSD.CV.occA_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occA_conjTranspose

/-- info: 'CSD.CV.zOp_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.zOp_conjTranspose

/-- info: 'CSD.CV.single_mul_single_hop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.single_mul_single_hop

/-- info: 'CSD.CV.zOp_mul_zOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.zOp_mul_zOp

/-- info: 'CSD.CV.hopX_mul_zOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopX_mul_zOp

/-- info: 'CSD.CV.zOp_mul_hopX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.zOp_mul_hopX

/-- info: 'CSD.CV.oneExc_mul_oneExc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.oneExc_mul_oneExc

/-- info: 'CSD.CV.oneExc_mul_hopX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.oneExc_mul_hopX

/-- info: 'CSD.CV.oneExc_mul_zOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.oneExc_mul_zOp

/-- info: 'CSD.CV.zOp_mul_oneExc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.zOp_mul_oneExc

/-- info: 'CSD.CV.rabiFreq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rabiFreq

/-- info: 'CSD.CV.rabiFreq_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rabiFreq_sq

/-- info: 'CSD.CV.rabiFreq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rabiFreq_pos

/-- info: 'CSD.CV.le_rabiFreq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.le_rabiFreq

/-- info: 'CSD.CV.rabiFreq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rabiFreq_zero

/-- info: 'CSD.CV.div_rabiFreq_sq_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.div_rabiFreq_sq_le_one

/-- info: 'CSD.CV.div_rabiFreq_sq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.div_rabiFreq_sq_pos

/-- info: 'CSD.CV.one_sub_div_rabiFreq_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.one_sub_div_rabiFreq_sq

/-- info: 'CSD.CV.div_rabiFreq_sq_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.div_rabiFreq_sq_lt_one

/-- info: 'CSD.CV.rabiY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rabiY

/-- info: 'CSD.CV.rabiY_mul_oneExc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rabiY_mul_oneExc

/-- info: 'CSD.CV.oneExc_mul_rabiY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.oneExc_mul_rabiY

/-- info: 'CSD.CV.rabiY_mul_rabiY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rabiY_mul_rabiY

/-- info: 'CSD.CV.detunedH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedH

/-- info: 'CSD.CV.detunedH_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedH_conjTranspose

/-- info: 'CSD.CV.detunedH_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedH_eq

/-- info: 'CSD.CV.detunedGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedGen

/-- info: 'CSD.CV.detunedGen_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedGen_skew

/-- info: 'CSD.CV.detunedGen_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedGen_zero

/-- info: 'CSD.CV.continuous_detunedGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_detunedGen

/-- info: 'CSD.CV.detunedFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedFlow

/-- info: 'CSD.CV.detunedFlow_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedFlow_val

/-- info: 'CSD.CV.detunedFlow_val_zero_detuning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedFlow_val_zero_detuning

/-- info: 'CSD.CV.continuous_detunedFlowVal_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_detunedFlowVal_prod

/-- info: 'CSD.CV.continuous_detunedFlowVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_detunedFlowVal

/-- info: 'CSD.CV.continuous_detunedFlow_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_detunedFlow_prod

/-- info: 'CSD.CV.continuous_detunedFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_detunedFlow

/-- info: 'CSD.CV.hasDerivAt_detunedFlowVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_detunedFlowVal

/-- info: 'CSD.CV.dynPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dynPhase

/-- info: 'CSD.CV.rabiRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rabiRate

/-- info: 'CSD.CV.rabiAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rabiAngle

/-- info: 'CSD.CV.rabiRate_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rabiRate_pos

/-- info: 'CSD.CV.smul_detunedGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.smul_detunedGen

/-- info: 'CSD.CV.detunedFlow_val_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedFlow_val_eq

/-- info: 'CSD.CV.oneExc_apply_vacC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.oneExc_apply_vacC

/-- info: 'CSD.CV.rabiY_apply_vacC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rabiY_apply_vacC

/-- info: 'CSD.CV.oneExc_apply_excB_excA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.oneExc_apply_excB_excA

/-- info: 'CSD.CV.rabiY_apply_excB_excA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rabiY_apply_excB_excA

/-- info: 'CSD.CV.detunedFlow_apply_vacC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedFlow_apply_vacC

/-- info: 'CSD.CV.detunedFlow_apply_excB_excA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedFlow_apply_excB_excA

/-- info: 'CSD.CV.toEuclideanLin_detunedFlow_vacC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.toEuclideanLin_detunedFlow_vacC

/-- info: 'CSD.CV.detunedFlow_msgPoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedFlow_msgPoint_zero

/-- info: 'CSD.CV.norm_basisVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_basisVec

/-- info: 'CSD.CV.detunedFlow_isom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedFlow_isom

/-- info: 'CSD.CV.detuned_readout_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detuned_readout_one

/-- info: 'CSD.CV.detuned_readout_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detuned_readout_zero

/-- info: 'CSD.CV.detuned_readout_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detuned_readout_one_le

/-- info: 'CSD.CV.detunedHopTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedHopTime

/-- info: 'CSD.CV.rabiAngle_detunedHopTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rabiAngle_detunedHopTime

/-- info: 'CSD.CV.detuned_readout_one_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detuned_readout_one_peak

/-- info: 'CSD.CV.detuned_readout_one_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detuned_readout_one_lt_one

/-- info: 'CSD.CV.detunedH_commute_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedH_commute_flow

/-- info: 'CSD.CV.arenaObs_detunedH_arenaFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_detunedH_arenaFlow

/-- info: 'CSD.CV.arenaObs_detunedH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_detunedH

/-- info: 'CSD.CV.occHist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHist

/-- info: 'CSD.CV.occHist_eq_momentMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHist_eq_momentMap

/-- info: 'CSD.CV.occHist_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHist_nonneg

/-- info: 'CSD.CV.occHist_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHist_le_one

/-- info: 'CSD.CV.occHist_eq_heis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHist_eq_heis

/-- info: 'CSD.CV.continuous_occHist_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_occHist_prod

/-- info: 'CSD.CV.continuous_occHist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_occHist

/-- info: 'CSD.CV.occAccum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccum

/-- info: 'CSD.CV.occAccum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccum_zero

/-- info: 'CSD.CV.occAccum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccum_nonneg

/-- info: 'CSD.CV.occAccum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccum_le

/-- info: 'CSD.CV.occHist_arenaFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHist_arenaFlow

/-- info: 'CSD.CV.occAccum_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccum_add

/-- info: 'CSD.CV.hasDerivAt_occAccum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_occAccum

/-- info: 'CSD.CV.continuous_occAccum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_occAccum

/-- info: 'CSD.CV.continuous_occAccum_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_occAccum_prod

/-- info: 'CSD.CV.occHist_msgPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHist_msgPoint_one

/-- info: 'CSD.CV.occHist_msgPoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHist_msgPoint_zero

/-- info: 'CSD.CV.occHist_msgPoint_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHist_msgPoint_one_zero

/-- info: 'CSD.CV.occHist_msgPoint_one_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHist_msgPoint_one_pos

/-- info: 'CSD.CV.occAccum_msgPoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccum_msgPoint_zero

/-- info: 'CSD.CV.occAccum_msgPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccum_msgPoint_one


/-! #198: the two-site exchange with both sites detuned — `H = J X + Δ_A n_A + Δ_B n_B = H(Δ_B − Δ_A) + Δ_A P`, the flow as the sector phase times the detuned exchange in the difference, every observable commuting with `P` and the rays of both messages agreeing with the detuned exchange, the occupancies `(J/Ω')² sin²` at `B` and `1 − (J/Ω')² sin²` at `A` for message `1`, the vacuum fixed, the return of the carrier to `A` as a ray at the detuned round trip `πħ/Ω'` and at every multiple of it, and the occupancy history of `A` with its integral, continuous jointly in the ray and both detunings (`CV/TwoSiteDetuned.lean`). -/

/-- info: 'CSD.CV.arenaObs_occA_msgPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_occA_msgPoint_one

/-- info: 'CSD.CV.arenaObs_occA_msgPoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_occA_msgPoint_zero

/-- info: 'CSD.CV.arenaObs_occB_msgPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_occB_msgPoint_one

/-- info: 'CSD.CV.arenaObs_occB_msgPoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_occB_msgPoint_zero

/-- info: 'CSD.CV.arenaObs_oneExc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_oneExc_eq

/-- info: 'CSD.CV.arenaObs_oneExc_twoDetunedFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_oneExc_twoDetunedFlow

/-- info: 'CSD.CV.arenaObs_twoDetunedFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_twoDetunedFlow

/-- info: 'CSD.CV.commute_oneExc_detunedGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.commute_oneExc_detunedGen

/-- info: 'CSD.CV.commute_oneExc_detunedH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.commute_oneExc_detunedH

/-- info: 'CSD.CV.commute_oneExc_twoDetunedGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.commute_oneExc_twoDetunedGen

/-- info: 'CSD.CV.commute_sectorGen_detunedGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.commute_sectorGen_detunedGen

/-- info: 'CSD.CV.continuous_occAccumA_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_occAccumA_prod

/-- info: 'CSD.CV.continuous_occHistA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_occHistA

/-- info: 'CSD.CV.continuous_occHistA_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_occHistA_prod

/-- info: 'CSD.CV.continuous_twoDetunedFlow_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_twoDetunedFlow_prod

/-- info: 'CSD.CV.continuous_twoDetunedFlowVal_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_twoDetunedFlowVal_prod

/-- info: 'CSD.CV.continuous_twoDetunedGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.continuous_twoDetunedGen

/-- info: 'CSD.CV.detunedFlow_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedFlow_return

/-- info: 'CSD.CV.detunedRoundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedRoundTrip

/-- info: 'CSD.CV.detunedRoundTrip_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedRoundTrip_eq

/-- info: 'CSD.CV.detunedRoundTrip_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedRoundTrip_pos

/-- info: 'CSD.CV.detunedRoundTrip_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.detunedRoundTrip_zero

/-- info: 'CSD.CV.hasDerivAt_occAccumA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_occAccumA

/-- info: 'CSD.CV.hasDerivAt_twoDetunedFlowVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_twoDetunedFlowVal

/-- info: 'CSD.CV.mul_oneExc_apply_excA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mul_oneExc_apply_excA

/-- info: 'CSD.CV.mul_oneExc_apply_vacC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mul_oneExc_apply_vacC

/-- info: 'CSD.CV.occA_mul_oneExc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occA_mul_oneExc

/-- info: 'CSD.CV.occA_twoDetunedFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occA_twoDetunedFlow

/-- info: 'CSD.CV.occAccumA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccumA

/-- info: 'CSD.CV.occAccumA_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccumA_eq

/-- info: 'CSD.CV.occAccumA_msgPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccumA_msgPoint_one

/-- info: 'CSD.CV.occAccumA_msgPoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccumA_msgPoint_zero

/-- info: 'CSD.CV.occAccumA_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccumA_zero

/-- info: 'CSD.CV.occB_mul_oneExc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occB_mul_oneExc

/-- info: 'CSD.CV.occB_twoDetunedFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occB_twoDetunedFlow

/-- info: 'CSD.CV.occHistA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHistA

/-- info: 'CSD.CV.occHistA_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHistA_eq

/-- info: 'CSD.CV.occHistA_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHistA_le_one

/-- info: 'CSD.CV.occHistA_msgPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHistA_msgPoint_one

/-- info: 'CSD.CV.occHistA_msgPoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHistA_msgPoint_zero

/-- info: 'CSD.CV.occHistA_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHistA_nonneg

/-- info: 'CSD.CV.oneExc_apply_excA_excA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.oneExc_apply_excA_excA

/-- info: 'CSD.CV.oneExc_apply_ne_excA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.oneExc_apply_ne_excA

/-- info: 'CSD.CV.oneExc_commute_detunedFlowVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.oneExc_commute_detunedFlowVal

/-- info: 'CSD.CV.oneExc_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.oneExc_conjTranspose

/-- info: 'CSD.CV.oneExc_mul_occA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.oneExc_mul_occA

/-- info: 'CSD.CV.oneExc_mul_occB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.oneExc_mul_occB

/-- info: 'CSD.CV.rabiAngle_detunedRoundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rabiAngle_detunedRoundTrip

/-- info: 'CSD.CV.sectorGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sectorGen

/-- info: 'CSD.CV.sectorGen_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sectorGen_skew

/-- info: 'CSD.CV.sectorPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sectorPhase

/-- info: 'CSD.CV.sectorPhase_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sectorPhase_commute

/-- info: 'CSD.CV.sectorPhase_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sectorPhase_eq

/-- info: 'CSD.CV.sectorPhase_mul_apply_excA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sectorPhase_mul_apply_excA

/-- info: 'CSD.CV.sectorPhase_mul_apply_vacC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sectorPhase_mul_apply_vacC

/-- info: 'CSD.CV.sectorPhase_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sectorPhase_unitary

/-- info: 'CSD.CV.toEuclideanLin_detunedFlow_roundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.toEuclideanLin_detunedFlow_roundTrip

/-- info: 'CSD.CV.two_site_detuned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.two_site_detuned

/-- info: 'CSD.CV.twoDetuned_readout_A_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetuned_readout_A_one

/-- info: 'CSD.CV.twoDetuned_readout_A_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetuned_readout_A_zero

/-- info: 'CSD.CV.twoDetuned_readout_B_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetuned_readout_B_one

/-- info: 'CSD.CV.twoDetuned_readout_B_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetuned_readout_B_zero

/-- info: 'CSD.CV.twoDetuned_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetuned_return

/-- info: 'CSD.CV.twoDetuned_return_nsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetuned_return_nsmul

/-- info: 'CSD.CV.twoDetuned_return_occA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetuned_return_occA

/-- info: 'CSD.CV.twoDetuned_return_occB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetuned_return_occB

/-- info: 'CSD.CV.twoDetunedFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedFlow

/-- info: 'CSD.CV.twoDetunedFlow_apply_vacC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedFlow_apply_vacC

/-- info: 'CSD.CV.twoDetunedFlow_arenaFlow_msgPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedFlow_arenaFlow_msgPoint_one

/-- info: 'CSD.CV.twoDetunedFlow_isom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedFlow_isom

/-- info: 'CSD.CV.twoDetunedFlow_msgPoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedFlow_msgPoint_zero

/-- info: 'CSD.CV.twoDetunedFlow_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedFlow_val

/-- info: 'CSD.CV.twoDetunedFlow_val_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedFlow_val_eq

/-- info: 'CSD.CV.twoDetunedGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedGen

/-- info: 'CSD.CV.twoDetunedGen_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedGen_eq

/-- info: 'CSD.CV.twoDetunedGen_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedGen_skew

/-- info: 'CSD.CV.twoDetunedGen_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedGen_zero_left

/-- info: 'CSD.CV.twoDetunedH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedH

/-- info: 'CSD.CV.twoDetunedH_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedH_conjTranspose

/-- info: 'CSD.CV.twoDetunedH_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedH_eq

/-- info: 'CSD.CV.twoDetunedH_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedH_zero_left


/-! #199 (carrier side, strengthening #198 in place): group laws of both accumulated occupancies along the two-site flow, their bounds, energy conservation of `J⟨X⟩ + Δ_A n_A + Δ_B n_B`, and the applied-form continuity lemmas `Continuous.occAccumA`/`Continuous.occAccum` (`CV/TwoSiteDetuned.lean`). -/

/-- info: 'CSD.CV.occHistA_arenaFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHistA_arenaFlow

/-- info: 'CSD.CV.occAccumA_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccumA_add

/-- info: 'CSD.CV.occHist_twoDetunedFlow_arenaFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occHist_twoDetunedFlow_arenaFlow

/-- info: 'CSD.CV.occAccum_twoDetuned_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccum_twoDetuned_add

/-- info: 'CSD.CV.occAccumA_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccumA_nonneg

/-- info: 'CSD.CV.occAccumA_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.occAccumA_le

/-- info: 'CSD.CV.twoDetunedH_commute_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.twoDetunedH_commute_flow

/-- info: 'CSD.CV.arenaObs_twoDetunedH_arenaFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_twoDetunedH_arenaFlow

/-- info: 'CSD.CV.arenaObs_twoDetunedH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_twoDetunedH

/-- info: 'Continuous.occAccumA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Continuous.occAccumA

/-- info: 'Continuous.occAccum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Continuous.occAccum


/-! #203: geometry across several paths — walk schedules (hop-or-wait steps, exact transfer along any legal walk with phase `(−i)^hops`, readouts, composition with a wait between, a repeated closed walk reading the same every cycle, relabelling the stations) and three stations with two routes (travel-time data, raw and corrected radar separation, the corrected one always symmetric, the raw one symmetric iff the net detector delays agree, the triangle inequality up to the relay delay, the metric axioms with free relays, relabelling invariance; the network's routes realised as walks arriving at the operational travel time; round trips closed and reproducible; and three explicit networks where it is not a metric) (`CV/WalkSchedule.lean`, `CV/ThreeStation.lean`). -/

/-- info: 'CSD.CV.Step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Step

/-- info: 'CSD.CV.Step.next' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Step.next

/-- info: 'CSD.CV.Step.isHop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Step.isHop

/-- info: 'CSD.CV.Step.flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Step.flow

/-- info: 'CSD.CV.Step.map' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Step.map

/-- info: 'CSD.CV.walkPos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walkPos

/-- info: 'CSD.CV.walkPos_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walkPos_append

/-- info: 'CSD.CV.hopCount' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopCount

/-- info: 'CSD.CV.hopCount_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopCount_append

/-- info: 'CSD.CV.IsWalk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.IsWalk

/-- info: 'CSD.CV.isWalk_cons_hop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.isWalk_cons_hop

/-- info: 'CSD.CV.isWalk_cons_wait' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.isWalk_cons_wait

/-- info: 'CSD.CV.isWalk_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.isWalk_append

/-- info: 'CSD.CV.isWalk_replicate_wait' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.isWalk_replicate_wait

/-- info: 'CSD.CV.walkPos_replicate_wait' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walkPos_replicate_wait

/-- info: 'CSD.CV.hopCount_replicate_wait' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopCount_replicate_wait

/-- info: 'CSD.CV.walkSchedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walkSchedule

/-- info: 'CSD.CV.walkSchedule_τ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walkSchedule_τ

/-- info: 'CSD.CV.walkSchedule_stage_cons_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walkSchedule_stage_cons_zero

/-- info: 'CSD.CV.walkSchedule_stage_cons_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walkSchedule_stage_cons_succ

/-- info: 'CSD.CV.Schedule.completed_succ_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Schedule.completed_succ_of_shift

/-- info: 'CSD.CV.walkSchedule_completed_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walkSchedule_completed_cons

/-- info: 'CSD.CV.toEuclideanLin_step_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.toEuclideanLin_step_flow

/-- info: 'CSD.CV.walk_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walk_transfer

/-- info: 'CSD.CV.walkArenaFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walkArenaFlow

/-- info: 'CSD.CV.excPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.excPoint

/-- info: 'CSD.CV.walkReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walkReadout

/-- info: 'CSD.CV.walkReadout_arrival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walkReadout_arrival

/-- info: 'CSD.CV.walk_compose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walk_compose

/-- info: 'CSD.CV.walk_transfer_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walk_transfer_append

/-- info: 'CSD.CV.cycles' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cycles

/-- info: 'CSD.CV.cycles_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cycles_succ

/-- info: 'CSD.CV.length_cycles' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.length_cycles

/-- info: 'CSD.CV.isWalk_cycles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.isWalk_cycles

/-- info: 'CSD.CV.take_cycles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.take_cycles

/-- info: 'CSD.CV.walkPos_take_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walkPos_take_cycle

/-- info: 'CSD.CV.walkReadout_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walkReadout_cycle

/-- info: 'CSD.CV.Step.next_map' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Step.next_map

/-- info: 'CSD.CV.walkPos_map' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walkPos_map

/-- info: 'CSD.CV.hopCount_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopCount_map

/-- info: 'CSD.CV.isWalk_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.isWalk_map

/-- info: 'CSD.CV.length_map_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.length_map_step

/-- info: 'CSD.CV.walk_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.walk_schedules

/-- info: 'CSD.CV.TravelData' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData

/-- info: 'CSD.CV.TravelData.rawRoundTrip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.rawRoundTrip

/-- info: 'CSD.CV.TravelData.rawSep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.rawSep

/-- info: 'CSD.CV.TravelData.correctedSep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.correctedSep

/-- info: 'CSD.CV.TravelData.rawSep_eq_correctedSep_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.rawSep_eq_correctedSep_add

/-- info: 'CSD.CV.TravelData.correctedSep_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.correctedSep_nonneg

/-- info: 'CSD.CV.TravelData.correctedSep_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.correctedSep_comm

/-- info: 'CSD.CV.TravelData.rawSep_comm_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.rawSep_comm_iff

/-- info: 'CSD.CV.TravelData.correctedSep_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.correctedSep_self

/-- info: 'CSD.CV.TravelData.correctedSep_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.correctedSep_pos

/-- info: 'CSD.CV.TravelData.correctedSep_eq_travel_of_reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.correctedSep_eq_travel_of_reciprocal

/-- info: 'CSD.CV.TravelData.RelayBound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.RelayBound

/-- info: 'CSD.CV.TravelData.correctedSep_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.correctedSep_triangle

/-- info: 'CSD.CV.TravelData.correctedSep_triangle_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.correctedSep_triangle_of_free

/-- info: 'CSD.CV.TravelData.correctedSep_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.correctedSep_metric

/-- info: 'CSD.CV.TravelData.comap' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.comap

/-- info: 'CSD.CV.TravelData.correctedSep_comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.correctedSep_comap

/-- info: 'CSD.CV.TravelData.rawSep_comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.TravelData.rawSep_comap

/-- info: 'CSD.CV.third' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.third

/-- info: 'CSD.CV.third_ne_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.third_ne_left

/-- info: 'CSD.CV.third_ne_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.third_ne_right

/-- info: 'CSD.CV.ThreeStation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation

/-- info: 'CSD.CV.ThreeStation.directRoute' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.directRoute

/-- info: 'CSD.CV.ThreeStation.directLen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.directLen

/-- info: 'CSD.CV.ThreeStation.relayRoute' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.relayRoute

/-- info: 'CSD.CV.ThreeStation.relayLen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.relayLen

/-- info: 'CSD.CV.ThreeStation.travel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.travel

/-- info: 'CSD.CV.ThreeStation.route' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.route

/-- info: 'CSD.CV.ThreeStation.directRoute_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.directRoute_spec

/-- info: 'CSD.CV.ThreeStation.relayRoute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.relayRoute_spec

/-- info: 'CSD.CV.ThreeStation.route_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.route_spec

/-- info: 'CSD.CV.ThreeStation.route_arrival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.route_arrival

/-- info: 'CSD.CV.ThreeStation.toTravelData' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.toTravelData

/-- info: 'CSD.CV.ThreeStation.travel_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.travel_self

/-- info: 'CSD.CV.ThreeStation.travel_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.travel_pos

/-- info: 'CSD.CV.ThreeStation.relayBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.relayBound

/-- info: 'CSD.CV.ThreeStation.triangle_of_free_relays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.triangle_of_free_relays

/-- info: 'CSD.CV.ThreeStation.metric_of_free_relays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.metric_of_free_relays

/-- info: 'CSD.CV.ThreeStation.roundTripWalk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.roundTripWalk

/-- info: 'CSD.CV.ThreeStation.roundTrip_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.roundTrip_spec

/-- info: 'CSD.CV.ThreeStation.roundTrip_reception' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.roundTrip_reception

/-- info: 'CSD.CV.ThreeStation.roundTrip_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.roundTrip_return

/-- info: 'CSD.CV.ThreeStation.roundTrip_reproducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.roundTrip_reproducible

/-- info: 'CSD.CV.slowResponder' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.slowResponder

/-- info: 'CSD.CV.rawSep_not_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rawSep_not_symmetric

/-- info: 'CSD.CV.slowDirect' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.slowDirect

/-- info: 'CSD.CV.ThreeStation.fixedData' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ThreeStation.fixedData

/-- info: 'CSD.CV.fixedRoute_not_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.fixedRoute_not_triangle

/-- info: 'CSD.CV.slowRelay' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.slowRelay

/-- info: 'CSD.CV.relayDelay_breaks_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.relayDelay_breaks_triangle

/-- info: 'CSD.CV.relayDelay_within_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.relayDelay_within_bound

/-- info: 'CSD.CV.three_station_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.three_station_geometry


/-! #205 first brick: the two cones compared on the chain — the hop has norm one, a stage's Lieb–Robinson velocity is `4e|J/ħ|`, `v_LR · τ_hop = 2πe` with `17 < 2πe < 18`, the arrival inside the cone and after it opens, one-stage suppression only beyond 18 sites, and the same couplings as one flow on `n` edges with a slope `n/2` to `n` times a stage's (`CV/ConeComparison.lean`). -/

/-- info: 'CSD.CV.norm_swapProj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_swapProj_le

/-- info: 'CSD.CV.norm_swapHop_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_swapHop_le

/-- info: 'CSD.CV.one_le_norm_swapHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.one_le_norm_swapHop

/-- info: 'CSD.CV.norm_swapHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_swapHop

/-- info: 'CSD.CV.norm_chainGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_chainGen

/-- info: 'CSD.CV.lrVelocity_edgeFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.lrVelocity_edgeFlow

/-- info: 'CSD.CV.hopVelocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hopVelocity

/-- info: 'CSD.CV.coneRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.coneRatio

/-- info: 'CSD.CV.coneRatio_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.coneRatio_pos

/-- info: 'CSD.CV.lrVelocity_mul_hopTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.lrVelocity_mul_hopTime

/-- info: 'CSD.CV.lrVelocity_eq_coneRatio_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.lrVelocity_eq_coneRatio_mul

/-- info: 'CSD.CV.seventeen_lt_coneRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.seventeen_lt_coneRatio

/-- info: 'CSD.CV.coneRatio_lt_eighteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.coneRatio_lt_eighteen

/-- info: 'CSD.CV.arrival_eq_coneRatio_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arrival_eq_coneRatio_mul

/-- info: 'CSD.CV.arrival_mem_lrCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arrival_mem_lrCone

/-- info: 'CSD.CV.lrTime_lt_arrival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.lrTime_lt_arrival

/-- info: 'CSD.CV.lr_bound_one_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.lr_bound_one_stage

/-- info: 'CSD.CV.pathFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pathFlow

/-- info: 'CSD.CV.pathFlow_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pathFlow_edges

/-- info: 'CSD.CV.card_pathGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.card_pathGraph

/-- info: 'CSD.CV.fst_ne_snd_of_mem_pathGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.fst_ne_snd_of_mem_pathGraph

/-- info: 'CSD.CV.norm_sum_entries_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_sum_entries_le

/-- info: 'CSD.CV.sum_entries_swapHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sum_entries_swapHop

/-- info: 'CSD.CV.flipAt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.flipAt

/-- info: 'CSD.CV.flipAt_flipAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.flipAt_flipAt

/-- info: 'CSD.CV.flipAt_moved_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.flipAt_moved_iff

/-- info: 'CSD.CV.card_moved_mul_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.card_moved_mul_two

/-- info: 'CSD.CV.pathHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pathHop

/-- info: 'CSD.CV.sum_pathFlow_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sum_pathFlow_piece

/-- info: 'CSD.CV.lrVelocity_pathFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.lrVelocity_pathFlow

/-- info: 'CSD.CV.norm_pathHop_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_pathHop_le

/-- info: 'CSD.CV.sum_entries_pathHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sum_entries_pathHop

/-- info: 'CSD.CV.half_le_norm_pathHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.half_le_norm_pathHop

/-- info: 'CSD.CV.pathFlow_lrVelocity_mul_hopTime_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pathFlow_lrVelocity_mul_hopTime_bounds

/-- info: 'CSD.CV.cone_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cone_comparison


/-! #213: a local Lieb–Robinson velocity — one step of the iteration through the interaction picture, the bound `2‖A‖‖B‖ max(|Y|,1) (4Δγt)^d/d!` by induction over edge paths, the velocity `8eΔγ`, the arena and record light cones and the separated influence re-derived at the local rate, and on the chain `v_loc · τ_hop = 8πe` for every length (`CV/LocalLiebRobinson.lean`). -/

/-- info: 'CSD.CV.edgesTouching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.edgesTouching

/-- info: 'CSD.CV.mem_edgesTouching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mem_edgesTouching

/-- info: 'CSD.CV.DegreeLE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.DegreeLE

/-- info: 'CSD.CV.card_edgesTouching_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.card_edgesTouching_le

/-- info: 'CSD.CV.disjoint_edge_of_mem_edgesTouching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.disjoint_edge_of_mem_edgesTouching

/-- info: 'CSD.CV.conjTranspose_sum_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.conjTranspose_sum_eq_neg

/-- info: 'CSD.CV.norm_commutator_step_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_commutator_step_le

/-- info: 'CSD.CV.localRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.localRate

/-- info: 'CSD.CV.localRate_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.localRate_nonneg

/-- info: 'CSD.CV.norm_commutator_local_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_commutator_local_le

/-- info: 'CSD.CV.localLRVelocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.localLRVelocity

/-- info: 'CSD.CV.localRate_pow_div_factorial_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.localRate_pow_div_factorial_le

/-- info: 'CSD.CV.arenaObs_kick_sub_le_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_kick_sub_le_commutator

/-- info: 'CSD.CV.lightcone_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.lightcone_local

/-- info: 'CSD.CV.record_lightcone_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.record_lightcone_local

/-- info: 'CSD.CV.record_influence_le_of_separated_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.record_influence_le_of_separated_local

/-- info: 'CSD.CV.degreeLE_pathGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.degreeLE_pathGraph

/-- info: 'CSD.CV.pathFlow_piece_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pathFlow_piece_skew

/-- info: 'CSD.CV.norm_pathFlow_piece_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_pathFlow_piece_le

/-- info: 'CSD.CV.localLRVelocity_chain_mul_hopTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.localLRVelocity_chain_mul_hopTime

/-- info: 'CSD.CV.localLRVelocity_lt_lrVelocity_pathFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.localLRVelocity_lt_lrVelocity_pathFlow

/-- info: 'CSD.CV.norm_commutator_pathFlow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_commutator_pathFlow_le

/-- info: 'CSD.CV.local_lieb_robinson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.local_lieb_robinson


-- DiracClockChain (BACKLOG #249, 2026-10-30): a lattice Dirac chain carrying a two-level internal clock -
-- exact modes, time dilation with its error, the group velocity and the lattice's preferred frame.
/-- info: 'CSD.CV.dispE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dispE

/-- info: 'CSD.CV.vRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.vRel

/-- info: 'CSD.CV.levelClockRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelClockRate

/-- info: 'CSD.CV.dispE_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dispE_sq

/-- info: 'CSD.CV.dispE_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dispE_pos

/-- info: 'CSD.CV.le_dispE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.le_dispE

/-- info: 'CSD.CV.abs_le_dispE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_le_dispE

/-- info: 'CSD.CV.clockRate_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.clockRate_zero

/-- info: 'CSD.CV.div_dispE_eq_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.div_dispE_eq_sqrt

/-- info: 'CSD.CV.vRel_div_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.vRel_div_eq

/-- info: 'CSD.CV.sq_vRel_div_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sq_vRel_div_le_one

/-- info: 'CSD.CV.abs_vRel_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_vRel_lt

/-- info: 'CSD.CV.div_dispE_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.div_dispE_mono

/-- info: 'CSD.CV.clockRate_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.clockRate_mem

/-- info: 'CSD.CV.abs_clockRate_div_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_clockRate_div_sub_le

/-- info: 'CSD.CV.hasDerivAt_dispE_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_dispE_lattice

/-- info: 'CSD.CV.lattice_dilation_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.lattice_dilation_defect

/-- info: 'CSD.CV.abs_groupVel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_groupVel_le

/-- info: 'CSD.CV.diracSx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.diracSx

/-- info: 'CSD.CV.diracSz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.diracSz

/-- info: 'CSD.CV.diracHam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.diracHam

/-- info: 'CSD.CV.diracHam_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.diracHam_apply_eq_zero

/-- info: 'CSD.CV.diracHam_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.diracHam_isHermitian

/-- info: 'CSD.CV.latticeAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeAngle

/-- info: 'CSD.CV.planeWave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.planeWave

/-- info: 'CSD.CV.planeWave_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.planeWave_add_one

/-- info: 'CSD.CV.planeWave_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.planeWave_sub_one

/-- info: 'CSD.CV.hop_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hop_factor

/-- info: 'CSD.CV.modeS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeS

/-- info: 'CSD.CV.diracMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.diracMode

/-- info: 'CSD.CV.diracHam_mulVec_diracMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.diracHam_mulVec_diracMode

/-- info: 'CSD.CV.hasDerivAt_diracMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_diracMode

/-- info: 'CSD.CV.clock_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.clock_phase

/-- info: 'CSD.CV.dirac_clock_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dirac_clock_chain


-- DiracPacket (BACKLOG #250, 2026-10-30): a localised packet on the Dirac chain - it moves at the group
-- velocity, stays localised, and carries the dilated clock.
/-- info: 'CSD.CV.norm_sum_phase_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_sum_phase_sub_le

/-- info: 'CSD.CV.bandE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.bandE

/-- info: 'CSD.CV.groupVel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.groupVel

/-- info: 'CSD.CV.hasDerivAt_bandE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_bandE

/-- info: 'CSD.CV.abs_groupVel_le'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_groupVel_le'

/-- info: 'CSD.CV.abs_bandE_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_bandE_sub_le

/-- info: 'CSD.CV.groupVel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.groupVel_eq

/-- info: 'CSD.CV.le_bandE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.le_bandE

/-- info: 'CSD.CV.abs_groupVel_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_groupVel_sub_le

/-- info: 'CSD.CV.abs_bandE_step_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_bandE_step_sub_le

/-- info: 'CSD.CV.angleZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.angleZ

/-- info: 'CSD.CV.latticeAngle_intCast_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeAngle_intCast_sin

/-- info: 'CSD.CV.dispE_modeS_intCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dispE_modeS_intCast

/-- info: 'CSD.CV.modeSpin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeSpin

/-- info: 'CSD.CV.diracMode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.diracMode_eq

/-- info: 'CSD.CV.chainInner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainInner

/-- info: 'CSD.CV.sum_toCircle_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sum_toCircle_mul

/-- info: 'CSD.CV.chainInner_planeWave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainInner_planeWave

/-- info: 'CSD.CV.transMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transMul

/-- info: 'CSD.CV.transPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transPhase

/-- info: 'CSD.CV.transMul_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transMul_mode

/-- info: 'CSD.CV.packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.packet

/-- info: 'CSD.CV.hasDerivAt_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_packet

/-- info: 'CSD.CV.NoWrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.NoWrap

/-- info: 'CSD.CV.Distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.Distinct

/-- info: 'CSD.CV.noWrap_distinct_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.noWrap_distinct_of_window

/-- info: 'CSD.CV.chainInner_sum_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainInner_sum_left

/-- info: 'CSD.CV.chainInner_sum_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainInner_sum_right

/-- info: 'CSD.CV.transMul_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transMul_sum

/-- info: 'CSD.CV.spinOverlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinOverlap

/-- info: 'CSD.CV.transWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transWeight

/-- info: 'CSD.CV.star_exp_neg_I_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.star_exp_neg_I_mul

/-- info: 'CSD.CV.transPhase_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transPhase_packet

/-- info: 'CSD.CV.vgLip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.vgLip

/-- info: 'CSD.CV.angleZ_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.angleZ_succ

/-- info: 'CSD.CV.driftError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.driftError

/-- info: 'CSD.CV.transPhase_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transPhase_drift

/-- info: 'CSD.CV.norm_transPhase_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_transPhase_ge

/-- info: 'CSD.CV.clockOverlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.clockOverlap

/-- info: 'CSD.CV.clockWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.clockWeight

/-- info: 'CSD.CV.clockOverlap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.clockOverlap_eq

/-- info: 'CSD.CV.clockError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.clockError

/-- info: 'CSD.CV.clockOverlap_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.clockOverlap_rate

/-- info: 'CSD.CV.dirac_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dirac_packet

-- DiracContinuum (BACKLOG #260, 2026-10-31): the controlled continuum limit J = c/(2a), theta = ap -
-- band energy, drift velocity and the clock against the drift velocity, uniform O(a^2).
/-- info: 'CSD.CV.scaledHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.scaledHop

/-- info: 'CSD.CV.scaledMom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.scaledMom

/-- info: 'CSD.CV.scaledE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.scaledE

/-- info: 'CSD.CV.scaledV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.scaledV

/-- info: 'CSD.CV.scaledClock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.scaledClock

/-- info: 'CSD.CV.scaledE_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.scaledE_eq

/-- info: 'CSD.CV.two_mul_scaledHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.two_mul_scaledHop

/-- info: 'CSD.CV.abs_dispE_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_dispE_sub_le

/-- info: 'CSD.CV.hasDerivAt_dispE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_dispE

/-- info: 'CSD.CV.hasDerivAt_div_dispE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_div_dispE

/-- info: 'CSD.CV.abs_div_dispE_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_div_dispE_sub_le

/-- info: 'CSD.CV.abs_cos_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_cos_sub_one_le

/-- info: 'CSD.CV.abs_scaledMom_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_scaledMom_sub_le

/-- info: 'CSD.CV.abs_scaledE_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_scaledE_sub_le

/-- info: 'CSD.CV.scaledV_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.scaledV_eq

/-- info: 'CSD.CV.abs_scaledV_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_scaledV_sub_le

/-- info: 'CSD.CV.scaledClock_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.scaledClock_mem

/-- info: 'CSD.CV.scaled_clock_dilation_sq_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.scaled_clock_dilation_sq_error_le

/-- info: 'CSD.CV.scaled_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.scaled_limit

/-- info: 'CSD.CV.scaled_clock_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.scaled_clock_limit

-- #261 first brick (2026-10-31): the band's curvature 4J^2/mu (cubic term removed) and the packet's
-- drift in physical units with the spacing-independent constant c^2/mu.
/-- info: 'CSD.CV.groupVelDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.groupVelDeriv

/-- info: 'CSD.CV.hasDerivAt_groupVel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_groupVel

/-- info: 'CSD.CV.groupVel_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.groupVel_sq_le

/-- info: 'CSD.CV.abs_groupVelDeriv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_groupVelDeriv_le

/-- info: 'CSD.CV.sq_mul_vgLip_scaledHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sq_mul_vgLip_scaledHop

/-- info: 'CSD.CV.abs_scaledV_sub_scaledV_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_scaledV_sub_scaledV_le

/-- info: 'CSD.CV.abs_scaledE_step_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_scaledE_step_sub_le

/-- info: 'CSD.CV.vgLip_scaledHop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.vgLip_scaledHop_step

/-- info: 'CSD.CV.driftError_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.driftError_scaled

/-- info: 'CSD.CV.transPhase_drift_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transPhase_drift_scaled

-- DiracPacketLimit (BACKLOG #261, 2026-10-31): the weight sum bounded by the norm, normalised
-- packets, the initial localisation, and the drift on a ring of fixed physical length.
/-- info: 'CSD.CV.spinSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinSlope

/-- info: 'CSD.CV.hasDerivAt_spinSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_spinSlope

/-- info: 'CSD.CV.abs_spinSlope_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_spinSlope_sub_le

/-- info: 'CSD.CV.spin_align' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spin_align

/-- info: 'CSD.CV.spinOverlap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinOverlap_eq

/-- info: 'CSD.CV.spinNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinNorm

/-- info: 'CSD.CV.sq_spinNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sq_spinNorm

/-- info: 'CSD.CV.spinNorm_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinNorm_pos

/-- info: 'CSD.CV.modeNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeNorm

/-- info: 'CSD.CV.modeNorm_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeNorm_pos

/-- info: 'CSD.CV.clockWeight_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.clockWeight_self

/-- info: 'CSD.CV.chainInner_packet_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainInner_packet_self

/-- info: 'CSD.CV.norm_transWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_transWeight_le

/-- info: 'CSD.CV.sum_filter_succ_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sum_filter_succ_mul_le

/-- info: 'CSD.CV.sum_norm_transWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sum_norm_transWeight_le

/-- info: 'CSD.CV.norm_exp_I_mul_ofReal_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_exp_I_mul_ofReal_mul

/-- info: 'CSD.CV.norm_transPhase_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_transPhase_le

/-- info: 'CSD.CV.driftError_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.driftError_le

/-- info: 'CSD.CV.unitAmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.unitAmp

/-- info: 'CSD.CV.norm_unitAmp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_unitAmp_mul

/-- info: 'CSD.CV.chainInner_packet_unitAmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainInner_packet_unitAmp

/-- info: 'CSD.CV.spinCos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinCos

/-- info: 'CSD.CV.one_sub_le_spinCos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.one_sub_le_spinCos

/-- info: 'CSD.CV.transWeight_unitAmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transWeight_unitAmp

/-- info: 'CSD.CV.re_transPhase_unitAmp_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.re_transPhase_unitAmp_ge

/-- info: 'CSD.CV.filter_succ_Ico' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.filter_succ_Ico

/-- info: 'CSD.CV.flat_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.flat_sums

/-- info: 'CSD.CV.norm_mul_norm_div_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_mul_norm_div_sub_le

/-- info: 'CSD.CV.ringPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ringPacket

/-- info: 'CSD.CV.limitErr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.limitErr

/-- info: 'CSD.CV.tendsto_limitErr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.tendsto_limitErr

/-- info: 'CSD.CV.angleZ_div_spacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.angleZ_div_spacing

/-- info: 'CSD.CV.dirac_packet_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dirac_packet_limit

/-- info: 'CSD.CV.ringPacket_localised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ringPacket_localised

/-- info: 'CSD.CV.flat_packet_localised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.flat_packet_localised

-- DiracDevice (BACKLOG #262, 2026-11-01): one device carrying both clock levels under one
-- Hamiltonian, its position and its clock reading bounded together in the scaled limit.
/-- info: 'CSD.CV.level_align' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.level_align

/-- info: 'CSD.CV.levelCoherence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelCoherence

/-- info: 'CSD.CV.levelWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelWeight

/-- info: 'CSD.CV.levelCoherence_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelCoherence_eq

/-- info: 'CSD.CV.levelError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelError

/-- info: 'CSD.CV.levelCoherence_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelCoherence_rate

/-- info: 'CSD.CV.levelWeight_unitAmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelWeight_unitAmp

/-- info: 'CSD.CV.levelMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelMass

/-- info: 'CSD.CV.deviceHam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.deviceHam

/-- info: 'CSD.CV.devicePacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.devicePacket

/-- info: 'CSD.CV.deviceHam_mulVec_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.deviceHam_mulVec_apply

/-- info: 'CSD.CV.hasDerivAt_devicePacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_devicePacket

/-- info: 'CSD.CV.deviceNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.deviceNorm

/-- info: 'CSD.CV.deviceTrans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.deviceTrans

/-- info: 'CSD.CV.deviceCoherence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.deviceCoherence

/-- info: 'CSD.CV.star_sqrt_two_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.star_sqrt_two_inv

/-- info: 'CSD.CV.device_observables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.device_observables

/-- info: 'CSD.CV.levelWeight_unitAmp_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelWeight_unitAmp_bounds

/-- info: 'CSD.CV.abs_vRel_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_vRel_sub_le

/-- info: 'CSD.CV.levelError_scaled_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelError_scaled_le

/-- info: 'CSD.CV.dirac_device' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dirac_device

-- DiracDevice sharp rate (BACKLOG #272, 2026-11-01): the splitting moves as |s² − s₀²|(μ₁ − μ₀)/(2μ₀²).
/-- info: 'CSD.CV.abs_levelClockRate_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_levelClockRate_sub_le

/-- info: 'CSD.CV.abs_sq_sub_sq_scaled_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_sq_sub_sq_scaled_le

/-- info: 'CSD.CV.abs_sq_sub_sq_scaled_le_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_sq_sub_sq_scaled_le_or

/-- info: 'CSD.CV.levelCoherence_rate_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelCoherence_rate_sharp


-- DiracMassless (BACKLOG #278 first landing, 2026-11-02): massless messengers on the Dirac chain --
-- exactly parallel spinors, drift at c cos(ap0), an error rate c k a (D + k) vanishing with the spacing.
/-- info: 'CSD.CV.bandE_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.bandE_zero

/-- info: 'CSD.CV.abs_bandE_zero_step_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_bandE_zero_step_sub_le

/-- info: 'CSD.CV.spinNorm_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinNorm_zero

/-- info: 'CSD.CV.spinNorm_zero_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinNorm_zero_pos

/-- info: 'CSD.CV.modeNorm_zero_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeNorm_zero_pos

/-- info: 'CSD.CV.spinOverlap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinOverlap_zero

/-- info: 'CSD.CV.spinCos_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinCos_zero

/-- info: 'CSD.CV.norm_transWeight_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_transWeight_zero_le

/-- info: 'CSD.CV.sum_norm_transWeight_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sum_norm_transWeight_zero_le

/-- info: 'CSD.CV.norm_transPhase_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_transPhase_zero_le

/-- info: 'CSD.CV.transPhase_drift_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transPhase_drift_zero

/-- info: 'CSD.CV.driftErrorZero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.driftErrorZero_le

/-- info: 'CSD.CV.norm_unitAmp_mul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_unitAmp_mul_zero

/-- info: 'CSD.CV.chainInner_packet_unitAmp_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainInner_packet_unitAmp_zero

/-- info: 'CSD.CV.transWeight_unitAmp_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transWeight_unitAmp_zero

/-- info: 'CSD.CV.re_transPhase_unitAmp_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.re_transPhase_unitAmp_zero

/-- info: 'CSD.CV.tendsto_masslessErr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.tendsto_masslessErr

/-- info: 'CSD.CV.c_mul_cos_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.c_mul_cos_mem

/-- info: 'CSD.CV.dirac_massless_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dirac_massless_limit

/-- info: 'CSD.CV.flat_massless_localised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.flat_massless_localised


-- SigmaSlicing (BACKLOG #285 (ii), Σ records, 2026-11-03): the ontic order of spacelike writes.
/-- info: 'CSD.CV.fibredFlow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.fibredFlow_add

/-- info: 'CSD.CV.base_flow_strokeSnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.base_flow_strokeSnd

/-- info: 'CSD.CV.sigma_record_write_order_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sigma_record_write_order_indep

/-- info: 'CSD.CV.sigma_record_kick_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sigma_record_kick_order

/-! #376 (the author's programme, obligation UO-16): product rays of two carriers over arbitrary index types — the density of a product ray is the Kronecker product, the expectation of A ⊗ B factors, a product unitary acts factor by factor, and exp (t (X ⊗ 1 + 1 ⊗ Y)) = exp (t X) ⊗ exp (t Y). Product rays only (`CV/ProductRay.lean`). -/

/-- info: 'CSD.CV.prodVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.prodVec

/-- info: 'CSD.CV.prodVec_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.prodVec_apply

/-- info: 'CSD.CV.prodVec_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.prodVec_smul_smul

/-- info: 'CSD.CV.norm_prodVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_prodVec

/-- info: 'CSD.CV.prodVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.prodVec_ne_zero

/-- info: 'CSD.CV.prodRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.prodRay

/-- info: 'CSD.CV.prodRay_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.prodRay_mk

/-- info: 'CSD.CV.arenaDM_prodRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaDM_prodRay

/-- info: 'CSD.CV.im_trace_arenaDM_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.im_trace_arenaDM_mul

/-- info: 'CSD.CV.arenaObs_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_kronecker

/-- info: 'CSD.CV.arenaObs_kronecker_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_kronecker_one

/-- info: 'CSD.CV.arenaObs_one_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaObs_one_kronecker

/-- info: 'CSD.CV.kronecker_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.kronecker_isHermitian

/-- info: 'CSD.CV.kronU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.kronU

/-- info: 'CSD.CV.kronU_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.kronU_val

/-- info: 'CSD.CV.toEuclideanLin_kronU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.toEuclideanLin_kronU

/-- info: 'CSD.CV.arenaKick_kronU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arenaKick_kronU

/-- info: 'CSD.CV.exp_smul_kronecker_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.exp_smul_kronecker_one

/-- info: 'CSD.CV.exp_smul_one_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.exp_smul_one_kronecker

/-- info: 'CSD.CV.exp_smul_kronecker_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.exp_smul_kronecker_add

/-! #294 (the author's programme, milestone M7, obligation UO-17): the lattice Dirac Hamiltonian in `d` dimensions (`CV/DiracLatticeD.lean`). -/

/-- info: 'CSD.CV.cliffordSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cliffordSymbol

/-- info: 'CSD.CV.sNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sNorm

/-- info: 'CSD.CV.dispE_sNorm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dispE_sNorm_sq

/-- info: 'CSD.CV.cliffordSymbol_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cliffordSymbol_mul_self

/-- info: 'CSD.CV.mul_cliffordSymbol_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mul_cliffordSymbol_add

/-- info: 'CSD.CV.cliffordSymbol_mulVec_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cliffordSymbol_mulVec_mode

/-- info: 'CSD.CV.cliffordMode_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cliffordMode_ne_zero

/-- info: 'CSD.CV.latticeDiracHam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeDiracHam

/-- info: 'CSD.CV.latticeDiracHam_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeDiracHam_apply_eq_zero

/-- info: 'CSD.CV.latticeDiracHam_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeDiracHam_isHermitian

/-- info: 'CSD.CV.planeWaveD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.planeWaveD

/-- info: 'CSD.CV.planeWaveD_add_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.planeWaveD_add_single

/-- info: 'CSD.CV.planeWaveD_sub_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.planeWaveD_sub_single

/-- info: 'CSD.CV.planeWaveD_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.planeWaveD_ne_zero

/-- info: 'CSD.CV.spinorWave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinorWave

/-- info: 'CSD.CV.modeSD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeSD

/-- info: 'CSD.CV.latticeDiracHam_mulVec_spinorWave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeDiracHam_mulVec_spinorWave

/-- info: 'CSD.CV.diracModeD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.diracModeD

/-- info: 'CSD.CV.latticeDiracHam_mulVec_diracModeD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeDiracHam_mulVec_diracModeD

/-- info: 'CSD.CV.diracModeD_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.diracModeD_ne_zero

/-- info: 'CSD.CV.diracSy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.diracSy

/-- info: 'CSD.CV.pauli' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pauli

/-- info: 'CSD.CV.pauli_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pauli_isHermitian

/-- info: 'CSD.CV.pauli_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pauli_mul_self

/-- info: 'CSD.CV.pauli_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pauli_anticomm

/-- info: 'CSD.CV.cliffordOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cliffordOne

/-- info: 'CSD.CV.cliffordTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cliffordTwo

/-- info: 'CSD.CV.cliffordThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cliffordThree

/-- info: 'CSD.CV.latticeDiracHam_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeDiracHam_one

/-- info: 'CSD.CV.lattice_dirac_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.lattice_dirac_d

/-! #295 (the author's programme, milestone M7, obligation UO-17): the lattice's preferred directions (`CV/DiracAnisotropy.lean`). -/

/-- info: 'CSD.CV.sNorm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sNorm_sq

/-- info: 'CSD.CV.sNorm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sNorm_nonneg

/-- info: 'CSD.CV.abs_le_sNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_le_sNorm

/-- info: 'CSD.CV.sNorm_le_sum_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sNorm_le_sum_abs

/-- info: 'CSD.CV.abs_le_dispE_sNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_le_dispE_sNorm

/-- info: 'CSD.CV.abs_dispE_sNorm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_dispE_sNorm_sub_le

/-- info: 'CSD.CV.abs_div_dispE_sNorm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_div_dispE_sNorm_sub_le

/-- info: 'CSD.CV.sinS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sinS

/-- info: 'CSD.CV.latticeED' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeED

/-- info: 'CSD.CV.groupVelD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.groupVelD

/-- info: 'CSD.CV.latticeED_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeED_sq

/-- info: 'CSD.CV.latticeED_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeED_nonneg

/-- info: 'CSD.CV.modeSD_eq_sinS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeSD_eq_sinS

/-- info: 'CSD.CV.hasDerivAt_latticeED' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_latticeED

/-- info: 'CSD.CV.sum_groupVelD_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sum_groupVelD_sq_le

/-- info: 'CSD.CV.sNorm_groupVelD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sNorm_groupVelD_le

/-- info: 'CSD.CV.sq_vRel_sNorm_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sq_vRel_sNorm_div

/-- info: 'CSD.CV.lattice_dilation_defect_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.lattice_dilation_defect_d

/-- info: 'CSD.CV.massless_groupSpeed_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.massless_groupSpeed_defect

/-- info: 'CSD.CV.sq_sub_le_sin_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sq_sub_le_sin_sq

/-- info: 'CSD.CV.abs_sin_pow_four_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_sin_pow_four_sub_le

/-- info: 'CSD.CV.abs_sin_ratio_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_sin_ratio_sub_le

/-- info: 'CSD.CV.massless_anisotropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.massless_anisotropy

/-- info: 'CSD.CV.scaledVelD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.scaledVelD

/-- info: 'CSD.CV.contVelD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.contVelD

/-- info: 'CSD.CV.abs_scaledVelD_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_scaledVelD_sub_le

/-- info: 'CSD.CV.contVelD_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.contVelD_map

/-- info: 'CSD.CV.rotation_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.rotation_residue

/-! #296, first part (the author's plan of 2026-11-18, workstream S, Task 8; milestone M7, obligation UO-17): packets on the lattice in `d` dimensions (`CV/DiracPacketD.lean`). -/

/-- info: 'CSD.CV.castZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.castZ

/-- info: 'CSD.CV.angleZD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.angleZD

/-- info: 'CSD.CV.modeSD_castZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeSD_castZ

/-- info: 'CSD.CV.dispE_modeSD_castZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.dispE_modeSD_castZ

/-- info: 'CSD.CV.angleZD_add_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.angleZD_add_single

/-- info: 'CSD.CV.sum_star_planeWave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sum_star_planeWave

/-- info: 'CSD.CV.sum_star_planeWaveD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sum_star_planeWaveD

/-- info: 'CSD.CV.chainInnerD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainInnerD

/-- info: 'CSD.CV.chainInnerD_spinorWave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainInnerD_spinorWave

/-- info: 'CSD.CV.chainInnerD_sum_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainInnerD_sum_left

/-- info: 'CSD.CV.chainInnerD_sum_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainInnerD_sum_right

/-- info: 'CSD.CV.transMulD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transMulD

/-- info: 'CSD.CV.transPhaseD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transPhaseD

/-- info: 'CSD.CV.transMulD_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transMulD_sum

/-- info: 'CSD.CV.transMulD_spinorWave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transMulD_spinorWave

/-- info: 'CSD.CV.modeSpinD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeSpinD

/-- info: 'CSD.CV.diracModeD_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.diracModeD_eq

/-- info: 'CSD.CV.packetD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.packetD

/-- info: 'CSD.CV.hasDerivAt_packetD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_packetD

/-- info: 'CSD.CV.NoWrapD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.NoWrapD

/-- info: 'CSD.CV.DistinctD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.DistinctD

/-- info: 'CSD.CV.noWrapD_distinctD_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.noWrapD_distinctD_of_box

/-- info: 'CSD.CV.spinOverlapD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinOverlapD

/-- info: 'CSD.CV.transWeightD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transWeightD

/-- info: 'CSD.CV.transPhaseD_packetD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transPhaseD_packetD

/-- info: 'CSD.CV.chainInnerD_packetD_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainInnerD_packetD_self

/-- info: 'CSD.CV.abs_groupVelD_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_groupVelD_sub_le

/-- info: 'CSD.CV.stepErrD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.stepErrD

/-- info: 'CSD.CV.abs_latticeED_step_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_latticeED_step_sub_le

/-- info: 'CSD.CV.driftErrorD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.driftErrorD

/-- info: 'CSD.CV.transPhaseD_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transPhaseD_drift

/-- info: 'CSD.CV.norm_transPhaseD_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_transPhaseD_ge

/-! #296, second part (the author's plan of 2026-11-18, workstream S, Task 8; milestone M7, obligation UO-17): the weight of a packet outside a box of sites (`CV/DiracPacketBoxD.lean`). -/

/-- info: 'CSD.CV.siteWeightD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.siteWeightD

/-- info: 'CSD.CV.siteWeightD_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.siteWeightD_nonneg

/-- info: 'CSD.CV.regionWeightD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD

/-- info: 'CSD.CV.regionWeightD_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_nonneg

/-- info: 'CSD.CV.regionWeightD_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_mono

/-- info: 'CSD.CV.re_chainInnerD_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.re_chainInnerD_self

/-- info: 'CSD.CV.sum_siteWeightD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sum_siteWeightD

/-- info: 'CSD.CV.regionWeightD_add_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_add_compl

/-- info: 'CSD.CV.slabD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.slabD

/-- info: 'CSD.CV.mem_slabD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mem_slabD

/-- info: 'CSD.CV.regionWeightD_compl_piFinset_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_compl_piFinset_le

/-- info: 'CSD.CV.transPhaseD_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transPhaseD_eq_sum

/-- info: 'CSD.CV.regionWeightD_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_mul_le

/-- info: 'CSD.CV.regionWeightD_compl_box_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_compl_box_le

/-- info: 'CSD.CV.le_regionWeightD_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.le_regionWeightD_box

/-- info: 'CSD.CV.re_star_mul_ge_of_norm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.re_star_mul_ge_of_norm_sub_le

/-- info: 'CSD.CV.movedDirD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.movedDirD

/-- info: 'CSD.CV.norm_movedDirD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_movedDirD

/-- info: 'CSD.CV.re_movedDirD_transPhaseD_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.re_movedDirD_transPhaseD_ge

/-- info: 'CSD.CV.regionWeightD_packetD_compl_box_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_packetD_compl_box_le

/-- info: 'CSD.CV.le_regionWeightD_packetD_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.le_regionWeightD_packetD_box

/-! #296, third part (Task 8; milestone M7, obligation UO-17): the box of arcs about a packet (`CV/DiracPacketArcD.lean`). -/

/-- info: 'CSD.CV.arcSideD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arcSideD

/-- info: 'CSD.CV.mem_arcSideD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mem_arcSideD

/-- info: 'CSD.CV.re_le_of_notMem_arcSideD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.re_le_of_notMem_arcSideD

/-- info: 'CSD.CV.re_star_exp_mul_toCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.re_star_exp_mul_toCircle

/-- info: 'CSD.CV.mem_arcSideD_expI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mem_arcSideD_expI

/-- info: 'CSD.CV.arcBoxD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.arcBoxD

/-- info: 'CSD.CV.mem_arcBoxD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.mem_arcBoxD

/-- info: 'CSD.CV.regionWeightD_compl_arcBoxD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_compl_arcBoxD_le

/-- info: 'CSD.CV.le_regionWeightD_arcBoxD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.le_regionWeightD_arcBoxD

/-- info: 'CSD.CV.movedBoxD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.movedBoxD

/-- info: 'CSD.CV.regionWeightD_packetD_compl_movedBoxD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_packetD_compl_movedBoxD_le

/-- info: 'CSD.CV.le_regionWeightD_packetD_movedBoxD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.le_regionWeightD_packetD_movedBoxD

/-! #296, fourth part (Task 8; milestone M7, obligation UO-17): the mode spinors of a Clifford family, norm and overlap (`CV/DiracSpinorD.lean`). -/

/-- info: 'CSD.CV.spinExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinExp

/-- info: 'CSD.CV.spinExp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinExp_apply

/-- info: 'CSD.CV.spinExp_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinExp_one

/-- info: 'CSD.CV.spinExp_mul_right_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinExp_mul_right_fix

/-- info: 'CSD.CV.spinExp_mul_left_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinExp_mul_left_fix

/-- info: 'CSD.CV.spinExp_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinExp_conjTranspose

/-- info: 'CSD.CV.cliffordSymbol_add_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cliffordSymbol_add_add

/-- info: 'CSD.CV.cliffordSymbol_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cliffordSymbol_isHermitian

/-- info: 'CSD.CV.cliffordSymbol_mul_add_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cliffordSymbol_mul_add_mul

/-- info: 'CSD.CV.spinExp_cliffordSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinExp_cliffordSymbol

/-- info: 'CSD.CV.cliffordSpinor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.cliffordSpinor

/-- info: 'CSD.CV.star_cliffordSpinor_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.star_cliffordSpinor_dotProduct

/-- info: 'CSD.CV.star_cliffordSpinor_dotProduct_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.star_cliffordSpinor_dotProduct_self

/-- info: 'CSD.CV.re_star_cliffordSpinor_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.re_star_cliffordSpinor_dotProduct

/-- info: 'CSD.CV.re_star_cliffordSpinor_dotProduct_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.re_star_cliffordSpinor_dotProduct_ge

/-! #296, fifth part (Task 8; milestone M7, obligation UO-17): a normalised packet in its moving box, the bound as a number (`CV/DiracPacketLimitD.lean`). -/

/-- info: 'CSD.CV.star_dotProduct_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.star_dotProduct_self_eq

/-- info: 'CSD.CV.norm_star_dotProduct_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_star_dotProduct_le

/-- info: 'CSD.CV.ofReal_mul_inv_sqrt_mul_inv_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.ofReal_mul_inv_sqrt_mul_inv_sqrt

/-- info: 'CSD.CV.modeNormSqD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeNormSqD

/-- info: 'CSD.CV.alignDefect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.alignDefect

/-- info: 'CSD.CV.alignDefect_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.alignDefect_scaled

/-- info: 'CSD.CV.modeNormSqD_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeNormSqD_ge

/-- info: 'CSD.CV.modeNormSqD_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.modeNormSqD_pos

/-- info: 'CSD.CV.two_mul_le_sqrt_modeNormSqD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.two_mul_le_sqrt_modeNormSqD

/-- info: 'CSD.CV.spinOverlapD_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinOverlapD_eq

/-- info: 'CSD.CV.spinOverlapD_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.spinOverlapD_self

/-- info: 'CSD.CV.norm_spinOverlapD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_spinOverlapD_le

/-- info: 'CSD.CV.re_spinOverlapD_succ_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.re_spinOverlapD_succ_ge

/-- info: 'CSD.CV.unitAmpD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.unitAmpD

/-- info: 'CSD.CV.pairSumD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pairSumD

/-- info: 'CSD.CV.pow_card_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pow_card_pos

/-- info: 'CSD.CV.chainInnerD_packetD_unitAmpD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainInnerD_packetD_unitAmpD

/-- info: 'CSD.CV.transWeightD_unitAmpD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transWeightD_unitAmpD

/-- info: 'CSD.CV.norm_transWeightD_unitAmpD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_transWeightD_unitAmpD_le

/-- info: 'CSD.CV.re_transWeightD_unitAmpD_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.re_transWeightD_unitAmpD_ge

/-- info: 'CSD.CV.transPhaseD_packetD_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transPhaseD_packetD_zero

/-- info: 'CSD.CV.re_transPhaseD_unitAmpD_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.re_transPhaseD_unitAmpD_ge

/-- info: 'CSD.CV.driftErrorD_unitAmpD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.driftErrorD_unitAmpD_le

/-- info: 'CSD.CV.regionWeightD_unitPacket_compl_movedBoxD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_unitPacket_compl_movedBoxD_le

/-- info: 'CSD.CV.boxWindowD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.boxWindowD

/-- info: 'CSD.CV.card_boxWindowD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.card_boxWindowD

/-- info: 'CSD.CV.filter_succ_boxWindowD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.filter_succ_boxWindowD

/-- info: 'CSD.CV.card_filter_succ_boxWindowD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.card_filter_succ_boxWindowD

/-- info: 'CSD.CV.flatAmpD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.flatAmpD

/-- info: 'CSD.CV.flatAmpD_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.flatAmpD_nonneg

/-- info: 'CSD.CV.card_boxWindowD_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.card_boxWindowD_pos

/-- info: 'CSD.CV.sum_flatAmpD_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sum_flatAmpD_sq

/-- info: 'CSD.CV.pairSumD_flatAmpD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.pairSumD_flatAmpD

/-- info: 'CSD.CV.regionWeightD_flatPacket_compl_movedBoxD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_flatPacket_compl_movedBoxD_le

/-! #296, sixth part (Task 8; milestone M7, obligation UO-17): the drift of a flat packet from the width of its window (`CV/DiracPacketWindowD.lean`). -/

/-- info: 'CSD.CV.windowStepErrD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.windowStepErrD

/-- info: 'CSD.CV.stepErrD_le_windowStepErrD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.stepErrD_le_windowStepErrD

/-- info: 'CSD.CV.windowStepErrD_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.windowStepErrD_nonneg

/-- info: 'CSD.CV.two_pi_div_mul_windowStepErrD_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.two_pi_div_mul_windowStepErrD_scaled

/-- info: 'CSD.CV.regionWeightD_flatPacket_compl_movedBoxD_le_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_flatPacket_compl_movedBoxD_le_window

/-! #296: the drift rate's limit along the family of lattices (`CV/DiracPacketWindowD.lean`). -/

/-- info: 'CSD.CV.tendsto_two_pi_div_mul_windowStepErrD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.tendsto_two_pi_div_mul_windowStepErrD

/-! #296, seventh part (Task 8): the two-level clock on a packet in d dimensions (`CV/DiracClockPacketD.lean`). -/

/-- info: 'CSD.CV.levelSpinOverlapD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelSpinOverlapD

/-- info: 'CSD.CV.levelCoherenceD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelCoherenceD

/-- info: 'CSD.CV.levelWeightD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelWeightD

/-- info: 'CSD.CV.levelCoherenceD_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelCoherenceD_eq

/-- info: 'CSD.CV.levelErrorD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelErrorD

/-- info: 'CSD.CV.levelCoherenceD_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelCoherenceD_rate

/-- info: 'CSD.CV.star_symbol_add_mulVec_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.star_symbol_add_mulVec_dotProduct

/-- info: 'CSD.CV.star_cliffordSpinor_dotProduct_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.star_cliffordSpinor_dotProduct_levels

/-- info: 'CSD.CV.levelSpinOverlapD_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelSpinOverlapD_eq

/-- info: 'CSD.CV.levelSpinOverlapD_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelSpinOverlapD_pos

/-- info: 'CSD.CV.deviceHamD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.deviceHamD

/-- info: 'CSD.CV.devicePacketD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.devicePacketD

/-- info: 'CSD.CV.deviceHamD_mulVec_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.deviceHamD_mulVec_apply

/-- info: 'CSD.CV.hasDerivAt_devicePacketD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_devicePacketD

/-- info: 'CSD.CV.deviceCoherenceD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.deviceCoherenceD

/-- info: 'CSD.CV.deviceCoherenceD_devicePacketD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.deviceCoherenceD_devicePacketD

/-! #296, eighth part (Task 8): the clock's dilation in d dimensions (`CV/DiracClockDilationD.lean`). -/

/-- info: 'CSD.CV.latticeED_sub_eq_levelClockRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeED_sub_eq_levelClockRate

/-- info: 'CSD.CV.levelClockRateD_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelClockRateD_mem

/-- info: 'CSD.CV.levelClockRateD_dilation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelClockRateD_dilation

/-- info: 'CSD.CV.groupVelD_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.groupVelD_sq_mul

/-- info: 'CSD.CV.sq_div_latticeED' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sq_div_latticeED

/-- info: 'CSD.CV.abs_levelClockRateD_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_levelClockRateD_sub_le

/-- info: 'CSD.CV.levelErrorD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelErrorD_le

/-- info: 'CSD.CV.levelCoherenceD_rate_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelCoherenceD_rate_width

/-- info: 'CSD.CV.schrHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrHop

/-- info: 'CSD.CV.latticeSchrHam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeSchrHam

/-- info: 'CSD.CV.latticeSchrHam_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeSchrHam_apply_eq_zero

/-- info: 'CSD.CV.latticeSchrHam_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeSchrHam_isHermitian

/-- info: 'CSD.CV.schrE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrE

/-- info: 'CSD.CV.exp_add_exp_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.exp_add_exp_neg

/-- info: 'CSD.CV.sum_schrHop_planeWaveD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.sum_schrHop_planeWaveD

/-- info: 'CSD.CV.latticeSchrHam_mulVec_spinorWave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeSchrHam_mulVec_spinorWave

/-- info: 'CSD.CV.latticeSchrHam_mulVec_spinorWave_of_eigen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeSchrHam_mulVec_spinorWave_of_eigen

/-- info: 'CSD.CV.schrBand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrBand

/-- info: 'CSD.CV.hasDerivAt_schrBand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_schrBand

/-- info: 'CSD.CV.levelDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelDiag

/-- info: 'CSD.CV.levelDiag_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelDiag_isHermitian

/-- info: 'CSD.CV.levelDiag_mulVec_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelDiag_mulVec_zero

/-- info: 'CSD.CV.levelDiag_mulVec_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.levelDiag_mulVec_one

/-- info: 'CSD.CV.lattice_schr_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.lattice_schr_clock

/-- info: 'CSD.CV.latticeAngle_intCast_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.latticeAngle_intCast_cos

/-- info: 'CSD.CV.schrEk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrEk

/-- info: 'CSD.CV.schrE_castZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrE_castZ

/-- info: 'CSD.CV.schrPacketD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrPacketD

/-- info: 'CSD.CV.hasDerivAt_schrPacketD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.hasDerivAt_schrPacketD

/-- info: 'CSD.CV.schrTransWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrTransWeight

/-- info: 'CSD.CV.transPhaseD_schrPacketD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transPhaseD_schrPacketD

/-- info: 'CSD.CV.chainInnerD_schrPacketD_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainInnerD_schrPacketD_self

/-- info: 'CSD.CV.schrStepErr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrStepErr

/-- info: 'CSD.CV.schrEk_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrEk_update

/-- info: 'CSD.CV.abs_schrEk_step_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.abs_schrEk_step_sub_le

/-- info: 'CSD.CV.schrDriftError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrDriftError

/-- info: 'CSD.CV.transPhaseD_schrDrift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.transPhaseD_schrDrift

/-- info: 'CSD.CV.norm_transPhaseD_schr_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_transPhaseD_schr_ge

/-- info: 'CSD.CV.schrMovedDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrMovedDir

/-- info: 'CSD.CV.norm_schrMovedDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.norm_schrMovedDir

/-- info: 'CSD.CV.re_schrMovedDir_transPhaseD_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.re_schrMovedDir_transPhaseD_ge

/-- info: 'CSD.CV.regionWeightD_schrPacket_compl_box_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_schrPacket_compl_box_le

/-- info: 'CSD.CV.schrMovedBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrMovedBox

/-- info: 'CSD.CV.regionWeightD_schrPacket_compl_movedBox_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_schrPacket_compl_movedBox_le

/-- info: 'CSD.CV.schrUnitAmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrUnitAmp

/-- info: 'CSD.CV.schrTransWeight_unitAmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrTransWeight_unitAmp

/-- info: 'CSD.CV.chainInnerD_schrPacketD_unitAmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.chainInnerD_schrPacketD_unitAmp

/-- info: 'CSD.CV.re_transPhaseD_schrUnitAmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.re_transPhaseD_schrUnitAmp

/-- info: 'CSD.CV.schrDriftError_unitAmp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrDriftError_unitAmp_le

/-- info: 'CSD.CV.regionWeightD_schrUnitPacket_compl_movedBox_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_schrUnitPacket_compl_movedBox_le

/-- info: 'CSD.CV.schrStepErr_le_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrStepErr_le_of_window

/-- info: 'CSD.CV.schrFlatTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.schrFlatTail

/-- info: 'CSD.CV.regionWeightD_schrFlatPacket_compl_movedBox_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CSD.CV.regionWeightD_schrFlatPacket_compl_movedBox_le

end CSD.Tests.AxiomAudit
