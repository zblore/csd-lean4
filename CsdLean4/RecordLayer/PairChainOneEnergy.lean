/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.PairPreparationOnLattice
public import CsdLean4.RecordLayer.BellOutcomeRecordOnLattice
public import CsdLean4.RecordLayer.ClockedProtocol
public import CsdLean4.RecordLayer.UnifiedPentaRun

/-!
# The pair's chain as the time-1 map of one energy

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), item M1 of
`specs/lorentzian-causality-programme.md` §7, the first item §30 left owed; BACKLOG #449.
No new assumption.

**What was there.** §30's chain for the pair of carriers is three flows in turn: the
preparing energy on a site (`prepFlow_on_lattice`), the pair's own energy, the detector
(`volume_binaryYes_of_ray`). `RecordLayer/ClockedProtocol.lean` (#445) has three stages on
one clock torus as the time-`1` map of one energy (`seqFlow_one`), with the budget
`|b₀| + 16 L_k M_k < 1/16` for each stage, `M_k` a bound on the stage's energy at the point
where the stage begins. `RecordLayer/ClockedDetector.lean` bounds the detector's energy at
a ready pointer (`detectorEnergy_bounds`). `RecordLayer/UnifiedPentaRun.lean` carries a
relabelled ray's flow to the Schrödinger flow (`idxArenaEquiv_kick_free`).

**What is here.**

* `pairChainFlow` — the flow, on carrier, pointer and clock torus, of the one energy with the
  carrier energy `A₁` in the clock's first window, the carrier energy `A₂` in the second,
  and the detector of `P` in the third;
* ★★ `pairChainFlow_one` — under the budgets, its time-`1` map is the three stages in turn,
  the clock where it started;
* `arenaObs_latticePrepH_product` — the preparing energy reads `0` on the product ray;
* ★★★ `pair_chain_one_energy` — **for the pair of carriers: one energy, fixed in advance,
  whose time-`1` map prepares the singlet on the site `x` from the product ray, flows the
  pair for the time `t` by a pair energy `H₂`, and runs the detector of `P` for `L`;**
* ★★★ `pair_chain_record_volume` — **the ready pointers that this one flow carries into
  `Yes` have volume `⟨P⟩` (read on the flowed singlet) times that of the ready ones.**

## What this establishes

Preparation, the pair's flow and the formation of the record are one flow of one energy on
one arena (the pair's carrier, a pointer torus, a clock torus), started from a product ray.
The order of the three is fixed by the clock's angle, a coordinate of the arena, not by a
schedule from outside.

## Exact scope

* **The budget on the pair's energy.** `|b₀| + 32 t |⟨H₂⟩| < 1/16`, `⟨H₂⟩` read on the
  singlet at the site. It restricts the level from which `H₂` is measured, not `H₂`'s
  flow: `H₂ − E` has the same flow of rays for every real `E`.
* **The clock starts at `σ₁ = 0` exactly**, a set of starts of volume `0`; arcs of starts
  are `RecordLayer/AutonomousRecordNetwork.lean`'s, not joined here.
* **Windows, not a sum of energies all on at once.** Each of the three terms is multiplied
  by a smooth window of the clock's first angle; at every moment at most one is on.
* **One detector with one projector `P`**, fixed in advance. For the coincidence carried by
  the flow the weight is the singlet's (`bell_outcome_record_after_flow`).
* **Distinguishable factors; the preparing energy is put in.**

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #445;
`specs/lorentzian-causality-programme.md` (§7 M1, §30, §31);
`specs/unified-record-spacetime-plan.md` (UD-561, UD-568, UD-569, UD-570);
`RecordLayer/ClockedProtocol.lean` (`seqFlow`, `seqFlow_one`);
`RecordLayer/ClockedDetector.lean` (`detectorEnergy_bounds`);
`RecordLayer/UnifiedPentaRun.lean` (`idxArenaEquiv_kick_free`);
`RecordLayer/PairPreparationOnLattice.lean` (`latticePrepH`, `prepFlow_on_lattice`);
`RecordLayer/BellOutcomeRecordOnLattice.lean` (`volume_binaryYes_of_ray`);
`LF4/ArenaSymplectic.lean` (`hamiltonianFlow_sectorEnergy_schrodinger`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF3 CSD.LF4 Matrix MeasureTheory Set AddCircle Projectivization
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace CSD.RecordLayer

/-! ### Two carrier stages and a detector on one clock -/

section Chain

variable {N : ℕ}

/-- **The chain on a clock**: the flow of the one energy with the carrier energies `A₁`,
`A₂` in the clock's first two windows and the detector of `P` in the third. -/
def pairChainFlow (A₁ A₂ P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L₁ L₂ L t : ℝ) :
    KSigma (N + 1) × KTorus → KSigma (N + 1) × KTorus :=
  seqFlow (arenaForm_isSymplectic N)
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian A₁))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian A₂))
    (contMDiff_coupledEnergy 0 (binaryB P) rampF_periodic contDiff_rampF) L₁ L₂ L t

/-- ★★ **One lap of the clock is the two carrier flows and then the detector.** -/
theorem pairChainFlow_one {A₁ A₂ P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hP : P.IsHermitian) (hPP : P * P = P)
    (x : CPN (N + 1)) {q : KTorus} (hq : rep q.2 ∈ Ioc (0 : ℝ) (1 / 32)) {L₁ L₂ L : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL : 0 ≤ L) {M₁ M₂ b₀ : ℝ}
    (h1 : |schrodingerHamiltonian A₁ x| ≤ M₁) (hb1 : |b₀| + 16 * L₁ * M₁ < 1 / 16)
    (h2 : |schrodingerHamiltonian A₂ (Matrix.schrodingerUnitary hA₁ L₁ • x)| ≤ M₂)
    (hb2 : |b₀| + 16 * L₂ * M₂ < 1 / 16) (hb3 : |b₀| + 3 * L / 2 < 1 / 16) :
    pairChainFlow A₁ A₂ P L₁ L₂ L 1
        ((x, q), (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (binaryFlow P rampF_periodic contDiff_rampF L
          (Matrix.schrodingerUnitary hA₂ L₂ • (Matrix.schrodingerUnitary hA₁ L₁ • x), q),
        (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  obtain ⟨hD0, hD1⟩ := detectorEnergy_bounds hP hPP
    (Matrix.schrodingerUnitary hA₂ L₂ • (Matrix.schrodingerUnitary hA₁ L₁ • x)) hq
  have h := seqFlow_one (arenaForm_isSymplectic N)
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian A₁))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian A₂))
    (contMDiff_coupledEnergy 0 (binaryB P) rampF_periodic contDiff_rampF)
    (M₁ := M₁) (M₂ := M₂) (M₃ := 3 / 32) (x, q) hL₁ hL₂ hL (b₀ := b₀)
    (by rw [sectorEnergy_apply]; exact h1) hb1
    (by rw [hamiltonianFlow_sectorEnergy_schrodinger hA₁, sectorEnergy_apply]; exact h2) hb2
    (by
      rw [hamiltonianFlow_sectorEnergy_schrodinger hA₁,
        hamiltonianFlow_sectorEnergy_schrodinger hA₂]
      exact abs_le.mpr ⟨by linarith, hD1⟩)
    (by linarith)
  rw [hamiltonianFlow_sectorEnergy_schrodinger hA₁,
    hamiltonianFlow_sectorEnergy_schrodinger hA₂] at h
  exact h

end Chain

/-! ### The pair of carriers -/

section Pair

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The preparing energy reads `0` on the product ray. -/
theorem arenaObs_latticePrepH_product (x : Q) :
    arenaObs (latticePrepH x) (placedPair x x single_zero_one_ne_zero) = 0 := by
  have hJ := pairPlace_isometry (S := Fin 2) x x
  rw [placedPair, latticePrepH, arenaObs_mk_isometry hJ _ single_zero_one_ne_zero,
    show (pairPlace x x)ᴴ * (pairPlace x x * prepH * (pairPlace x x)ᴴ) * pairPlace x x
      = ((pairPlace x x)ᴴ * pairPlace x x) * prepH * ((pairPlace x x)ᴴ * pairPlace x x) by
      simp only [Matrix.mul_assoc],
    hJ, Matrix.one_mul, Matrix.mul_one, arenaObs_mk_eq_inner _ single_zero_one_ne_zero]
  have h0 : inner ℂ (EuclideanSpace.single ((0, 1) : Fin 2 × Fin 2) (1 : ℂ))
      (Matrix.toEuclideanLin prepH (EuclideanSpace.single ((0, 1) : Fin 2 × Fin 2) (1 : ℂ)))
      = 0 := by
    rw [EuclideanSpace.inner_single_left, toEuclideanLin_coord]
    simp [prepH, prepK, Matrix.mulVec, dotProduct]
  rw [h0]
  simp

variable {N : ℕ} (e : (Q × Fin 2) × (Q × Fin 2) ≃ Fin (N + 1))

/-- ★★★ **The pair's chain is the time-`1` map of one energy.** From the product ray with
both particles on the site `x`, a ready pointer and the clock at `σ₁ = 0`: after the time
`1` the carrier is the singlet on `x` flowed by `H₂` for the time `t`, moved with the
pointer by the detector of `P` for the duration `L`, and the clock is where it started. -/
theorem pair_chain_one_energy (x : Q) {H₂ P : Matrix ((Q × Fin 2) × (Q × Fin 2)) _ ℂ}
    (hH₂ : H₂.IsHermitian) (hP : P.IsHermitian) (hPP : P * P = P) {q : KTorus}
    (hq : rep q.2 ∈ Ioc (0 : ℝ) (1 / 32)) {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) {b₀ : ℝ}
    (hb2 : |b₀| + 32 * t * |arenaObs H₂ (latticeSinglet x x)| < 1 / 16)
    (hb3 : |b₀| + 3 * L / 2 < 1 / 16) :
    pairChainFlow (Matrix.reindex e e (latticePrepH x)) (Matrix.reindex e e H₂)
        (Matrix.reindex e e P) (Real.pi / 4) t L 1
        ((idxArenaEquiv e (placedPair x x single_zero_one_ne_zero), q),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (binaryFlow (Matrix.reindex e e P) rampF_periodic contDiff_rampF L
          (idxArenaEquiv e (arenaKick (idxFreeU hH₂ t) (latticeSinglet x x)), q),
        (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  have hpi : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have hS1 : Matrix.schrodingerUnitary ((latticePrepH_isHermitian x).reindex e) (Real.pi / 4)
      • (idxArenaEquiv e (placedPair x x single_zero_one_ne_zero) : CPN (N + 1))
      = idxArenaEquiv e (latticeSinglet x x) := by
    rw [← idxArenaEquiv_kick_free e (latticePrepH_isHermitian x), prepFlow_on_lattice]
  have h := pairChainFlow_one ((latticePrepH_isHermitian x).reindex e) (hH₂.reindex e)
    (reindex_isHermitian_of e hP) (reindex_mul_self_of e hPP)
    (idxArenaEquiv e (placedPair x x single_zero_one_ne_zero)) hq hpi ht hL
    (M₁ := 0) (M₂ := 2 * |arenaObs H₂ (latticeSinglet x x)|) (b₀ := b₀)
    (by
      rw [schrodingerHamiltonian, expectation_reindex_eq, Equiv.symm_apply_apply,
        arenaObs_latticePrepH_product]
      simp)
    (by nlinarith [abs_nonneg b₀, mul_nonneg hL (by norm_num : (0 : ℝ) ≤ 3 / 2)])
    (by
      rw [hS1, schrodingerHamiltonian, expectation_reindex_eq, Equiv.symm_apply_apply,
        abs_mul]
      norm_num)
    (by nlinarith)
    hb3
  rw [hS1, ← idxArenaEquiv_kick_free e hH₂] at h
  exact h

/-- ★★★ **The record formed by the one flow.** The ready pointers that the time-`1` map
of the one energy carries into `Yes` have volume `⟨P⟩`, read on the singlet flowed by `H₂`
for the time `t`, times that of the ready ones. -/
theorem pair_chain_record_volume (x : Q) {H₂ P : Matrix ((Q × Fin 2) × (Q × Fin 2)) _ ℂ}
    (hH₂ : H₂.IsHermitian) (hP : P.IsHermitian) (hPP : P * P = P) {t L : ℝ} (ht : 0 ≤ t)
    (hL0 : 0 < L) (hL : L < 1 / 4) {b₀ : ℝ}
    (hb2 : |b₀| + 32 * t * |arenaObs H₂ (latticeSinglet x x)| < 1 / 16)
    (hb3 : |b₀| + 3 * L / 2 < 1 / 16) :
    volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (pairChainFlow (Matrix.reindex e e (latticePrepH x)) (Matrix.reindex e e H₂)
            (Matrix.reindex e e P) (Real.pi / 4) t L 1
            ((idxArenaEquiv e (placedPair x x single_zero_one_ne_zero), q),
              (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))).1.2.1
          ∈ Ioc (3 * L) (4 * L)}
      = ENNReal.ofReal (arenaObs P (arenaKick (idxFreeU hH₂ t) (latticeSinglet x x)))
          * volume (binaryReady L) := by
  rw [← volume_binaryYes_of_ray e hP hPP hL0 hL]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hq => ?_
  rw [pair_chain_one_energy e x hH₂ hP hPP hq.2 ht hL0.le hb2 hb3]

end Pair

end CSD.RecordLayer

end
