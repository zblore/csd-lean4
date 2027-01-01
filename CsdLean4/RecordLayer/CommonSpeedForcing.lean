/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ConeLawDoubling

/-!
# What forces one speed for two carriers

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), item M3 of
`specs/lorentzian-causality-programme.md` §7, the search extended to the common speed (the
author, 2027-01-01: "Yes search"); BACKLOG #449. No new assumption.

**What was there.** Only the obstruction: a carrier with the hop multiplied by `c` has its
cone scaled (`exp_scaled_species`), three species in one arena have two cones
(`torus_three_species_one_arena`), the cones of two hops are not similar
(`cone_species_not_similar`), and the boosts that keep one species' interval do not keep
another's (`minkowskiSqC_boostD_ne`). Nothing says what would make the speeds equal.

**What is here**, at the symbol.

* `blockLaw A₁ A₂` — two carriers as one law on the sum of their internal spaces, with no
  term between them; `linSymbol_blockLaw`;
* ★★★ `singleShell_blockLaw_iff` — **the whole law has one shell exactly when each carrier
  has a shell and the two are the same at every momentum**: one form for all carriers is
  the statement that the fabric's law, taken whole, has one energy magnitude;
* `weylPair c₁ c₂` — two two-component carriers in three dimensions with no rest energy, of
  opposite handedness and speeds `c₁`, `c₂`: the matrices `diag(c₁, −c₂) ⊗ σ_i`;
* ★★ `weylPair_singleShell_iff` — it has one shell exactly when `c₁² = c₂²`;
* `exchangeJ`, `IsDoubledBy` — the doubling of UA-30 by a map that exchanges the two
  carriers, `σ_x ⊗ iσ_y`;
* ★★★ `weylPair_isDoubledBy_iff` — **the pair is doubled by the exchange exactly when
  `c₁ = c₂`**: a doubling that exchanges two carriers forces their speeds equal.

## What this establishes

Two things. "One form for all carriers" is not a separate assumption from "one shell": it
is one shell for the law of all the carriers together. And for two carriers that a
doubling exchanges, the common speed follows from the doubling. The corpus's
four-component family is such a pair joined by its rest energy, so UA-30 already holds its
two halves to one speed.

## Exact scope

* **Symbols**, as in the modules before.
* **Nothing is found for two different species.** A map that exchanges two carriers makes
  them alike in every respect the law has; for carriers with different rest energies (the
  corpus's messenger and clock) no such map exists and no property found forces their
  speeds equal. The obstruction theorems stand for them.
* **`singleShell_blockLaw_iff` is an equivalence**: the whole law's one shell contains the
  common form. It names the assumption and does not reduce it.
* **The doubling by the exchange is a second form of `J`**, beside `kramersJ` of
  `ConeLawDoubling.lean`; that the two are one up to a change of basis is not proved.
* **No term between the carriers.** A law that joins two carriers is not treated, except
  that the corpus's family is one.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449;
`specs/lorentzian-causality-programme.md` (§7 M3, §19, §22);
`specs/unified-record-spacetime-plan.md` (UA-8, UA-30, UD-512, UD-554, UD-558);
`RecordLayer/ConeLawClassification.lean` (`linSymbol`, `SingleShell`, `CliffordForm`,
`singleShell_iff_exists_cliffordForm`); `RecordLayer/ConeLawDoubling.lean` (`kramersJ`,
`IsDoubled`); `RecordLayer/SpeciesCone.lean` (`exp_scaled_species`);
`RecordLayer/TwoSpeciesOneArena.lean` (`torus_three_species_one_arena`);
`RecordLayer/MetricConditions.lean` (`minkowskiSqC_boostD_ne`); `CV/DiracLatticeD.lean`
(`pauli`, `pauli_mul_self`, `pauli_anticomm`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix
open scoped Kronecker

namespace CSD.RecordLayer

/-! ### Two carriers as one law -/

section Block

variable {κ S₁ S₂ : Type*} [Fintype κ] [Fintype S₁] [DecidableEq S₁] [Fintype S₂]
  [DecidableEq S₂]

/-- **Two carriers as one law**, with no term between them. -/
def blockLaw (A₁ : κ → Matrix S₁ S₁ ℂ) (A₂ : κ → Matrix S₂ S₂ ℂ) :
    κ → Matrix (S₁ ⊕ S₂) (S₁ ⊕ S₂) ℂ :=
  fun a => Matrix.fromBlocks (A₁ a) 0 0 (A₂ a)

omit [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂] in
theorem linSymbol_blockLaw (A₁ : κ → Matrix S₁ S₁ ℂ) (A₂ : κ → Matrix S₂ S₂ ℂ)
    (x : κ → ℝ) :
    linSymbol (blockLaw A₁ A₂) x
      = Matrix.fromBlocks (linSymbol A₁ x) 0 0 (linSymbol A₂ x) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [linSymbol, blockLaw, Matrix.sum_apply]

/-- ★★★ **The whole law has one shell exactly when each carrier has a shell and the two are
the same.** -/
theorem singleShell_blockLaw_iff (A₁ : κ → Matrix S₁ S₁ ℂ) (A₂ : κ → Matrix S₂ S₂ ℂ) :
    SingleShell (blockLaw A₁ A₂)
      ↔ ∀ x : κ → ℝ, ∃ q : ℝ,
          linSymbol A₁ x * linSymbol A₁ x = (q : ℂ) • (1 : Matrix S₁ S₁ ℂ)
          ∧ linSymbol A₂ x * linSymbol A₂ x = (q : ℂ) • (1 : Matrix S₂ S₂ ℂ) := by
  have key : ∀ (x : κ → ℝ) (q : ℝ),
      linSymbol (blockLaw A₁ A₂) x * linSymbol (blockLaw A₁ A₂) x
          = (q : ℂ) • (1 : Matrix (S₁ ⊕ S₂) (S₁ ⊕ S₂) ℂ)
        ↔ linSymbol A₁ x * linSymbol A₁ x = (q : ℂ) • (1 : Matrix S₁ S₁ ℂ)
          ∧ linSymbol A₂ x * linSymbol A₂ x = (q : ℂ) • (1 : Matrix S₂ S₂ ℂ) := by
    intro x q
    rw [linSymbol_blockLaw, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
    simp
  constructor
  · intro h x
    obtain ⟨q, hq⟩ := h x
    exact ⟨q, (key x q).1 hq⟩
  · intro h x
    obtain ⟨q, hq⟩ := h x
    exact ⟨q, (key x q).2 hq⟩

end Block

/-! ### Two carriers of opposite handedness -/

/-- **Two two-component carriers in three dimensions**, of opposite handedness, with the
speeds `c₁` and `c₂` and no rest energy. -/
def weylPair (c₁ c₂ : ℝ) : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i => (Matrix.diagonal ![(c₁ : ℂ), -(c₂ : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauli i

theorem diagonal_pair_mul_self (c₁ c₂ : ℝ) :
    (Matrix.diagonal ![(c₁ : ℂ), -(c₂ : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)
        * Matrix.diagonal ![(c₁ : ℂ), -(c₂ : ℂ)]
      = Matrix.diagonal ![((c₁ ^ 2 : ℝ) : ℂ), ((c₂ ^ 2 : ℝ) : ℂ)] := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp <;> ring

/-- ★★ **The pair has one shell exactly when `c₁² = c₂²`.** -/
theorem weylPair_singleShell_iff (c₁ c₂ : ℝ) :
    SingleShell (weylPair c₁ c₂) ↔ c₁ ^ 2 = c₂ ^ 2 := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h (Pi.single 0 1)
    rw [linSymbol_single] at hq
    have hsq : weylPair c₁ c₂ 0 * weylPair c₁ c₂ 0
        = (Matrix.diagonal ![((c₁ ^ 2 : ℝ) : ℂ), ((c₂ ^ 2 : ℝ) : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)
          ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      unfold weylPair
      rw [← Matrix.mul_kronecker_mul, diagonal_pair_mul_self, pauli_mul_self]
    rw [hsq] at hq
    have h0 := congrFun (congrFun hq (0, 0)) (0, 0)
    have h1 := congrFun (congrFun hq (1, 0)) (1, 0)
    simp [Matrix.kroneckerMap_apply] at h0 h1
    have h2 : ((c₁ ^ 2 : ℝ) : ℂ) = ((c₂ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [h0, h1]
    exact_mod_cast h2
  · intro hc
    refine (singleShell_iff_exists_cliffordForm _).2
      ⟨fun i j => if i = j then c₁ ^ 2 else 0, fun i j => ?_⟩
    have hD : (Matrix.diagonal ![((c₁ ^ 2 : ℝ) : ℂ), ((c₂ ^ 2 : ℝ) : ℂ)]
          : Matrix (Fin 2) (Fin 2) ℂ) = ((c₁ ^ 2 : ℝ) : ℂ) • 1 := by
      rw [← hc]
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    unfold weylPair
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.kronecker_add,
      diagonal_pair_mul_self, hD]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [pauli_mul_self, ← two_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), Matrix.smul_kronecker,
        Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
      congr 1
      push_cast
      ring
    · simp only [hij, ↓reduceIte]
      rw [pauli_anticomm hij, Matrix.kronecker_zero]
      simp

/-- The doubling map that exchanges the two carriers: `σ_x ⊗ iσ_y`. -/
def exchangeJ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pauli 0 ⊗ₖ (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)

/-- **Doubled by `J`**: the matrix commutes with "conjugate, then `J`". -/
def IsDoubledBy (J H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  H * J = J * H.map (starRingEnd ℂ)

theorem isDoubledBy_kramersJ (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    IsDoubledBy kramersJ H ↔ IsDoubled H := Iff.rfl

/-- ★★★ **The pair is doubled by the exchange exactly when the two speeds are equal.** -/
theorem weylPair_isDoubledBy_iff (c₁ c₂ : ℝ) :
    (∀ i, IsDoubledBy exchangeJ (weylPair c₁ c₂ i)) ↔ c₁ = c₂ := by
  constructor
  · intro h
    have h0 := congrFun (congrFun (h 0) (0, 0)) (1, 0)
    simp [weylPair, exchangeJ, pauli, diracSx, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply] at h0
    exact_mod_cast h0
  · rintro rfl i
    unfold IsDoubledBy
    ext ⟨p, y⟩ ⟨q, z⟩
    fin_cases i <;> fin_cases p <;> fin_cases y <;> fin_cases q <;> fin_cases z <;>
      simp [weylPair, exchangeJ, pauli, diracSx, diracSy, diracSz, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply]

end CSD.RecordLayer

end
