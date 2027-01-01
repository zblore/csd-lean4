/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.CV.DiracSpinorD

/-!
# Which first-order laws have one cone: the assumption behind the mass shell

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), item M3 of
`specs/lorentzian-causality-programme.md` §7; BACKLOG #449. No new assumption: this module
says what the supplied law (UA-8) is equivalent to.

**What was there.** `CV/DiracLatticeD.lean` proves one direction: a Clifford family's symbol
`H(s) = Σ_i s_i α_i + μ β` squares to `(μ² + Σ_i s_i²) · 1` (`cliffordSymbol_mul_self`), the
mass shell from which the corpus's cone and clock rates follow. `RecordLayer/SpeciesCone.lean`
shows two hops give two cones; `RecordLayer/SchrodingerClockCount.lean` that a second-order
law's clock is not dilated. No converse was proved, so what the cone assumes was not named.

**What is here**, all at the level of the symbol (the energy's matrix at a momentum).

* `linSymbol A x = Σ_a x_a A_a` — a law of first order in the momentum, any Hermitian `A_a`;
* `SingleShell A` — **one energy magnitude for all internal states**: `H(x)²` is a multiple
  of the identity at every `x`;
* `CliffordForm A g` — `A_a A_b + A_b A_a = 2 g_ab · 1`;
* ★★ `CliffordForm.mul_self` — then `H(x)² = (Σ g_ab x_a x_b) · 1`;
* ★★★ `singleShell_iff_exists_cliffordForm` — **a first-order law has one shell exactly when
  its matrices satisfy the Clifford relations of some form `g`**;
* ★★ `sum_norm_sq_of_mul_self`, `CliffordForm.form_nonneg`, `CliffordForm.form_eq_zero_iff` —
  for Hermitian matrices the form is a sum of squares of linear functions of `x`
  (`|S| · g(x,x) = Σ_ij |H(x)_ij|²`), so it is non-negative, and it vanishes exactly where
  the symbol does: the shell is a round one in linear coordinates, and no direction is
  without propagation exactly when the `A_a` are linearly independent over the reals;
* ★★★ `isCliffordFamily_iff_mass_shell` — **the converse of `cliffordSymbol_mul_self`**:
  Hermitian `α_i`, `β` are a Clifford family exactly when the symbol squares to
  `(μ² + Σ_i s_i²) · 1` for all `s`, `μ`;
* ★★ `anisotropic_mass_shell` — **an unequal hop along each axis keeps one shell**:
  `c_i α_i` has the shell `μ² + Σ_i (c_i s_i)²`, the isotropic law at the rescaled momentum;
* `not_singleShell_twoSpeeds` — **the stronger claim fails**: a Hermitian first-order law
  with two internal speeds has no single shell;
* `linSymbol_repeated_degenerate` — a single shell with a direction of no propagation.

## What this establishes

UA-8's content, at the symbol, is exactly: the law is of first order in the hop, and all
internal states have one energy magnitude at each momentum, with the unit form. The second
is the mass shell itself, so it is an assumption that contains the conclusion, and is named
here as such. Isotropy of the hop is not a further assumption: any positive form is the
unit form in linear coordinates.

## Exact scope

* **Symbols, not lattices.** The statements are about `H(x)` as a function of real `x`.
  On the lattice `x_i = 2J sin k_i`; the cone bound, the packets and the clock rates for
  the unit form are the existing corpus, and are not rebuilt here for a general form `g`.
* **First order is a hypothesis.** Laws of higher order in the hop are not classified; the
  corpus's second-order law is the counterexample for clock rates.
* **One carrier.** That two carriers share a form is a separate assumption
  (`exp_scaled_species`).
* **Nothing is derived from `Σ`.** The module characterises the supplied law. The search
  for simpler properties that give the shell is `RecordLayer/ConeLawForcing.lean`
  (UD-553): with two internal components, first order and no preferred direction give
  one shell about a level the hop does not move.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449;
`specs/lorentzian-causality-programme.md` (§7 M3, §15);
`specs/unified-record-spacetime-plan.md` (UA-8, UD-512, UD-551);
`CV/DiracLatticeD.lean` (`IsCliffordFamily`, `cliffordSymbol`, `cliffordSymbol_mul_self`);
`CV/DiracSpinorD.lean` (`cliffordSymbol_add_add`);
`CV/DiracAnisotropy.lean` (`massless_anisotropy`, the lattice's own preferred directions);
`RecordLayer/SpeciesCone.lean` (`exp_scaled_species`);
`RecordLayer/SchrodingerClockCount.lean` (`schr_clock_count`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix

namespace CSD.RecordLayer

section Symbol

variable {κ S : Type*} [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S]

/-- **A law of first order in the momentum**: `H(x) = Σ_a x_a A_a`. -/
def linSymbol (A : κ → Matrix S S ℂ) (x : κ → ℝ) : Matrix S S ℂ := ∑ a, (x a : ℂ) • A a

omit [DecidableEq κ] [Fintype S] [DecidableEq S] in
theorem linSymbol_add (A : κ → Matrix S S ℂ) (x y : κ → ℝ) :
    linSymbol A (x + y) = linSymbol A x + linSymbol A y := by
  simp only [linSymbol, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

omit [Fintype S] [DecidableEq S] in
theorem linSymbol_single (A : κ → Matrix S S ℂ) (a : κ) :
    linSymbol A (Pi.single a 1) = A a := by
  rw [linSymbol, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

omit [DecidableEq κ] [Fintype S] [DecidableEq S] in
theorem linSymbol_isHermitian {A : κ → Matrix S S ℂ} (hA : ∀ a, (A a).IsHermitian)
    (x : κ → ℝ) : (linSymbol A x).IsHermitian := by
  unfold linSymbol
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, (hA a).eq]
  simp

/-- **One energy magnitude for all internal states**: at every `x` the square of the symbol
is a multiple of the identity. -/
def SingleShell (A : κ → Matrix S S ℂ) : Prop :=
  ∀ x : κ → ℝ, ∃ q : ℝ, linSymbol A x * linSymbol A x = (q : ℂ) • (1 : Matrix S S ℂ)

/-- **The Clifford relations of a form `g`.** -/
def CliffordForm (A : κ → Matrix S S ℂ) (g : κ → κ → ℝ) : Prop :=
  ∀ a b, A a * A b + A b * A a = ((2 * g a b : ℝ) : ℂ) • (1 : Matrix S S ℂ)

omit [DecidableEq κ] in
/-- ★★ **The shell of a form**: `H(x)² = (Σ_ab g_ab x_a x_b) · 1`. -/
theorem CliffordForm.mul_self {A : κ → Matrix S S ℂ} {g : κ → κ → ℝ} (h : CliffordForm A g)
    (x : κ → ℝ) :
    linSymbol A x * linSymbol A x
      = ((∑ a, ∑ b, g a b * x a * x b : ℝ) : ℂ) • (1 : Matrix S S ℂ) := by
  have e1 : linSymbol A x * linSymbol A x
      = ∑ a, ∑ b, ((x a : ℂ) * (x b : ℂ)) • (A a * A b) := by
    simp only [linSymbol, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
  have e2 : linSymbol A x * linSymbol A x
      = ∑ a, ∑ b, ((x a : ℂ) * (x b : ℂ)) • (A b * A a) := by
    rw [e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm]
  have h2 : linSymbol A x * linSymbol A x + linSymbol A x * linSymbol A x
      = ((2 : ℂ) * ((∑ a, ∑ b, g a b * x a * x b : ℝ) : ℂ)) • (1 : Matrix S S ℂ) := by
    nth_rewrite 1 [e1]
    rw [e2]
    simp only [← Finset.sum_add_distrib, ← smul_add, h _ _, smul_smul, ← Finset.sum_smul]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have h3 : (2 : ℂ) • (linSymbol A x * linSymbol A x)
      = (2 : ℂ) • (((∑ a, ∑ b, g a b * x a * x b : ℝ) : ℂ) • (1 : Matrix S S ℂ)) := by
    rw [two_smul, h2, smul_smul]
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) h3

/-- ★★★ **A first-order law has one shell exactly when its matrices satisfy the Clifford
relations of some form.** -/
theorem singleShell_iff_exists_cliffordForm (A : κ → Matrix S S ℂ) :
    SingleShell A ↔ ∃ g : κ → κ → ℝ, CliffordForm A g := by
  constructor
  · intro h
    choose q hq using h
    refine ⟨fun a b => if a = b then q (Pi.single a 1)
      else (q (Pi.single a 1 + Pi.single b 1) - q (Pi.single a 1) - q (Pi.single b 1)) / 2,
      fun a b => ?_⟩
    have ha := hq (Pi.single a 1)
    have hb := hq (Pi.single b 1)
    rw [linSymbol_single] at ha hb
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [ha, ← add_smul]
      congr 1
      push_cast
      ring
    · have hs := hq (Pi.single a 1 + Pi.single b 1)
      rw [linSymbol_add, linSymbol_single, linSymbol_single, add_mul, mul_add, mul_add, ha,
        hb] at hs
      simp only [hab, ↓reduceIte]
      have e : A a * A b + A b * A a
          = ((q (Pi.single a 1) : ℂ) • (1 : Matrix S S ℂ) + A a * A b
              + (A b * A a + (q (Pi.single b 1) : ℂ) • (1 : Matrix S S ℂ)))
            - (q (Pi.single a 1) : ℂ) • (1 : Matrix S S ℂ)
            - (q (Pi.single b 1) : ℂ) • (1 : Matrix S S ℂ) := by abel
      rw [e, hs, ← sub_smul, ← sub_smul]
      congr 1
      push_cast
      ring
  · rintro ⟨g, hg⟩ x
    exact ⟨_, hg.mul_self x⟩

omit [DecidableEq S] in
/-- ★★ **A Hermitian matrix whose square is `q · 1` has `|S| · q = Σ_ij |H_ij|²`.** -/
theorem sum_norm_sq_of_mul_self [DecidableEq S] {H : Matrix S S ℂ} (hH : H.IsHermitian)
    {q : ℝ} (h : H * H = (q : ℂ) • (1 : Matrix S S ℂ)) :
    ∑ i, ∑ j, ‖H i j‖ ^ 2 = Fintype.card S * q := by
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_smul, Matrix.trace_one, Matrix.trace] at ht
  simp only [Matrix.diag_apply, Matrix.mul_apply] at ht
  have hterm : ∀ i j, H i j * H j i = ((‖H i j‖ ^ 2 : ℝ) : ℂ) := fun i j => by
    rw [← hH.apply j i, Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  simp only [hterm, smul_eq_mul] at ht
  have ht' : ((∑ i, ∑ j, ‖H i j‖ ^ 2 : ℝ) : ℂ) = ((Fintype.card S * q : ℝ) : ℂ) := by
    push_cast at ht ⊢
    rw [ht, mul_comm]
  exact_mod_cast ht'

variable [Nonempty S]

omit [DecidableEq κ] in
/-- The form of Hermitian matrices is non-negative. -/
theorem CliffordForm.form_nonneg {A : κ → Matrix S S ℂ} {g : κ → κ → ℝ}
    (h : CliffordForm A g) (hA : ∀ a, (A a).IsHermitian) (x : κ → ℝ) :
    0 ≤ ∑ a, ∑ b, g a b * x a * x b := by
  have hs := sum_norm_sq_of_mul_self (linSymbol_isHermitian hA x) (h.mul_self x)
  have hc : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have h0 : (0 : ℝ) ≤ ∑ i, ∑ j, ‖linSymbol A x i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [hs] at h0
  exact nonneg_of_mul_nonneg_right h0 hc

omit [DecidableEq κ] in
/-- ★★ **The form vanishes exactly where the symbol does**: a direction without propagation
is a real linear relation among the matrices. -/
theorem CliffordForm.form_eq_zero_iff {A : κ → Matrix S S ℂ} {g : κ → κ → ℝ}
    (h : CliffordForm A g) (hA : ∀ a, (A a).IsHermitian) (x : κ → ℝ) :
    ∑ a, ∑ b, g a b * x a * x b = 0 ↔ linSymbol A x = 0 := by
  have hs := sum_norm_sq_of_mul_self (linSymbol_isHermitian hA x) (h.mul_self x)
  constructor
  · intro h0
    rw [h0, mul_zero] at hs
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (‖linSymbol A x i j‖))).1 hs i
      (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (‖linSymbol A x i j‖))).1 h1 j (Finset.mem_univ j)
    simpa using h2
  · intro h0
    have hc : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have : (Fintype.card S : ℝ) * ∑ a, ∑ b, g a b * x a * x b = 0 := by
      rw [← hs, h0]
      simp
    exact (mul_eq_zero.1 this).resolve_left hc

end Symbol

/-! ### The corpus's symbol -/

section Corpus

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

omit [Fintype S] [DecidableEq S] in
theorem cliffordSymbol_single_zero (α : ι → Matrix S S ℂ) (β : Matrix S S ℂ) (i : ι) :
    cliffordSymbol α β (Pi.single i 1) 0 = α i := by
  rw [cliffordSymbol, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

omit [DecidableEq ι] [Fintype S] [DecidableEq S] in
theorem cliffordSymbol_zero_one (α : ι → Matrix S S ℂ) (β : Matrix S S ℂ) :
    cliffordSymbol α β 0 1 = β := by
  simp [cliffordSymbol]

theorem sum_single_sq (i : ι) : ∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j ^ 2 = 1 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

theorem sum_single_add_single_sq {i j : ι} (hij : i ≠ j) :
    ∑ l, (Pi.single i (1 : ℝ) + Pi.single j 1 : ι → ℝ) l ^ 2 = 2 := by
  have e : ∀ l, (Pi.single i (1 : ℝ) + Pi.single j 1 : ι → ℝ) l ^ 2
      = (Pi.single i (1 : ℝ) : ι → ℝ) l ^ 2 + (Pi.single j (1 : ℝ) : ι → ℝ) l ^ 2 := by
    intro l
    by_cases hli : l = i
    · subst hli
      simp [Pi.single_eq_of_ne hij]
    · simp [Pi.single_eq_of_ne hli]
  simp only [e, Finset.sum_add_distrib, sum_single_sq]
  norm_num

/-- ★★★ **The converse of `cliffordSymbol_mul_self`.** Hermitian `α_i`, `β` are a Clifford
family exactly when the symbol squares to `(μ² + Σ_i s_i²) · 1` at every `s` and `μ`. -/
theorem isCliffordFamily_iff_mass_shell (α : ι → Matrix S S ℂ) (β : Matrix S S ℂ) :
    IsCliffordFamily α β ↔ (∀ i, (α i).IsHermitian) ∧ β.IsHermitian
      ∧ ∀ (s : ι → ℝ) (μ : ℝ), cliffordSymbol α β s μ * cliffordSymbol α β s μ
        = ((μ ^ 2 + ∑ i, s i ^ 2 : ℝ) : ℂ) • (1 : Matrix S S ℂ) := by
  constructor
  · intro h
    exact ⟨h.isHermitian_α, h.isHermitian_β, fun s μ => cliffordSymbol_mul_self h s μ⟩
  · rintro ⟨hα, hβ, hsh⟩
    have hαα : ∀ i, α i * α i = 1 := fun i => by
      have h := hsh (Pi.single i 1) 0
      rw [cliffordSymbol_single_zero, sum_single_sq] at h
      simpa using h
    have hββ : β * β = 1 := by
      have h := hsh 0 1
      rw [cliffordSymbol_zero_one] at h
      simpa using h
    refine ⟨hα, hβ, hαα, hββ, fun i j hij => ?_, fun i => ?_⟩
    · have h := hsh (Pi.single i 1 + Pi.single j 1) (0 + 0)
      rw [cliffordSymbol_add_add, cliffordSymbol_single_zero, cliffordSymbol_single_zero,
        sum_single_add_single_sq hij, add_mul, mul_add, mul_add, hαα i, hαα j] at h
      have e : α i * α j + α j * α i
          = ((1 : Matrix S S ℂ) + α i * α j + (α j * α i + 1)) - 1 - 1 := by abel
      rw [e, h]
      simp only [add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add,
        Complex.ofReal_ofNat]
      rw [two_smul]
      abel
    · have h := hsh (Pi.single i 1 + 0) (0 + 1)
      rw [cliffordSymbol_add_add, cliffordSymbol_single_zero, cliffordSymbol_zero_one, add_zero,
        sum_single_sq, add_mul, mul_add, mul_add, hαα i, hββ] at h
      have e : α i * β + β * α i
          = ((1 : Matrix S S ℂ) + α i * β + (β * α i + 1)) - 1 - 1 := by abel
      rw [e, h]
      simp only [zero_add, one_pow]
      rw [show ((1 + 1 : ℝ) : ℂ) = 2 by norm_num, two_smul]
      abel

omit [DecidableEq ι] [Fintype S] [DecidableEq S] in
/-- The law with the hop `c_i` along the axis `i` is the isotropic law at the rescaled
momentum. -/
theorem cliffordSymbol_scaled (α : ι → Matrix S S ℂ) (β : Matrix S S ℂ) (c s : ι → ℝ)
    (μ : ℝ) :
    cliffordSymbol (fun i => (c i : ℂ) • α i) β s μ
      = cliffordSymbol α β (fun i => c i * s i) μ := by
  simp only [cliffordSymbol, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rw [mul_comm]

/-- ★★ **An unequal hop along each axis keeps one shell**: `μ² + Σ_i (c_i s_i)²`. -/
theorem anisotropic_mass_shell (h : IsCliffordFamily α β) (c s : ι → ℝ) (μ : ℝ) :
    cliffordSymbol (fun i => (c i : ℂ) • α i) β s μ
        * cliffordSymbol (fun i => (c i : ℂ) • α i) β s μ
      = ((μ ^ 2 + ∑ i, (c i * s i) ^ 2 : ℝ) : ℂ) • (1 : Matrix S S ℂ) := by
  rw [cliffordSymbol_scaled, cliffordSymbol_mul_self h]

end Corpus

/-! ### The stronger claims fail -/

/-- **A Hermitian first-order law with two internal speeds has no single shell.** -/
theorem not_singleShell_twoSpeeds :
    ¬ SingleShell (fun _ : Unit => (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro h
  obtain ⟨q, hq⟩ := h (fun _ => 1)
  have h0 := congrFun (congrFun hq 0) 0
  have h1 := congrFun (congrFun hq 1) 1
  simp [linSymbol, Matrix.mul_apply, Matrix.diagonal_apply] at h0 h1
  rw [← h0] at h1
  norm_num at h1

/-- **A single shell with a direction of no propagation**: the same matrix along two axes. -/
theorem linSymbol_repeated_degenerate {S : Type*} (M : Matrix S S ℂ) :
    linSymbol (fun _ : Fin 2 => M) ![1, -1] = 0 := by
  simp [linSymbol, Fin.sum_univ_two]

end CSD.RecordLayer

end
