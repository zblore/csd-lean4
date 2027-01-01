/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ConeLawDoubling
public import CsdLean4.CV.DiracClockDilationD

/-!
# First order in the hop is the clock's dilation law

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), item M3 of
`specs/lorentzian-causality-programme.md` §7, the search (the author, 2027-01-01), third
step; BACKLOG #449. No new assumption.

**What was there.** The search's first two steps (`RecordLayer/ConeLawForcing.lean`,
`RecordLayer/ConeLawDoubling.lean`) give one shell from properties that do not contain it,
and leave "first order in the hop" as a hypothesis that nothing forces. For the lattice
Dirac law the corpus has the exact defect of the dilation factor
(`lattice_dilation_defect`, `lattice_dilation_defect_d`, `sq_div_latticeED`) and, for the
one-component carrier, that a moving clock is not slowed (`lattice_schr_clock`,
`schr_clock_count`). No statement says which laws have the dilation law exactly.

**What is here.** A shell is `E(k)² = μ² + n(k)`: the rest energy `μ` and a function `n` of
the momentum. A clock of rest energy `μ` at the momentum `k` moves at the velocity
`v = E'(k)`. **The dilation law** at `k`, for the speed `c`, is `E² (1 − v²/c²) = μ²`: the
energy is the rest energy over `√(1 − v²/c²)`.

* `level_energies_of_common_hop` — **why a one-component hop does not slow a clock**: if
  the hop acts alike on the clock's two levels, their energies are the hop's value plus each
  rest energy, and the difference is the rest difference at every momentum;
* `mul_self_add_rest_two` — with two components and trace zero, the hop `K` with the rest
  matrix `β` has `(K + μ β)² = (−det K + μ tr(K β) − μ² det β) · 1`: the shell is
  `μ² + n` exactly when `tr(K β) = 0` and `−det β = 1`;
* `shellEnergy`, `shellEnergy_sq`, `hasDerivAt_shellEnergy` — `E = √(μ² + n)`, and its
  velocity `n'/(2E)`;
* ★★★ `dilation_law_iff` — **the dilation law holds at a momentum exactly when
  `n'² = 4 c² n` there**: the square root of `n` has slope `±c`;
* ★★★ `first_order_of_dilation_law` — so a shell whose clocks obey the dilation law has
  `n'(k)² = 4 c² n(k)`: it is of first order in the momentum, with the speed `c`;
* ★★ `dilation_law_of_first_order` — conversely `n(k) = c² (k − k₀)²` obeys it at every
  momentum and every rest energy;
* ★★ `lattice_dilation_law_iff` — **the lattice's own shell `n(k) = (2J sin k)²` obeys it
  exactly only where `sin k = 0`**: at every other momentum it holds within the defect the
  corpus already has.

## What this establishes

Given one shell, "first order in the hop" is not a further structural assumption: it is
the statement that a moving clock's rate and its velocity are related by the Lorentz
factor. That is a relation between two things observers record. It contains the Lorentz
kinematics of clocks, and is named here as doing so. On the lattice it holds only at long
waves.

## Exact scope

* **One momentum variable.** The derivative is along one axis; the statement in several
  dimensions (`n` a function of a vector, the velocity its gradient) is not written.
* **Pointwise.** `n'² = 4 c² n` at a point. That on an interval where `n > 0` this gives
  `√n = c |k − k₀|` is not proved.
* **The dilation law is a hypothesis about records**, not a property of `Σ`. Nothing here
  derives it.
* **`mul_self_add_rest_two` is for two components**; with `tr(K β) ≠ 0` the shell is about
  a shifted rest energy and is not analysed.
* **`level_energies_of_common_hop` is one momentum at a time**, eigenvectors supplied.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449;
`specs/lorentzian-causality-programme.md` (§7 M3, §17, §18, §19);
`specs/unified-record-spacetime-plan.md` (UA-8, UD-353, UD-553, UD-554, UD-555);
`RecordLayer/ConeLawForcing.lean` (`mul_self_of_trace_eq_zero_two`);
`CV/DiracClockChain.lean` (`lattice_dilation_defect`); `CV/DiracAnisotropy.lean`
(`lattice_dilation_defect_d`); `CV/DiracClockDilationD.lean` (`sq_div_latticeED`);
`CV/SchrodingerLatticeD.lean` (`lattice_schr_clock`);
`RecordLayer/ObserverUniversality.lean` (`clock_rate_sub_lorentz_le`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix

namespace CSD.RecordLayer

/-! ### A hop that acts alike on the clock's two levels -/

/-- **A hop that acts alike on the clock's two levels does not slow it.** If the hop `K` has
the same value `e` on both levels and the rest matrix `M` has the values `μ₀`, `μ₁`, the
two energies are `e + μ₀` and `e + μ₁`, and their difference is `μ₁ − μ₀`. -/
theorem level_energies_of_common_hop {S : Type*} [Fintype S] (K M : Matrix S S ℂ)
    {u₀ u₁ : S → ℂ} {e μ₀ μ₁ : ℂ} (h0 : K *ᵥ u₀ = e • u₀) (h1 : K *ᵥ u₁ = e • u₁)
    (m0 : M *ᵥ u₀ = μ₀ • u₀) (m1 : M *ᵥ u₁ = μ₁ • u₁) :
    (K + M) *ᵥ u₀ = (e + μ₀) • u₀ ∧ (K + M) *ᵥ u₁ = (e + μ₁) • u₁
      ∧ (e + μ₁) - (e + μ₀) = μ₁ - μ₀ := by
  refine ⟨?_, ?_, by ring⟩
  · rw [Matrix.add_mulVec, h0, m0, add_smul]
  · rw [Matrix.add_mulVec, h1, m1, add_smul]

/-! ### Two components: the hop with a rest matrix -/

/-- With two components and trace zero, the square of the hop plus the rest energy. -/
theorem mul_self_add_rest_two {K β : Matrix (Fin 2) (Fin 2) ℂ} (hK : K.trace = 0)
    (hβ : β.trace = 0) (μ : ℂ) :
    (K + μ • β) * (K + μ • β)
      = (-K.det + μ * (K * β).trace + μ ^ 2 * (-β.det)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have ht : (K + μ • β).trace = 0 := by
    rw [Matrix.trace_add, Matrix.trace_smul, hK, hβ, smul_zero, add_zero]
  have hK1 : K 1 1 = -K 0 0 := by
    rw [Matrix.trace_fin_two] at hK
    linear_combination hK
  have hβ1 : β 1 1 = -β 0 0 := by
    rw [Matrix.trace_fin_two] at hβ
    linear_combination hβ
  rw [mul_self_of_trace_eq_zero_two ht]
  congr 1
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hK1, hβ1]
  ring

/-! ### The shell's energy, its velocity, and the dilation law -/

/-- **The energy on the shell** `E² = μ² + n`. -/
def shellEnergy (μ n : ℝ) : ℝ := Real.sqrt (μ ^ 2 + n)

theorem shellEnergy_sq {μ n : ℝ} (h : 0 ≤ μ ^ 2 + n) : shellEnergy μ n ^ 2 = μ ^ 2 + n :=
  Real.sq_sqrt h

theorem shellEnergy_pos {μ n : ℝ} (h : 0 < μ ^ 2 + n) : 0 < shellEnergy μ n :=
  Real.sqrt_pos.2 h

/-- The velocity on the shell: `E' = n'/(2E)`. -/
theorem hasDerivAt_shellEnergy {n : ℝ → ℝ} {d k μ : ℝ} (hn : HasDerivAt n d k)
    (hpos : 0 < μ ^ 2 + n k) :
    HasDerivAt (fun x => shellEnergy μ (n x)) (d / (2 * shellEnergy μ (n k))) k := by
  have h1 : HasDerivAt (fun x => μ ^ 2 + n x) d k := hn.const_add (μ ^ 2)
  exact h1.sqrt hpos.ne'

/-- ★★★ **The dilation law holds at a momentum exactly when `n'² = 4 c² n` there.** `d` is
the derivative of `n`, so the velocity is `d/(2E)`. -/
theorem dilation_law_iff {μ n d c : ℝ} (hpos : 0 < μ ^ 2 + n) (hc : c ≠ 0) :
    shellEnergy μ n ^ 2 * (1 - (d / (2 * shellEnergy μ n)) ^ 2 / c ^ 2) = μ ^ 2
      ↔ d ^ 2 = 4 * c ^ 2 * n := by
  have hE0 : shellEnergy μ n ≠ 0 := (shellEnergy_pos hpos).ne'
  have e : shellEnergy μ n ^ 2 * (1 - (d / (2 * shellEnergy μ n)) ^ 2 / c ^ 2)
      = shellEnergy μ n ^ 2 - d ^ 2 / (4 * c ^ 2) := by
    field_simp
    ring
  have hc2 : (4 * c ^ 2) ≠ 0 := by positivity
  rw [e, shellEnergy_sq hpos.le]
  constructor
  · intro h
    have h1 : d ^ 2 / (4 * c ^ 2) = n := by linarith
    rw [div_eq_iff hc2] at h1
    linarith
  · intro h
    have h1 : d ^ 2 / (4 * c ^ 2) = n := by
      rw [div_eq_iff hc2]
      linarith
    linarith

/-- ★★★ **A shell whose clocks obey the dilation law is of first order.** If at the momentum
`k` a clock of rest energy `μ` has the velocity `v` and `E² (1 − v²/c²) = μ²`, then
`n'(k)² = 4 c² n(k)`. -/
theorem first_order_of_dilation_law {n : ℝ → ℝ} {d k μ c v : ℝ} (hn : HasDerivAt n d k)
    (hpos : 0 < μ ^ 2 + n k) (hc : c ≠ 0)
    (hv : HasDerivAt (fun x => shellEnergy μ (n x)) v k)
    (hlaw : shellEnergy μ (n k) ^ 2 * (1 - v ^ 2 / c ^ 2) = μ ^ 2) :
    d ^ 2 = 4 * c ^ 2 * n k := by
  have hv' : v = d / (2 * shellEnergy μ (n k)) := hv.unique (hasDerivAt_shellEnergy hn hpos)
  rw [hv'] at hlaw
  exact (dilation_law_iff hpos hc).1 hlaw

/-- ★★ **A law of first order obeys the dilation law**, at every momentum and every rest
energy with `μ² + n > 0`. -/
theorem dilation_law_of_first_order {c k₀ μ k : ℝ} (hc : c ≠ 0)
    (hpos : 0 < μ ^ 2 + c ^ 2 * (k - k₀) ^ 2) :
    shellEnergy μ (c ^ 2 * (k - k₀) ^ 2) ^ 2
        * (1 - (2 * c ^ 2 * (k - k₀) / (2 * shellEnergy μ (c ^ 2 * (k - k₀) ^ 2))) ^ 2 / c ^ 2)
      = μ ^ 2 :=
  (dilation_law_iff hpos hc).2 (by ring)

/-- The derivative of `c² (k − k₀)²` is `2 c² (k − k₀)`. -/
theorem hasDerivAt_firstOrderShell (c k₀ k : ℝ) :
    HasDerivAt (fun x => c ^ 2 * (x - k₀) ^ 2) (2 * c ^ 2 * (k - k₀)) k := by
  have h0 := ((hasDerivAt_id' k).sub_const k₀).pow 2
  have h : HasDerivAt (fun x : ℝ => (x - k₀) ^ 2) (2 * (k - k₀)) k :=
    (show HasDerivAt (fun x : ℝ => (x - k₀) ^ 2) _ k from h0).congr_deriv (by simp)
  exact (h.const_mul (c ^ 2)).congr_deriv (by ring)

/-- The derivative of the lattice's `(2J sin k)²` is `8 J² sin k cos k`. -/
theorem hasDerivAt_latticeShell (J k : ℝ) :
    HasDerivAt (fun x => (2 * J * Real.sin x) ^ 2) (8 * J ^ 2 * Real.sin k * Real.cos k) k := by
  have h := ((Real.hasDerivAt_sin k).const_mul (2 * J)).pow 2
  convert h using 1
  simp
  ring

/-- ★★ **The lattice's own shell obeys the dilation law exactly only where `sin k = 0`.** -/
theorem lattice_dilation_law_iff {J : ℝ} (hJ : J ≠ 0) (k : ℝ) :
    (8 * J ^ 2 * Real.sin k * Real.cos k) ^ 2 = 4 * (2 * J) ^ 2 * (2 * J * Real.sin k) ^ 2
      ↔ Real.sin k = 0 := by
  have hc2 : Real.cos k ^ 2 = 1 - Real.sin k ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq k]
  have key : (8 * J ^ 2 * Real.sin k * Real.cos k) ^ 2
      - 4 * (2 * J) ^ 2 * (2 * J * Real.sin k) ^ 2 = -(64 * J ^ 4 * Real.sin k ^ 4) := by
    have e : (8 * J ^ 2 * Real.sin k * Real.cos k) ^ 2
        = 64 * J ^ 4 * Real.sin k ^ 2 * Real.cos k ^ 2 := by ring
    rw [e, hc2]
    ring
  constructor
  · intro h
    have h1 : 64 * J ^ 4 * Real.sin k ^ 4 = 0 := by linarith
    have hJ4 : (64 * J ^ 4) ≠ 0 := by positivity
    exact pow_eq_zero_iff (by norm_num) |>.1 ((mul_eq_zero.1 h1).resolve_left hJ4)
  · intro h
    rw [h]
    ring

end CSD.RecordLayer

end
