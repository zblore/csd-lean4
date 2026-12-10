/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.CV.DiracLatticeD

/-!
# The lattice Schrödinger carrier in `d` dimensions

**Category:** 3-Local (CV). BACKLOG #444, thirty-ninth brick: the alternative carrier of
obligation UO-18's dispersion comparison (the author's decision of 2026-12-10: a one-component
lattice Schrödinger hop for both the messenger and the clock, in place of UA-8's Dirac field).
No new assumption about the arena; this module is the carrier alone.

The Hamiltonian on the torus `ι → ZMod L`, with internal levels in `S`: on each edge along an
axis the hop `−J`, on each site `2J |ι|` plus the internal matrix `M`. So a plane wave of momentum
`n` has the kinetic energy `ε(n) = Σ_i 2J (1 − cos θ_{n_i})`, the same for every internal level,
and the internal matrix acts on its spinor.

* `schrHop`, `latticeSchrHam` — the Hamiltonian; `latticeSchrHam_isHermitian` (for Hermitian
  `M`); `latticeSchrHam_apply_eq_zero` (locality);
* `schrE`, `exp_add_exp_neg`, `sum_schrHop_planeWaveD`, ★★ `latticeSchrHam_mulVec_spinorWave` —
  **on a plane wave the Hamiltonian is `ε(n)` plus the internal matrix**;
* ★★ `latticeSchrHam_mulVec_spinorWave_of_eigen` — **the modes are exact eigenvectors**, with
  energy `ε(n) + m` for an internal eigenvector of eigenvalue `m`;
* `schrBand`, `hasDerivAt_schrBand` — **the velocity along an axis is `2J sin θ`, whatever the
  internal level**;
* `levelDiag`, `levelDiag_mulVec_zero`, `levelDiag_mulVec_one` — the clock's two levels;
* ★★★ `lattice_schr_clock` — **for every momentum, the two levels' modes are exact eigenvectors
  at `ε(n) + μ₀` and `ε(n) + μ₁`, so the clock's rate is `μ₁ − μ₀` at every velocity: a moving
  clock is not slowed**, and its velocity is `2J sin θ` on each axis.

## Exact scope

* **The carrier alone.** No packet, detector, gate, count or record is built on it; nothing is
  on the arena of UA-18. The route's runs on this carrier are owed.
* **Modes, not packets**, as `DiracLatticeD.lean` at its stage.
* **Not Lorentz, by construction.** The kinetic energy is the same for both internal levels, so
  the clock's rate does not depend on its motion (the Dirac device's does, `lattice_dirac_d`),
  and the velocity `2J sin θ` does not depend on the rest energy. On the lattice the speed is
  bounded by `2J`, a property of the hop; in the continuum scaling `J = 1/(2 m a²)`, `θ = p a` the
  velocity tends to `p/m`, with no bound (not proved here).
* **No doublers of the Dirac kind**: `ε` vanishes only at `θ = 0` on each axis; the band
  maximum at `θ = π` is a second extremum, not a second massless point.

References: E. Schrödinger (1926); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-8, UO-18, UD-206, UD-348, UD-349);
`CV/DiracLatticeD.lean` (`planeWaveD`, `spinorWave`, `latticeDiracHam`, `lattice_dirac_d`).
-/

@[expose] public section

noncomputable section

open Complex Matrix

namespace CSD.CV

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
variable {L : ℕ} [NeZero L]

/-- The hop kernel of the lattice Schrödinger Hamiltonian between sites `x` and `y`: `−J` on each
edge, `2J |ι|` on each site. -/
def schrHop (J : ℝ) (x y : ι → ZMod L) : ℂ :=
  (∑ i, (-(J : ℂ)) * ((if y = x + Pi.single i 1 then 1 else 0)
      + (if y = x - Pi.single i 1 then 1 else 0)))
    + (∑ _i : ι, (2 * J : ℂ)) * (if y = x then 1 else 0)

/-- ★ **The lattice Schrödinger Hamiltonian** with internal matrix `M`: the hop kernel on each
internal level, and `M` on each site. -/
def latticeSchrHam (J : ℝ) (M : Matrix S S ℂ) :
    Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ := Matrix.of fun p q =>
  schrHop J p.1 q.1 * (if p.2 = q.2 then 1 else 0) + (if q.1 = p.1 then 1 else 0) * M p.2 q.2

omit [NeZero L] [Fintype S] in
/-- **Locality**: a site couples only to itself and its neighbours along the axes. -/
theorem latticeSchrHam_apply_eq_zero (J : ℝ) (M : Matrix S S ℂ) {p q : (ι → ZMod L) × S}
    (h1 : ∀ i, q.1 ≠ p.1 + Pi.single i 1 ∧ q.1 ≠ p.1 - Pi.single i 1) (h0 : q.1 ≠ p.1) :
    latticeSchrHam (L := L) J M p q = 0 := by
  have a := fun i => (h1 i).1
  have b := fun i => (h1 i).2
  simp [latticeSchrHam, schrHop, h0, a, b]

omit [NeZero L] [Fintype S] in
/-- **The Hamiltonian is Hermitian** for a Hermitian internal matrix. -/
theorem latticeSchrHam_isHermitian (J : ℝ) {M : Matrix S S ℂ} (hM : M.IsHermitian) :
    Matrix.IsHermitian (latticeSchrHam (L := L) (ι := ι) J M) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [Matrix.conjTranspose_apply, latticeSchrHam, Matrix.of_apply, schrHop]
  have hMab : star (M b a) = M a b := by
    have := congrFun (congrFun hM a) b
    simpa [Matrix.conjTranspose_apply] using this
  have e1 : ∀ i, (x = y + Pi.single i 1) = (y = x - Pi.single i 1) := fun i =>
    propext ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  have e2 : ∀ i, (x = y - Pi.single i 1) = (y = x + Pi.single i 1) := fun i =>
    propext ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  have e3 : (x = y) = (y = x) := propext eq_comm
  have e4 : (b = a) = (a = b) := propext eq_comm
  simp only [e1, e2, e3, e4, star_add, star_mul', star_sum, hMab]
  congr 1
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      · split_ifs <;> simp
    · split_ifs <;> simp
  · split_ifs <;> simp

/-- **The kinetic energy** of momentum `n`: `ε(n) = Σ_i 2J (1 − cos θ_{n_i})`. -/
def schrE (J : ℝ) (n : ι → ZMod L) : ℝ := ∑ i, 2 * J * (1 - Real.cos (latticeAngle (n i)))

theorem exp_add_exp_neg (θ : ℝ) :
    Complex.exp (θ * I) + Complex.exp ((-θ : ℝ) * I) = ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

/-- **The hop kernel on a plane wave**: `Σ_y K(x, y) e^{i n·y} = ε(n) e^{i n·x}`. -/
theorem sum_schrHop_planeWaveD (J : ℝ) (n x : ι → ZMod L) :
    ∑ y, schrHop J x y * planeWaveD n y = (schrE J n : ℂ) * planeWaveD n x := by
  have hpt : ∀ y, schrHop J x y * planeWaveD n y
      = (∑ i, -(J : ℂ) * ((if y = x + Pi.single i 1 then planeWaveD n y else 0)
          + (if y = x - Pi.single i 1 then planeWaveD n y else 0)))
        + (if y = x then (∑ _i : ι, (2 * J : ℂ)) * planeWaveD n y else 0) := by
    intro y
    rw [schrHop, add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    · split_ifs <;> ring
  simp only [hpt, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, planeWaveD_add_single, planeWaveD_sub_single, schrE]
  push_cast
  have hs : ∀ i : ι, Complex.exp (↑(latticeAngle (n i)) * I)
      + Complex.exp (-↑(latticeAngle (n i)) * I) = 2 * Complex.cos ↑(latticeAngle (n i)) :=
    fun i => by
      have h := exp_add_exp_neg (latticeAngle (n i))
      push_cast at h
      exact h
  rw [← mul_add, ← Finset.sum_add_distrib]
  simp only [hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Finset.mul_sum,
    nsmul_eq_mul]
  ring

/-- ★★ **On a plane wave the Hamiltonian is `ε(n)` plus the internal matrix**:
`H (e^{i n·x} u) = e^{i n·x} (ε(n) u + M u)`. -/
theorem latticeSchrHam_mulVec_spinorWave (J : ℝ) (M : Matrix S S ℂ) (n : ι → ZMod L)
    (u : S → ℂ) :
    latticeSchrHam J M *ᵥ spinorWave n u
      = spinorWave n ((schrE J n : ℂ) • u + M *ᵥ u) := by
  funext ⟨x, a⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, latticeSchrHam, spinorWave,
    Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hrow : ∀ y : ι → ZMod L, ∑ b, (schrHop J x y * (if a = b then 1 else 0)
        + (if y = x then 1 else 0) * M a b) * (planeWaveD n y * u b)
      = schrHop J x y * planeWaveD n y * u a
        + (if y = x then planeWaveD n y else 0) * ∑ b, M a b * u b := by
    intro y
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp
      ring
    · refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
  simp only [hrow, Finset.sum_add_distrib, ← Finset.sum_mul, sum_schrHop_planeWaveD,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- ★★ **The modes are exact eigenvectors**: for an internal eigenvector `M u = m u`, the plane
wave carrying `u` has the energy `ε(n) + m`. -/
theorem latticeSchrHam_mulVec_spinorWave_of_eigen (J : ℝ) {M : Matrix S S ℂ} {u : S → ℂ}
    {m : ℝ} (hu : M *ᵥ u = (m : ℂ) • u) (n : ι → ZMod L) :
    latticeSchrHam J M *ᵥ spinorWave n u = ((schrE J n + m : ℝ) : ℂ) • spinorWave n u := by
  rw [latticeSchrHam_mulVec_spinorWave, hu, ← add_smul]
  funext p
  simp only [spinorWave, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The band along one axis: `2J (1 − cos θ)`. -/
def schrBand (J θ : ℝ) : ℝ := 2 * J * (1 - Real.cos θ)

/-- **The velocity along an axis is `2J sin θ`**: the derivative of the band, the same for
every internal level. -/
theorem hasDerivAt_schrBand (J θ : ℝ) : HasDerivAt (schrBand J) (2 * J * Real.sin θ) θ := by
  have h := ((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).const_mul (2 * J)
  simp only [sub_neg_eq_add, zero_add] at h
  exact h

/-- The clock's internal matrix: the two rest energies on the diagonal. -/
def levelDiag (μ₀ μ₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(μ₀ : ℂ), (μ₁ : ℂ)]

theorem levelDiag_isHermitian (μ₀ μ₁ : ℝ) : (levelDiag μ₀ μ₁).IsHermitian := by
  rw [levelDiag, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp

theorem levelDiag_mulVec_zero (μ₀ μ₁ : ℝ) :
    levelDiag μ₀ μ₁ *ᵥ Pi.single 0 1 = (μ₀ : ℂ) • Pi.single 0 1 := by
  funext i
  fin_cases i <;> simp [levelDiag]

theorem levelDiag_mulVec_one (μ₀ μ₁ : ℝ) :
    levelDiag μ₀ μ₁ *ᵥ Pi.single 1 1 = (μ₁ : ℂ) • Pi.single 1 1 := by
  funext i
  fin_cases i <;> simp [levelDiag]

/-- ★★★ **A moving Schrödinger clock is not slowed.** For the clock of two levels with rest
energies `μ₀`, `μ₁` on the lattice Schrödinger carrier and every momentum `n`: the Hamiltonian
is Hermitian; the two levels' modes are exact, nonzero eigenvectors at `ε(n) + μ₀` and
`ε(n) + μ₁`; so the clock's rate, the difference of the two energies, is `μ₁ − μ₀` at every
momentum; and the velocity along each axis is `2J sin θ`, whatever the level. -/
theorem lattice_schr_clock (J μ₀ μ₁ : ℝ) (n : ι → ZMod L) :
    Matrix.IsHermitian (latticeSchrHam (L := L) (ι := ι) J (levelDiag μ₀ μ₁))
    ∧ latticeSchrHam J (levelDiag μ₀ μ₁) *ᵥ spinorWave n (Pi.single 0 1)
        = ((schrE J n + μ₀ : ℝ) : ℂ) • spinorWave n (Pi.single 0 1)
    ∧ latticeSchrHam J (levelDiag μ₀ μ₁) *ᵥ spinorWave n (Pi.single 1 1)
        = ((schrE J n + μ₁ : ℝ) : ℂ) • spinorWave n (Pi.single 1 1)
    ∧ spinorWave n (Pi.single (0 : Fin 2) (1 : ℂ)) ≠ 0
    ∧ spinorWave n (Pi.single (1 : Fin 2) (1 : ℂ)) ≠ 0
    ∧ (schrE J n + μ₁) - (schrE J n + μ₀) = μ₁ - μ₀
    ∧ ∀ i, HasDerivAt (schrBand J) (2 * J * Real.sin (latticeAngle (n i)))
        (latticeAngle (n i)) := by
  have hne : ∀ k : Fin 2, spinorWave n (Pi.single k (1 : ℂ)) ≠ 0 := fun k h => by
    have := congrFun h (0, k)
    simp only [spinorWave, Pi.single_eq_same, mul_one, Pi.zero_apply] at this
    exact planeWaveD_ne_zero n 0 this
  exact ⟨latticeSchrHam_isHermitian J (levelDiag_isHermitian μ₀ μ₁),
    latticeSchrHam_mulVec_spinorWave_of_eigen J (levelDiag_mulVec_zero μ₀ μ₁) n,
    latticeSchrHam_mulVec_spinorWave_of_eigen J (levelDiag_mulVec_one μ₀ μ₁) n,
    hne 0, hne 1, by ring, fun i => hasDerivAt_schrBand J _⟩

end CSD.CV

end
