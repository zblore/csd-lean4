/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TwoParticleLatticeWings
public import CsdLean4.RecordLayer.ConeStateTransfer
public import CsdLean4.LF6.TwoWingBell

/-!
# The Bell record at two sites of the lattice

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), item M1 of
`specs/lorentzian-causality-programme.md` §7, second statement; BACKLOG #449. No new
assumption.

**What was there.** `LF3/Singlet/JointProjector.lean` computes the singlet's four joint
weights on the four-dimensional spin space (`singlet_jointSpinProj_expectation`), and
`LF6/TwoWingBell.lean` its CHSH value for the record on the sixteen-dimensional arena. In
neither are there places. `RecordLayer/TwoParticleLatticeWings.lean` has two carriers on the
torus and a bound for every joint ray, and exhibits no ray.

**What is here.** A pair of carriers with index `(Q × S) × (Q × S)`, `Q` the sites and `S`
the internal space. A ray `χ` of the internal pair `S × S` is placed with the first particle
on the site `xA` and the second on `xB`, through an isometry `pairPlace xA xB`.

* `atSite x A` — the internal matrix `A`, on the site `x`; `siteSuppG_atSite`;
* `pairPlace`, `pairPlace_isometry`, `placedPair`;
* ★★ `arenaObs_coincidence_placedPair` — **the coincidence reading at the two sites is the
  internal pair's reading**: `atSite xA A ⊗ atSite xB B` reads on the placed ray what
  `A ⊗ B` reads on `χ`;
* ★★ `arenaObs_twoBody_placedPair` — with the two sites different, the one-particle reading
  at `xA` (the observable of `TwoParticleLatticeWings.lean`) reads `A ⊗ 1` on `χ`;
* `arenaObs_twoBody_placedPair_same` — **the stronger claim fails on one site**: with both
  particles on the same site that reading is `A ⊗ 1 + 1 ⊗ A`, the sum of the two wings;
* `arenaObs_swapped_placedPair` — the coincidence with the particles' labels exchanged reads
  zero when the sites differ, so a reading blind to the labels gives the same weights;
* ★★★ `bell_weights_at_two_sites` — **the singlet's four joint weights, read at two sites**:
  with `S = Fin 2` and the singlet placed at `xA`, `xB`, the coincidence of the spin
  projectors for the settings `a`, `b` and signs `s`, `t` is `P_st a b s t = (1 − s t a·b)/4`;
* ★★ `bell_wing_weight_at_site` — each wing's own weight is `1/2`, for every setting of the
  other wing (sites different); `bell_wing_weight_same_site` — on one site it is `1`;
* ★★★ `chsh_lattice_eq_neg_two_sqrt_two`, `bellClassicalBound_lt_abs_chsh_lattice` — the
  CHSH combination of the correlations read at the two sites is `−2√2`, above the bound `2`
  of every local hidden-variable model (`Empirical.QM.E91.lhvCHSH_abs_le_two`);
* ★★★ `bell_pair_on_torus` — **the two statements for one ray of one arena**: on the torus
  with a Clifford family on `Fin 2`, the placed singlet has the four weights and the CHSH
  value above, and after the flow time `t`, outside the cone by `m`, wing A's reading of it
  is the same for two settings `V`, `V'` of an apparatus near `c`, within
  `4 ‖D‖ (‖V‖ + ‖V'‖) e^{−λ m} t`.

## Exact scope

* **The weights are of the placed ray, before any flow.** They are read at the two sites
  where the two particles are. That the pair is carried to two detectors and read there
  after a flow time is not proved here: the lattice Dirac flow spreads each particle.
  `RecordLayer/BellRecordAfterFlow.lean` (UD-550) reads the weights after the free flow
  with the carried readings cut to two regions.
* **The bound in `bell_pair_on_torus` is of the flowed ray** and is
  `abs_arenaObs_pair_two_settings_outside_cone` at this ray; the two conjuncts concern one
  ray at two times, and are not joined by a flow of the weights.
* **The sites may be any two**, equal or not, for the coincidence weights; the one-particle
  reading needs them different, and the failure on one site is proved.
* **Distinguishable factors**: no symmetry of the ray is imposed.
* **`S = Fin 2`** for the singlet: the Clifford families of one and two lattice directions
  (`cliffordOne`, `cliffordTwo`). For a larger spinor space the placement and the
  coincidence theorems hold as stated; the singlet there is not written.
* **Expectations of a ray** (`arenaObs`): the weights are the QM calculation for an isolated
  pair. No record is formed by a flow in this module; UA-26 is not consumed.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #131;
`specs/lorentzian-causality-programme.md` (§7 M1, §12, §13);
`specs/unified-record-spacetime-plan.md` (UA-7, UA-8, UD-548, UD-549);
`RecordLayer/TwoParticleLatticeWings.lean` (`twoBody`,
`abs_arenaObs_pair_two_settings_outside_cone`); `RecordLayer/ConeStateTransfer.lean`
(`arenaObs_mk_isometry`); `RecordLayer/DiracPointerClick.lean` (`arenaObs_mk_eq_inner`);
`LF3/Singlet/JointProjector.lean` (`singlet_jointSpinProj_expectation`);
`LF3/Singlet/Kernel.lean` (`P_st`, `marginal_a_eq_half`, `marginal_b_eq_half`);
`Empirical/QM/Bell.lean` (`correlation`, `chsh_singlet_at_optimal_angles`,
`chsh_classical_bound_violated`); `LF6/TwoWingBell.lean` (the record on the
sixteen-dimensional arena); `CV/DiracLatticeD.lean` (`cliffordOne`, `cliffordTwo`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF3 CSD.LF4 CSD.Empirical.Bell Matrix NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker

namespace CSD.RecordLayer

/-! ### An internal pair placed at two sites -/

section Place

variable {Q S : Type*} [DecidableEq Q]

/-- **An internal matrix on one site**: `A` between the internal indices at the site `x`,
zero elsewhere. -/
def atSite (x : Q) (A : Matrix S S ℂ) : Matrix (Q × S) (Q × S) ℂ :=
  Matrix.of fun i j => if i.1 = x ∧ j.1 = x then A i.2 j.2 else 0

theorem atSite_apply (x : Q) (A : Matrix S S ℂ) (i j : Q × S) :
    atSite x A i j = if i.1 = x ∧ j.1 = x then A i.2 j.2 else 0 := rfl

theorem siteSuppG_atSite (x : Q) (A : Matrix S S ℂ) :
    SiteSuppG Prod.fst {x} (atSite x A) := by
  intro p q h
  rw [atSite_apply] at h
  split_ifs at h with hc
  · exact ⟨Set.mem_singleton_iff.2 hc.1, Set.mem_singleton_iff.2 hc.2⟩
  · exact absurd rfl h

/-- The index of the pair with the first particle on `xA` and the second on `xB`. -/
def pairIdx (xA xB : Q) (a : S × S) : (Q × S) × (Q × S) := ((xA, a.1), (xB, a.2))

omit [DecidableEq Q] in
theorem pairIdx_eq_iff (xA xB : Q) (a b : S × S) :
    pairIdx xA xB a = pairIdx xA xB b ↔ a = b := by
  constructor
  · intro e
    simp only [pairIdx, Prod.mk.injEq] at e
    exact Prod.ext e.1.2 e.2.2
  · rintro rfl
    rfl

variable [Fintype Q] [Fintype S] [DecidableEq S]

/-- **The placement**: the isometry of the internal pair into the pair of carriers, with
the first particle on `xA` and the second on `xB`. -/
def pairPlace (xA xB : Q) : Matrix ((Q × S) × (Q × S)) (S × S) ℂ :=
  Matrix.of fun i a => if i = pairIdx xA xB a then 1 else 0

/-- Between two placed indices, a matrix of the pair is read at those indices. -/
theorem pairPlace_conj (xA xB : Q) (X : Matrix ((Q × S) × (Q × S)) ((Q × S) × (Q × S)) ℂ)
    (a b : S × S) :
    ((pairPlace xA xB)ᴴ * X * pairPlace xA xB : Matrix (S × S) (S × S) ℂ) a b
      = X (pairIdx xA xB a) (pairIdx xA xB b) := by
  simp [Matrix.mul_apply, pairPlace, Matrix.conjTranspose_apply, apply_ite]

theorem pairPlace_isometry (xA xB : Q) :
    (pairPlace (S := S) xA xB)ᴴ * pairPlace (S := S) xA xB
      = (1 : Matrix (S × S) (S × S) ℂ) := by
  ext a b
  have h := pairPlace_conj xA xB (1 : Matrix ((Q × S) × (Q × S)) ((Q × S) × (Q × S)) ℂ) a b
  rw [Matrix.mul_one] at h
  rw [h, Matrix.one_apply, Matrix.one_apply]
  exact if_congr (pairIdx_eq_iff xA xB a b) rfl rfl

/-- The coincidence matrix at the two sites, between placed indices. -/
theorem pairPlace_coincidence (xA xB : Q) (A B : Matrix S S ℂ) :
    (pairPlace xA xB)ᴴ * (atSite xA A ⊗ₖ atSite xB B) * pairPlace xA xB = A ⊗ₖ B := by
  ext a b
  rw [pairPlace_conj]
  simp [pairIdx, atSite_apply, Matrix.kroneckerMap_apply]

/-- The first particle's matrix at its site, between placed indices. -/
theorem pairPlace_first (xA xB : Q) (A : Matrix S S ℂ) :
    (pairPlace xA xB)ᴴ * (atSite xA A ⊗ₖ (1 : Matrix (Q × S) (Q × S) ℂ)) * pairPlace xA xB
      = A ⊗ₖ (1 : Matrix S S ℂ) := by
  ext a b
  rw [pairPlace_conj]
  simp [pairIdx, atSite_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- The second particle's matrix at its site, between placed indices. -/
theorem pairPlace_second (xA xB : Q) (B : Matrix S S ℂ) :
    (pairPlace xA xB)ᴴ * ((1 : Matrix (Q × S) (Q × S) ℂ) ⊗ₖ atSite xB B) * pairPlace xA xB
      = (1 : Matrix S S ℂ) ⊗ₖ B := by
  ext a b
  rw [pairPlace_conj]
  simp [pairIdx, atSite_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- The second particle is not on the first one's site, when the sites differ. -/
theorem pairPlace_second_other {xA xB : Q} (hne : xA ≠ xB) (A : Matrix S S ℂ) :
    (pairPlace xA xB)ᴴ * ((1 : Matrix (Q × S) (Q × S) ℂ) ⊗ₖ atSite xA A) * pairPlace xA xB
      = (0 : Matrix (S × S) (S × S) ℂ) := by
  ext a b
  rw [pairPlace_conj]
  simp [pairIdx, atSite_apply, Matrix.kroneckerMap_apply, hne.symm]

/-- The coincidence with the labels exchanged, when the sites differ. -/
theorem pairPlace_swapped {xA xB : Q} (hne : xA ≠ xB) (A B : Matrix S S ℂ) :
    (pairPlace xA xB)ᴴ * (atSite xB B ⊗ₖ atSite xA A) * pairPlace xA xB
      = (0 : Matrix (S × S) (S × S) ℂ) := by
  ext a b
  rw [pairPlace_conj]
  simp [pairIdx, atSite_apply, Matrix.kroneckerMap_apply, hne]

/-- The one-particle reading at `xA`, between placed indices, when the sites differ. -/
theorem pairPlace_twoBody {xA xB : Q} (hne : xA ≠ xB) (A : Matrix S S ℂ) :
    (pairPlace xA xB)ᴴ * twoBody (atSite xA A) * pairPlace xA xB
      = A ⊗ₖ (1 : Matrix S S ℂ) := by
  unfold twoBody
  rw [Matrix.mul_add, Matrix.add_mul, pairPlace_first, pairPlace_second_other hne, add_zero]

/-- The one-particle reading, between placed indices, with both particles on one site. -/
theorem pairPlace_twoBody_same (x : Q) (A : Matrix S S ℂ) :
    (pairPlace x x)ᴴ * twoBody (atSite x A) * pairPlace x x
      = A ⊗ₖ (1 : Matrix S S ℂ) + (1 : Matrix S S ℂ) ⊗ₖ A := by
  unfold twoBody
  rw [Matrix.mul_add, Matrix.add_mul, pairPlace_first, pairPlace_second]

/-- **The placed ray**: the internal pair's ray `χ` with the first particle on `xA` and the
second on `xB`. -/
def placedPair (xA xB : Q) {χ : EuclideanSpace ℂ (S × S)} (hχ : χ ≠ 0) :
    GenArena ((Q × S) × (Q × S)) :=
  Projectivization.mk ℂ (Matrix.toEuclideanLin (pairPlace xA xB) χ)
    (toEuclideanLin_isometry_ne_zero (pairPlace_isometry xA xB) hχ)

/-- ★★ **The coincidence reading at the two sites is the internal pair's reading.** -/
theorem arenaObs_coincidence_placedPair (xA xB : Q) (A B : Matrix S S ℂ)
    {χ : EuclideanSpace ℂ (S × S)} (hχ : χ ≠ 0) :
    arenaObs (atSite xA A ⊗ₖ atSite xB B) (placedPair xA xB hχ)
      = arenaObs (A ⊗ₖ B) (Projectivization.mk ℂ χ hχ) := by
  rw [placedPair, arenaObs_mk_isometry (pairPlace_isometry xA xB), pairPlace_coincidence]

/-- ★★ **The one-particle reading at `xA` reads the first factor**, when the sites differ. -/
theorem arenaObs_twoBody_placedPair {xA xB : Q} (hne : xA ≠ xB) (A : Matrix S S ℂ)
    {χ : EuclideanSpace ℂ (S × S)} (hχ : χ ≠ 0) :
    arenaObs (twoBody (atSite xA A)) (placedPair xA xB hχ)
      = arenaObs (A ⊗ₖ (1 : Matrix S S ℂ)) (Projectivization.mk ℂ χ hχ) := by
  rw [placedPair, arenaObs_mk_isometry (pairPlace_isometry xA xB), pairPlace_twoBody hne]

/-- **On one site the one-particle reading is the sum of the two wings'**: the stronger
claim, without the sites different, fails. -/
theorem arenaObs_twoBody_placedPair_same (x : Q) (A : Matrix S S ℂ)
    {χ : EuclideanSpace ℂ (S × S)} (hχ : χ ≠ 0) :
    arenaObs (twoBody (atSite x A)) (placedPair x x hχ)
      = arenaObs (A ⊗ₖ (1 : Matrix S S ℂ)) (Projectivization.mk ℂ χ hχ)
        + arenaObs ((1 : Matrix S S ℂ) ⊗ₖ A) (Projectivization.mk ℂ χ hχ) := by
  rw [placedPair, arenaObs_mk_isometry (pairPlace_isometry x x), pairPlace_twoBody_same,
    arenaObs_add]

/-- The coincidence with the particles' labels exchanged reads zero, when the sites
differ. -/
theorem arenaObs_swapped_placedPair {xA xB : Q} (hne : xA ≠ xB) (A B : Matrix S S ℂ)
    {χ : EuclideanSpace ℂ (S × S)} (hχ : χ ≠ 0) :
    arenaObs (atSite xB B ⊗ₖ atSite xA A) (placedPair xA xB hχ) = 0 := by
  rw [placedPair, arenaObs_mk_isometry (pairPlace_isometry xA xB) _ hχ,
    pairPlace_swapped hne]
  simp [arenaObs]

end Place

/-! ### The singlet's weights on the internal pair -/

theorem singlet_ne_zero : singlet ≠ 0 := by
  intro h
  have := singlet_norm
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- The singlet's ray on the internal pair `Fin 2 × Fin 2`. -/
def singletSpinRay : GenArena (Fin 2 × Fin 2) := Projectivization.mk ℂ singlet singlet_ne_zero

/-- The singlet's joint weight, as a reading of its ray. -/
theorem arenaObs_jointSpinProj_singletSpinRay (s t : Sign) (a b : DetectorSetting) :
    arenaObs (spinProj s a ⊗ₖ spinProj t b) singletSpinRay = P_st a b s t := by
  have h : inner ℂ singlet (Matrix.toEuclideanLin (jointSpinProj s t a b) singlet)
      = (P_st a b s t : ℂ) := singlet_jointSpinProj_expectation s t a b
  rw [singletSpinRay, arenaObs_mk_eq_inner, singlet_norm, one_pow, div_one]
  have h' := congrArg Complex.re h
  rwa [Complex.ofReal_re] at h'

/-- The first wing's weight on the singlet: `1/2`. -/
theorem arenaObs_left_spinProj_singletSpinRay (s : Sign) (a : DetectorSetting) :
    arenaObs (spinProj s a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) singletSpinRay = 1 / 2 := by
  rw [← spinProj_add_eq_one a, Matrix.kronecker_add, arenaObs_add,
    arenaObs_jointSpinProj_singletSpinRay, arenaObs_jointSpinProj_singletSpinRay]
  have h := marginal_a_eq_half a a s
  rwa [Sign.sum_univ] at h

/-- The second wing's weight on the singlet: `1/2`. -/
theorem arenaObs_right_spinProj_singletSpinRay (t : Sign) (b : DetectorSetting) :
    arenaObs ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinProj t b) singletSpinRay = 1 / 2 := by
  rw [← spinProj_add_eq_one b, Matrix.add_kronecker, arenaObs_add,
    arenaObs_jointSpinProj_singletSpinRay, arenaObs_jointSpinProj_singletSpinRay]
  have h := marginal_b_eq_half b b t
  rwa [Sign.sum_univ] at h

/-! ### The singlet at two sites -/

section Lattice

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **The singlet placed at two sites**: the first particle on `xA`, the second on `xB`,
their internal pair in the singlet. -/
def latticeSinglet (xA xB : Q) : GenArena ((Q × Fin 2) × (Q × Fin 2)) :=
  placedPair xA xB singlet_ne_zero

/-- ★★★ **The singlet's four joint weights, read at two sites.** -/
theorem bell_weights_at_two_sites (xA xB : Q) (s t : Sign) (a b : DetectorSetting) :
    arenaObs (atSite xA (spinProj s a) ⊗ₖ atSite xB (spinProj t b)) (latticeSinglet xA xB)
      = P_st a b s t := by
  rw [latticeSinglet, arenaObs_coincidence_placedPair]
  exact arenaObs_jointSpinProj_singletSpinRay s t a b

/-- ★★ **Each wing's own weight is `1/2`**, whatever the other wing reads: the one-particle
reading at `xA`, the sites different. -/
theorem bell_wing_weight_at_site {xA xB : Q} (hne : xA ≠ xB) (s : Sign)
    (a : DetectorSetting) :
    arenaObs (twoBody (atSite xA (spinProj s a))) (latticeSinglet xA xB) = 1 / 2 := by
  rw [latticeSinglet, arenaObs_twoBody_placedPair hne]
  exact arenaObs_left_spinProj_singletSpinRay s a

/-- **With both particles on one site the one-particle reading is `1`, not `1/2`**: the
hypothesis that the sites differ cannot be dropped. -/
theorem bell_wing_weight_same_site (x : Q) (s : Sign) (a : DetectorSetting) :
    arenaObs (twoBody (atSite x (spinProj s a))) (latticeSinglet x x) = 1 := by
  rw [latticeSinglet, arenaObs_twoBody_placedPair_same]
  have h1 := arenaObs_left_spinProj_singletSpinRay s a
  have h2 := arenaObs_right_spinProj_singletSpinRay s a
  rw [singletSpinRay] at h1 h2
  rw [h1, h2]
  norm_num

/-- The correlation of the two wings' signs, read at the two sites. -/
def latticeCorrelation (xA xB : Q) (a b : DetectorSetting) : ℝ :=
  ∑ st : Sign × Sign, st.1.val * st.2.val
    * arenaObs (atSite xA (spinProj st.1 a) ⊗ₖ atSite xB (spinProj st.2 b))
        (latticeSinglet xA xB)

theorem latticeCorrelation_eq_correlation (xA xB : Q) (a b : DetectorSetting) :
    latticeCorrelation xA xB a b = correlation a b := by
  unfold latticeCorrelation correlation
  simp only [bell_weights_at_two_sites]

theorem latticeCorrelation_eq_neg_dotR (xA xB : Q) (a b : DetectorSetting) :
    latticeCorrelation xA xB a b = -(dotR a b) := by
  rw [latticeCorrelation_eq_correlation, Empirical.Bell.correlation_eq_neg_dot]

/-- The CHSH combination of the correlations read at the two sites, at the four settings of
`Empirical/QM/Bell.lean`. -/
def chshLattice (xA xB : Q) : ℝ :=
  latticeCorrelation xA xB chshA chshB - latticeCorrelation xA xB chshA chshB'
    + latticeCorrelation xA xB chshA' chshB + latticeCorrelation xA xB chshA' chshB'

/-- ★★★ **The CHSH value of the pair at two sites is `−2√2`.** -/
theorem chsh_lattice_eq_neg_two_sqrt_two (xA xB : Q) :
    chshLattice xA xB = -(2 * Real.sqrt 2) := by
  rw [chshLattice, latticeCorrelation_eq_correlation, latticeCorrelation_eq_correlation,
    latticeCorrelation_eq_correlation, latticeCorrelation_eq_correlation]
  exact chsh_singlet_at_optimal_angles

/-- ★★★ **And it exceeds the bound of every local hidden-variable model.** -/
theorem bellClassicalBound_lt_abs_chsh_lattice (xA xB : Q) :
    bellClassicalBoundValue < |chshLattice xA xB| := by
  rw [chsh_lattice_eq_neg_two_sqrt_two, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)]
  exact chsh_classical_bound_violated

end Lattice

/-! ### The Bell weights and the cone, for one ray of one arena -/

section Torus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L]
  {α : ι → Matrix (Fin 2) (Fin 2) ℂ} {β : Matrix (Fin 2) (Fin 2) ℂ}

/-- ★★★ **The Bell pair on the torus.** The singlet placed at the sites `xA`, `xB` of the
torus has the singlet's four joint weights there and the CHSH value `−2√2`, above the local
bound; and after the flow time `t` of two carriers with the lattice Dirac energy, outside
the cone of an apparatus near `c` by `m`, wing A's one-particle reading at `xA` of that ray
is the same for the apparatus's two settings `V`, `V'`, within
`4 ‖D‖ (‖V‖ + ‖V'‖) e^{−λ m} t`. -/
theorem bell_pair_on_torus (h : IsCliffordFamily α β) (J μ : ℝ) (c xA xB : ι → ZMod L)
    {Y : Set (ι → ZMod L)}
    {V V' : Matrix ((ι → ZMod L) × Fin 2) ((ι → ZMod L) × Fin 2) ℂ}
    (hVh : V.IsHermitian) (hV : SiteSuppG Prod.fst Y V)
    (hVh' : V'.IsHermitian) (hV' : SiteSuppG Prod.fst Y V') {lam ρ m : ℝ} (hlam : 0 < lam)
    (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) {t : ℝ} (ht : 0 ≤ t)
    (hout : 2 * |J| * Real.sinh lam / lam * t + ρ + m ≤ siteDist L c xA)
    {U U' : Matrix.unitaryGroup
      (((ι → ZMod L) × Fin 2) × ((ι → ZMod L) × Fin 2)) ℂ}
    (hU : U.val
      = exp (t • twoBody ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + V))))
    (hU' : U'.val
      = exp (t • twoBody ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + V')))) :
    (∀ (s t' : Sign) (a b : DetectorSetting),
        arenaObs (atSite xA (spinProj s a) ⊗ₖ atSite xB (spinProj t' b))
          (latticeSinglet xA xB) = P_st a b s t')
      ∧ bellClassicalBoundValue < |chshLattice xA xB|
      ∧ ∀ (s : Sign) (a : DetectorSetting),
        |arenaObs (twoBody (atSite xA (spinProj s a))) (arenaKick U (latticeSinglet xA xB))
            - arenaObs (twoBody (atSite xA (spinProj s a)))
              (arenaKick U' (latticeSinglet xA xB))|
          ≤ 4 * ‖atSite xA (spinProj s a)‖ * (‖V‖ + ‖V'‖) * Real.exp (-lam * m) * t :=
  ⟨fun s t' a b => bell_weights_at_two_sites xA xB s t' a b,
    bellClassicalBound_lt_abs_chsh_lattice xA xB,
    fun s a => abs_arenaObs_pair_two_settings_outside_cone h J μ c xA
      (siteSuppG_atSite xA (spinProj s a)) hVh hV hVh' hV' hlam hY ht hout hU hU'
      (latticeSinglet xA xB)⟩

end Torus

end CSD.RecordLayer

end
