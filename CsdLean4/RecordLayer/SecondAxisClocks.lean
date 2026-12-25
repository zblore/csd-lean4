/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TriangleOpenPreparation
public import CsdLean4.RecordLayer.ProjectorAmplitude

/-!
# The three clocks along the second and the third axis of the lattice

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 remainder (vi)(a), #447 (RS9). No new assumption: the arena, the energy matrix and
the gate are those of `torus_family_triangle_placed_clocks`.

In `torus_family_triangle_placed_clocks` the unit vector `n` labels the events; the run has its
moving clocks along the first axis of the lattice. Here the three clocks are turned: every
clock's ray is carried by the cyclic change of the lattice's axes together with the rotation of
the internal spin that takes `σ_x → σ_y → σ_z → σ_x`. That map commutes with the device's
uncoupled flow, and the gate "the two clocks' sites are not near on every axis" does not
distinguish the axes. So the six pointers of the run from the turned clocks are, at every flow
time, where the six pointers of the original run are.

* `arenaObs_arenaKick` — the reading of an operator on a kicked ray;
* ★ `freeShift_gateOp_of_symm` — a gate's pointer from two rays carried by a map that commutes
  with the flow and permutes the sites compatibly with the gate's relation;
* `axisEquiv`, `reindex_axisEquiv_deviceHamD` — the change of axes carries the device with the
  couplings `α` to the device with the couplings `α ∘ τ⁻¹`;
* `spinThird`, `spinThird_mul_pauli`, `spinTurn` — the rotation of the spin, `u σ_m = σ_{m+1} u`;
* `axisTurn` — a clock's ray turned; ★★ `arenaKick_idxFreeU_axisTurn` (**turning commutes with
  the device's flow**), ★ `arenaObs_siteSel_axisTurn` (**the turned clock occupies the site `x`
  with the weight with which the clock occupies `x ∘ τ`**);
* ★★ `freeShift_clocksNearGate_axisTurn` — the gate's pointer does not change when both clocks
  are turned;
* ★★ `placedClocksRunFrom_turned_pointers` — the six pointers of the run from three turned clocks
  are where those of the run from the three clocks are, at every flow time;
* ★★★ `torus_family_triangle_turned_axis` — **the six tick counts and the three readings of
  `torus_family_triangle_placed_clocks` hold for the run from the three clocks turned `j`
  times**: `j = 1` has the moving clocks along the second axis, `j = 2` along the third.

## Exact scope

* **Derived**: the readings along the second and third axes, from the flow of the same energy
  matrix and the same gate, by a symmetry of that energy matrix. Nothing is estimated again.
* **The turned clocks are other rays of the same arena.** The moving clock's turned ray is the
  image of the library's packet; that it is the library's packet built on the second axis is
  not proved here. What is proved is where it is: its site weights are the original's with the
  axes cycled, at every flow time.
* **Three axes, not every direction.** The lattice's symmetries permute the axes. A clock
  moving along a direction between the axes is not obtained this way.
* **Only the fibre where the six profiles vanish, and product starts**, as in the theorem used.

**TERM-SCOPE(Hamiltonian)**: "the device's energy matrix" is the Hermitian matrix `deviceHamD`
whose exponential is the uncoupled flow; no Hamiltonian vector field is constructed here.

References: `specs/BACKLOG.md` #446, #447; `specs/unified-record-spacetime-plan.md` (UD-344,
UD-422); `RecordLayer/ClockReadingTrianglePlacedClocks.lean`
(`torus_family_triangle_placed_clocks`, `clocksNearGate`);
`RecordLayer/TriangleOpenPreparation.lean` (`placedClocksRunFrom`, `placedTriple`);
`RecordLayer/UnifiedPlacedStart.lean`
(`freeShift_gateOp_placed`, the translations); `RecordLayer/UnifiedCoincidence.lean`
(`arenaObs_gateOp_prodRay`); `RecordLayer/RecordFormDirections.lean`
(`form_lorentzian_of_all_directions`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### A map of rays that commutes with the flow -/

section Generic

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  {A₀ : Matrix ι ι ℂ}

/-- The reading of an operator on a kicked ray is the reading of the conjugated operator. -/
theorem arenaObs_arenaKick (A : Matrix ι ι ℂ) (W : Matrix.unitaryGroup ι ℂ) (p : GenArena ι) :
    arenaObs A (arenaKick W p) = arenaObs (W.valᴴ * A * W.val) p := by
  rw [arenaObs, arenaObs, arenaDM_kick]
  congr 1
  rw [show W.val * arenaDM p * W.valᴴ * A = W.val * (arenaDM p * (W.valᴴ * A)) by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- ★ **A gate's pointer from two rays carried by a symmetry.** If `R` commutes with the
uncoupled flow, carries the weight at the site `s` to the weight at `π s` (also against `Y`),
and the gate's relation does not distinguish `(π s, π s′)` from `(s, s′)`, the pointer's
displacement from `(R p, R q)` is that from `(p, q)`. -/
theorem freeShift_gateOp_of_symm (hA : A₀.IsHermitian) (σ : ι → S) (r : S → S → Prop)
    [DecidableRel r] (Y : Matrix ι ι ℂ) (R : GenArena ι → GenArena ι) (π : S ≃ S)
    (hflow : ∀ t p, arenaKick (idxFreeU hA t) (R p) = R (arenaKick (idxFreeU hA t) p))
    (hsel : ∀ s p, arenaObs (siteSel σ s) (R p) = arenaObs (siteSel σ (π s)) p)
    (hselY : ∀ s p, arenaObs (siteSel σ s * Y) (R p) = arenaObs (siteSel σ (π s) * Y) p)
    (hr : ∀ s s', r (π s) (π s') ↔ r s s') (z : ℝ) (p q : GenArena ι) (t : ℝ) :
    freeShift (compositeH_isHermitian hA hA) (gateOp σ σ r Y) z (prodRay (R p) (R q)) t
      = freeShift (compositeH_isHermitian hA hA) (gateOp σ σ r Y) z (prodRay p q) t := by
  rw [freeShift_prodRay hA hA, freeShift_prodRay hA hA]
  unfold coincShift
  refine congrArg (fun x => -2 * z * x) (intervalIntegral.integral_congr fun u _ => ?_)
  simp only [hflow, arenaObs_gateOp_prodRay, hsel, hselY]
  refine Fintype.sum_equiv π _ _ fun s => Fintype.sum_equiv π _ _ fun s' => ?_
  simp only [hr]

end Generic

/-! ### The change of axes and the rotation of the spin -/

section Axes

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L]

/-- **The change of the lattice's axes by a permutation `τ`**, on the device's index: the site
`x` goes to `x ∘ τ⁻¹`. -/
def axisEquiv (τ : Equiv.Perm ι) :
    ((ι → ZMod L) × S) × Fin 2 ≃ ((ι → ZMod L) × S) × Fin 2 :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.arrowCongr τ (Equiv.refl (ZMod L))) (Equiv.refl S))
    (Equiv.refl (Fin 2))

omit [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [NeZero L] in
theorem axisEquiv_symm_apply (τ : Equiv.Perm ι) (p : ((ι → ZMod L) × S) × Fin 2) :
    (axisEquiv τ).symm p = ((p.1.1 ∘ τ, p.1.2), p.2) := by
  obtain ⟨⟨s, a⟩, i⟩ := p
  rfl

omit [Fintype S] [DecidableEq S] [NeZero L] in
/-- ★ **The change of axes carries the device with the couplings `α` to the device with the
couplings `α ∘ τ⁻¹`.** -/
theorem reindex_axisEquiv_deviceHamD (α : ι → Matrix S S ℂ) (β : Matrix S S ℂ)
    (J μ₀ μ₁ : ℝ) (τ : Equiv.Perm ι) :
    Matrix.reindex (axisEquiv τ) (axisEquiv τ) (deviceHamD (L := L) α β J μ₀ μ₁)
      = deviceHamD (L := L) (fun l => α (τ.symm l)) β J μ₀ μ₁ := by
  ext ⟨⟨x, a⟩, i⟩ ⟨⟨y, b⟩, j⟩
  have h0 : (y ∘ τ = x ∘ τ) = (y = x) := propext
    ⟨fun h => funext fun m => by simpa using congrFun h (τ.symm m), fun h => by rw [h]⟩
  have h1 : ∀ l, (y ∘ τ = x ∘ τ + Pi.single l 1) = (y = x + Pi.single (τ l) 1) := fun l =>
    propext ⟨fun h => funext fun m => by
      have := congrFun h (τ.symm m)
      simpa [Pi.single_apply, Equiv.symm_apply_eq] using this, fun h => funext fun m => by
      have := congrFun h (τ m)
      simpa [Pi.single_apply] using this⟩
  have h2 : ∀ l, (y ∘ τ = x ∘ τ - Pi.single l 1) = (y = x - Pi.single (τ l) 1) := fun l =>
    propext ⟨fun h => funext fun m => by
      have := congrFun h (τ.symm m)
      simpa [Pi.single_apply, Equiv.symm_apply_eq] using this, fun h => funext fun m => by
      have := congrFun h (τ m)
      simpa [Pi.single_apply] using this⟩
  have hs : ∑ l, (J : ℂ) * (-Complex.I)
        * ((if y = x + Pi.single (τ l) 1 then (1 : ℂ) else 0)
          - (if y = x - Pi.single (τ l) 1 then (1 : ℂ) else 0)) * α l a b
      = ∑ l, (J : ℂ) * (-Complex.I)
        * ((if y = x + Pi.single l 1 then (1 : ℂ) else 0)
          - (if y = x - Pi.single l 1 then (1 : ℂ) else 0)) * α (τ.symm l) a b :=
    Fintype.sum_equiv τ _ _ fun l => by rw [Equiv.symm_apply_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, axisEquiv_symm_apply, deviceHamD,
    Matrix.blockDiagonal_apply, latticeDiracHam, Matrix.of_apply, h0, h1, h2, hs]

/-! ### The internal rotation -/

variable (v : Matrix.unitaryGroup S ℂ)

omit [DecidableEq S] in
/-- The entry of `(1 ⊗ v) M`. -/
theorem one_kronecker_mul_apply {X : Type*} [Fintype X] [DecidableEq X] (w : Matrix S S ℂ)
    (M : Matrix (X × S) (X × S) ℂ) (x : X) (a : S) (q : X × S) :
    (((1 : Matrix X X ℂ) ⊗ₖ w) * M) (x, a) q = ∑ c, w a c * M (x, c) q := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  simp

omit [DecidableEq S] in
/-- The entry of `M (1 ⊗ v)`. -/
theorem mul_one_kronecker_apply {X : Type*} [Fintype X] [DecidableEq X] (w : Matrix S S ℂ)
    (M : Matrix (X × S) (X × S) ℂ) (p : X × S) (y : X) (b : S) :
    (M * ((1 : Matrix X X ℂ) ⊗ₖ w)) p (y, b) = ∑ c, M p (y, c) * w c b := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype S] [DecidableEq S] [NeZero L] in
/-- An entry of the lattice's energy matrix is a combination of the couplings' entries whose
coefficients depend on the two sites only. -/
theorem latticeDiracHam_apply_coeff (J μ : ℝ) (x y : ι → ZMod L) :
    ∃ (K : ι → ℂ) (m : ℂ), ∀ (α : ι → Matrix S S ℂ) (β : Matrix S S ℂ) (a b : S),
      latticeDiracHam (L := L) α β J μ (x, a) (y, b) = ∑ l, K l * α l a b + m * β a b :=
  ⟨fun l => (J : ℂ) * (-Complex.I) * ((if y = x + Pi.single l 1 then 1 else 0)
      - (if y = x - Pi.single l 1 then 1 else 0)), (μ : ℂ) * (if y = x then 1 else 0),
    fun _ _ _ _ => rfl⟩

omit [DecidableEq S] in
/-- ★ **An internal map that intertwines the couplings intertwines the lattice's energy
matrices.** -/
theorem one_kronecker_mul_latticeDiracHam {α α' : ι → Matrix S S ℂ} {β : Matrix S S ℂ}
    (w : Matrix S S ℂ) (hα : ∀ l, w * α' l = α l * w) (hβ : w * β = β * w) (J μ : ℝ) :
    ((1 : Matrix (ι → ZMod L) (ι → ZMod L) ℂ) ⊗ₖ w) * latticeDiracHam (L := L) α' β J μ
      = latticeDiracHam (L := L) α β J μ * ((1 : Matrix (ι → ZMod L) (ι → ZMod L) ℂ) ⊗ₖ w) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  have hα' : ∀ l, ∑ c, w a c * α' l c b = ∑ c, α l a c * w c b := fun l => by
    have := congrFun (congrFun (hα l) a) b
    simpa only [Matrix.mul_apply] using this
  have hβ' : ∑ c, w a c * β c b = ∑ c, β a c * w c b := by
    have := congrFun (congrFun hβ a) b
    simpa only [Matrix.mul_apply] using this
  obtain ⟨K, m, hK⟩ := latticeDiracHam_apply_coeff (S := S) (L := L) J μ x y
  rw [one_kronecker_mul_apply, mul_one_kronecker_apply]
  simp only [hK, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have e1 : ∀ (k : ℂ) (n : Matrix S S ℂ),
      ∑ c, w a c * (k * n c b) = k * ∑ c, w a c * n c b := fun k n => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have e2 : ∀ (k : ℂ) (n : Matrix S S ℂ),
      ∑ c, k * n a c * w c b = k * ∑ c, n a c * w c b := fun k n => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun l _ => ?_).trans Finset.sum_comm)
    exact (e1 (K l) (α' l)).trans ((congrArg (K l * ·) (hα' l)).trans (e2 (K l) (α l)).symm)
  · exact (e1 m β).trans ((congrArg (m * ·) hβ').trans (e2 m β).symm)

/-- **The internal rotation on the device's index**: `1 ⊗ v` on each level. -/
def spinKick : Matrix.unitaryGroup (((ι → ZMod L) × S) × Fin 2) ℂ :=
  ⟨Matrix.blockDiagonal fun _ : Fin 2 => (1 : Matrix (ι → ZMod L) (ι → ZMod L) ℂ) ⊗ₖ v.val, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    have h : v.val * v.valᴴ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.1 v.2
      rwa [Matrix.star_eq_conjTranspose] at this
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, h, Matrix.one_kronecker_one]
    exact Matrix.blockDiagonal_one⟩

theorem spinKick_val :
    (spinKick (ι := ι) (L := L) v).val
      = Matrix.blockDiagonal fun _ : Fin 2 =>
          (1 : Matrix (ι → ZMod L) (ι → ZMod L) ℂ) ⊗ₖ v.val := rfl

/-- ★ **The internal rotation intertwines the two devices.** -/
theorem spinKick_mul_deviceHamD {α α' : ι → Matrix S S ℂ} {β : Matrix S S ℂ}
    (hα : ∀ l, v.val * α' l = α l * v.val) (hβ : v.val * β = β * v.val) (J μ₀ μ₁ : ℝ) :
    (spinKick (ι := ι) (L := L) v).val * deviceHamD (L := L) α' β J μ₀ μ₁
      = deviceHamD (L := L) α β J μ₀ μ₁ * (spinKick (ι := ι) (L := L) v).val := by
  rw [spinKick_val, deviceHamD, deviceHamD, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_mul]
  congr 1
  funext i
  exact one_kronecker_mul_latticeDiracHam v.val hα hβ J _

/-- A unitary that intertwines two matrices intertwines their exponentials. -/
theorem exp_mul_unitary_of_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix.unitaryGroup n ℂ) {X Y : Matrix n n ℂ} (h : X * V.val = V.val * Y) :
    exp X * V.val = V.val * exp Y := by
  have h1 : V.val * star V.val = 1 := Unitary.mul_star_self_of_mem V.2
  have h2 : star V.val * V.val = 1 := Unitary.star_mul_self_of_mem V.2
  have hinv : V.val⁻¹ = star V.val := Matrix.inv_eq_right_inv h1
  have hu : IsUnit V.val := ⟨⟨V.val, star V.val, h1, h2⟩, rfl⟩
  have hX : X = V.val * Y * V.val⁻¹ := by
    rw [hinv, ← h, Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [hX, Matrix.exp_conj _ _ hu, hinv, Matrix.mul_assoc, h2, Matrix.mul_one]

variable (τ : Equiv.Perm ι)

/-- **A clock's ray turned**: the change of axes, then the internal rotation. -/
def axisTurnOf (p : GenArena (((ι → ZMod L) × S) × Fin 2)) :
    GenArena (((ι → ZMod L) × S) × Fin 2) :=
  arenaKick (spinKick v) (idxArenaEquiv (axisEquiv τ) p)

/-- ★★ **Turning commutes with the device's uncoupled flow**, when the internal rotation
carries the coupling of the axis `m` to the coupling of the axis `τ m` and fixes the mass
term. -/
theorem arenaKick_idxFreeU_axisTurnOf {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}
    {J μ₀ μ₁ : ℝ} (hD : (deviceHamD (L := L) α β J μ₀ μ₁).IsHermitian)
    (hα : ∀ l, v.val * α (τ.symm l) = α l * v.val) (hβ : v.val * β = β * v.val) (t : ℝ)
    (p : GenArena (((ι → ZMod L) × S) × Fin 2)) :
    arenaKick (idxFreeU hD t) (axisTurnOf v τ p)
      = axisTurnOf v τ (arenaKick (idxFreeU hD t) p) := by
  unfold axisTurnOf
  rw [← arenaKick_reindex, arenaKick_arenaKick, arenaKick_arenaKick]
  refine congrArg (fun W => arenaKick W (idxArenaEquiv (axisEquiv τ) p)) (Subtype.ext ?_)
  show (idxFreeU hD t).val * (spinKick v).val
    = (spinKick v).val * (idxUnitary (axisEquiv τ) (idxFreeU hD t)).val
  rw [idxUnitary_val, idxFreeU_val, reindex_exp_smul]
  refine exp_mul_unitary_of_mul_eq (spinKick v) ?_
  have hre : Matrix.reindex (axisEquiv τ) (axisEquiv τ)
      ((-Complex.I) • deviceHamD (L := L) α β J μ₀ μ₁)
        = (-Complex.I) • deviceHamD (L := L) (fun l => α (τ.symm l)) β J μ₀ μ₁ := by
    rw [← reindex_axisEquiv_deviceHamD]
    rfl
  rw [hre, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    spinKick_mul_deviceHamD v hα hβ]

/-- The reading of an operator on a turned ray. -/
theorem arenaObs_axisTurnOf (A B : Matrix (((ι → ZMod L) × S) × Fin 2)
      (((ι → ZMod L) × S) × Fin 2) ℂ)
    (h : (spinKick (ι := ι) (L := L) v).valᴴ * A * (spinKick (ι := ι) (L := L) v).val
      = Matrix.reindex (axisEquiv τ) (axisEquiv τ) B)
    (p : GenArena (((ι → ZMod L) × S) × Fin 2)) :
    arenaObs A (axisTurnOf v τ p) = arenaObs B p := by
  unfold axisTurnOf
  rw [arenaObs_arenaKick, h, arenaObs_reindex]

/-- An operator that commutes with the internal rotation is fixed by its conjugation. -/
theorem spinKick_conj_of_comm {A : Matrix (((ι → ZMod L) × S) × Fin 2)
      (((ι → ZMod L) × S) × Fin 2) ℂ}
    (h : (spinKick (ι := ι) (L := L) v).val * A = A * (spinKick (ι := ι) (L := L) v).val) :
    (spinKick (ι := ι) (L := L) v).valᴴ * A * (spinKick (ι := ι) (L := L) v).val = A := by
  have h2 : (spinKick (ι := ι) (L := L) v).valᴴ * (spinKick (ι := ι) (L := L) v).val = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem (spinKick (ι := ι) (L := L) v).2
  rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, h2, Matrix.one_mul]

/-- The internal rotation commutes with a site projector. -/
theorem spinKick_mul_siteSel (s : ι → ZMod L) :
    (spinKick (ι := ι) (L := L) v).val * siteSel (deviceSiteD (S := S)) s
      = siteSel (deviceSiteD (S := S)) s * (spinKick (ι := ι) (L := L) v).val := by
  ext ⟨⟨x, a⟩, i⟩ ⟨⟨y, b⟩, j⟩
  rw [siteSel, Matrix.mul_diagonal, Matrix.diagonal_mul, spinKick_val]
  simp only [Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    deviceSiteD]
  by_cases hxy : x = y
  · subst hxy
    by_cases hij : i = j <;> by_cases hs : x = s <;> simp [hij, hs]
  · simp [hxy]

/-- The internal rotation commutes with the level swap. -/
theorem spinKick_mul_levelSwap :
    (spinKick (ι := ι) (L := L) v).val * levelSwap ((ι → ZMod L) × S)
      = levelSwap ((ι → ZMod L) × S) * (spinKick (ι := ι) (L := L) v).val := by
  ext ⟨u, i⟩ ⟨w, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (w, i),
    Finset.sum_eq_single (u, j)]
  · simp only [spinKick_val, Matrix.blockDiagonal_apply, levelSwap, Matrix.of_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  · rintro ⟨r, l⟩ - hne
    simp only [spinKick_val, Matrix.blockDiagonal_apply, levelSwap, Matrix.of_apply]
    by_cases h1 : l = j
    · by_cases h2 : u = r
      · exact absurd (by rw [h1, h2]) hne
      · simp [h2]
    · simp [h1]
  · simp
  · rintro ⟨r, l⟩ - hne
    simp only [spinKick_val, Matrix.blockDiagonal_apply, levelSwap, Matrix.of_apply]
    by_cases h1 : i = l
    · by_cases h2 : r = w
      · exact absurd (by rw [h1, h2]) hne
      · simp [h2]
    · simp [h1]
  · simp

omit [DecidableEq ι] [Fintype S] [NeZero L] in
/-- The change of axes carries the projector on the site `s ∘ τ` to the projector on `s`. -/
theorem reindex_axisEquiv_siteSel (s : ι → ZMod L) :
    Matrix.reindex (axisEquiv τ) (axisEquiv τ) (siteSel (deviceSiteD (S := S)) (s ∘ τ))
      = siteSel (deviceSiteD (S := S)) s := by
  ext p q
  have h0 : (p.1.1 ∘ τ = s ∘ τ) = (p.1.1 = s) := propext
    ⟨fun h => funext fun m => by simpa using congrFun h (τ.symm m), fun h => by rw [h]⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, siteSel, siteSel, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  simp only [axisEquiv_symm_apply, deviceSiteD, h0]
  by_cases hpq : p = q <;> simp [hpq]

omit [DecidableEq ι] [Fintype S] [NeZero L] in
/-- The change of axes fixes the level swap. -/
theorem reindex_axisEquiv_levelSwap :
    Matrix.reindex (axisEquiv (S := S) (L := L) τ) (axisEquiv τ)
        (levelSwap ((ι → ZMod L) × S)) = levelSwap ((ι → ZMod L) × S) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  have hinj : ∀ a b : (ι → ZMod L) × S,
      (Prod.map (⇑(Equiv.arrowCongr τ (Equiv.refl (ZMod L))).symm) id a
        = Prod.map (⇑(Equiv.arrowCongr τ (Equiv.refl (ZMod L))).symm) id b) = (a = b) :=
    fun a b => propext
      (Function.Injective.prodMap (Equiv.injective _) Function.injective_id).eq_iff
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, levelSwap, Matrix.of_apply,
    axisEquiv, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Equiv.refl_symm, Equiv.coe_refl, id_eq, hinj]

/-- ★ **The turned ray's weight at the site `s` is the ray's weight at `s ∘ τ`.** -/
theorem arenaObs_siteSel_axisTurnOf (s : ι → ZMod L)
    (p : GenArena (((ι → ZMod L) × S) × Fin 2)) :
    arenaObs (siteSel (deviceSiteD (S := S)) s) (axisTurnOf v τ p)
      = arenaObs (siteSel (deviceSiteD (S := S)) (s ∘ τ)) p :=
  arenaObs_axisTurnOf v τ _ _
    ((spinKick_conj_of_comm v (spinKick_mul_siteSel v s)).trans
      (reindex_axisEquiv_siteSel τ s).symm) p

/-- The same against the level swap. -/
theorem arenaObs_siteSel_levelSwap_axisTurnOf (s : ι → ZMod L)
    (p : GenArena (((ι → ZMod L) × S) × Fin 2)) :
    arenaObs (siteSel (deviceSiteD (S := S)) s * levelSwap ((ι → ZMod L) × S))
        (axisTurnOf v τ p)
      = arenaObs (siteSel (deviceSiteD (S := S)) (s ∘ τ) * levelSwap ((ι → ZMod L) × S)) p := by
  refine arenaObs_axisTurnOf v τ _ _ ?_ p
  have hc : (spinKick (ι := ι) (L := L) v).val
        * (siteSel (deviceSiteD (S := S)) s * levelSwap ((ι → ZMod L) × S))
      = siteSel (deviceSiteD (S := S)) s * levelSwap ((ι → ZMod L) × S)
        * (spinKick (ι := ι) (L := L) v).val := by
    rw [← Matrix.mul_assoc, spinKick_mul_siteSel, Matrix.mul_assoc, spinKick_mul_levelSwap,
      Matrix.mul_assoc]
  rw [spinKick_conj_of_comm v hc]
  have hm := Matrix.reindex_mul (axisEquiv (S := S) (L := L) τ)
    (siteSel (deviceSiteD (S := S)) (s ∘ τ)) (levelSwap ((ι → ZMod L) × S))
  rw [reindex_axisEquiv_siteSel, reindex_axisEquiv_levelSwap] at hm
  exact hm

end Axes

/-! ### The three clocks turned -/

section Clocks

variable {L : ℕ} [NeZero L]

/-- **The rotation of the spin by a third of a turn about `(1, 1, 1)`.** -/
def spinThird : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨1 / 2, -(1 / 2)⟩, ⟨-(1 / 2), -(1 / 2)⟩; ⟨1 / 2, -(1 / 2)⟩, ⟨1 / 2, 1 / 2⟩]

theorem spinThird_mul_pauli_zero : spinThird * pauli 0 = pauli 1 * spinThird := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinThird, pauli, diracSx, CV.diracSy, diracSz, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff]

theorem spinThird_mul_pauli_one : spinThird * pauli 1 = pauli 2 * spinThird := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinThird, pauli, diracSx, CV.diracSy, diracSz, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff]

theorem spinThird_mul_pauli_two : spinThird * pauli 2 = pauli 0 * spinThird := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinThird, pauli, diracSx, CV.diracSy, diracSz, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff]

theorem spinThird_mul_star : spinThird * star spinThird = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinThird, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      Complex.ext_iff] <;> norm_num

/-- **The cyclic change of the three axes**: the first to the second, the second to the third,
the third to the first. -/
def axisCycle : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := by decide
  right_inv := by decide

/-- ★ **The rotation carries the Pauli matrix of an axis to that of the next.** -/
theorem spinThird_mul_pauli (m : Fin 3) :
    spinThird * pauli m = pauli (axisCycle m) * spinThird := by
  fin_cases m
  · exact spinThird_mul_pauli_zero
  · exact spinThird_mul_pauli_one
  · exact spinThird_mul_pauli_two

/-- The rotation on the internal space of the device, `1 ⊗ u`. -/
def spinTurn : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  ⟨(1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinThird, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, ← Matrix.star_eq_conjTranspose, spinThird_mul_star,
      Matrix.one_kronecker_one]⟩

theorem spinTurn_mul_coupling (l : Fin 3) :
    spinTurn.val * (pauli 0 ⊗ₖ pauli (axisCycle.symm l)) = (pauli 0 ⊗ₖ pauli l) * spinTurn.val := by
  show ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinThird) * (pauli 0 ⊗ₖ pauli (axisCycle.symm l))
    = (pauli 0 ⊗ₖ pauli l) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinThird)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    spinThird_mul_pauli, Equiv.apply_symm_apply]

theorem spinTurn_mul_mass :
    spinTurn.val * (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      = (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * spinTurn.val := by
  show ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinThird) * (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    = (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinThird)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_one, Matrix.one_mul]

/-- **A clock's ray turned to the next axis.** -/
def axisTurn (p : GenArena (ChartIdx L)) : GenArena (ChartIdx L) :=
  axisTurnOf spinTurn axisCycle p

/-- The sites under the change of axes. -/
def axisSites : (Fin 3 → ZMod L) ≃ (Fin 3 → ZMod L) where
  toFun s := s ∘ axisCycle
  invFun s := s ∘ axisCycle.symm
  left_inv s := by
    funext i
    simp
  right_inv s := by
    funext i
    simp

/-- ★★ **Turning commutes with the device's uncoupled flow.** -/
theorem arenaKick_idxFreeU_axisTurn {J μ₀ μ₁ : ℝ}
    (hD : (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) J μ₀ μ₁).IsHermitian) (t : ℝ)
    (p : GenArena (ChartIdx L)) :
    arenaKick (idxFreeU hD t) (axisTurn p) = axisTurn (arenaKick (idxFreeU hD t) p) :=
  arenaKick_idxFreeU_axisTurnOf spinTurn axisCycle hD spinTurn_mul_coupling spinTurn_mul_mass
    t p

/-- ★ **The turned clock occupies the site `s` with the weight with which the clock occupies
`s ∘ τ`**: a weight on the first axis becomes the same weight on the second. -/
theorem arenaObs_siteSel_axisTurn (s : Fin 3 → ZMod L) (p : GenArena (ChartIdx L)) :
    arenaObs (siteSel (deviceSiteD (S := Fin 2 × Fin 2)) s) (axisTurn p)
      = arenaObs (siteSel (deviceSiteD (S := Fin 2 × Fin 2)) (s ∘ axisCycle)) p :=
  arenaObs_siteSel_axisTurnOf spinTurn axisCycle s p

/-- ★★ **The gate's pointer does not change when both clocks are turned.** -/
theorem freeShift_clocksNearGate_axisTurn {J μ₀ μ₁ : ℝ}
    (hD : (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) J μ₀ μ₁).IsHermitian) (k : ℕ) (z : ℝ)
    (p q : GenArena (ChartIdx L)) (t : ℝ) :
    freeShift (compositeH_isHermitian hD hD) (clocksNearGate L k) z
        (prodRay (axisTurn p) (axisTurn q)) t
      = freeShift (compositeH_isHermitian hD hD) (clocksNearGate L k) z (prodRay p q) t := by
  unfold clocksNearGate
  exact freeShift_gateOp_of_symm hD _ _ _ axisTurn axisSites
    (arenaKick_idxFreeU_axisTurn hD) (fun s p => arenaObs_siteSel_axisTurn s p)
    (fun s p => arenaObs_siteSel_levelSwap_axisTurnOf spinTurn axisCycle s p)
    (fun s s' => not_congr ⟨fun h i => by
      have := h (axisCycle.symm i)
      simpa [axisSites] using this, fun h i => h (axisCycle i)⟩) z p q t

/-- The same for the clocks turned `j` times. -/
theorem freeShift_clocksNearGate_axisTurn_iterate {J μ₀ μ₁ : ℝ}
    (hD : (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) J μ₀ μ₁).IsHermitian) (k : ℕ) (j : ℕ)
    (z : ℝ) (p q : GenArena (ChartIdx L)) (t : ℝ) :
    freeShift (compositeH_isHermitian hD hD) (clocksNearGate L k) z
        (prodRay (axisTurn^[j] p) (axisTurn^[j] q)) t
      = freeShift (compositeH_isHermitian hD hD) (clocksNearGate L k) z (prodRay p q) t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      freeShift_clocksNearGate_axisTurn hD, ih]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The three placed clocks, each turned `j` times.** -/
def turnedTriple {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (j : ℕ) : GenArena (ThreeIdx L) :=
  prodRay
    (prodRay
      (axisTurn^[j] (placedRay L Q k ![-2400, 0, 0]
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))))
      (axisTurn^[j] (placedRay L Q k ![14688, 0, 0]
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))))
    (axisTurn^[j] (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)))

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★ **The six pointers of the run from three turned clocks are where the six pointers of
the run from the three clocks are**, at every flow time, on the fibre where the six profiles
vanish. -/
theorem placedClocksRunFrom_turned_pointers (Q k : ℕ) {m : ℕ} (e : ThreeIdx L ≃ Fin (m + 1))
    (j : ℕ) (A B C : GenArena (ChartIdx L)) (s : ℝ) :
    (placedClocksRunFrom L Q k e
        (prodRay (prodRay (axisTurn^[j] A) (axisTurn^[j] B)) (axisTurn^[j] C))
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) s,
      placedClocksRunFrom L Q k e (prodRay (prodRay A B) C)
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) s) ∈
      {xy : HexaSigma m × HexaSigma m | xy.1.1.1.1.1.1.2 = xy.2.1.1.1.1.1.2
        ∧ xy.1.1.1.1.1.2 = xy.2.1.1.1.1.2 ∧ xy.1.1.1.1.2 = xy.2.1.1.1.2
        ∧ xy.1.1.1.2 = xy.2.1.1.2 ∧ xy.1.1.2 = xy.2.1.2 ∧ xy.1.2 = xy.2.2} := by
  have hDev := deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
    (famMovMu k + 16 / (Q : ℝ))
  have h3 := compositeH_three_isHermitian hDev hDev hDev
  have hGn := clocksNearGate_isHermitian (L := L) k
  have hψm := scaledTrainF_lift_zero (16 / (10 * (Q : ℝ)))
  have hrun := fun P : GenArena (ThreeIdx L) => hexaRun_eq e h3
    (pairObs_isHermitian (μ := ChartIdx L) (pairEquiv31 (ChartIdx L) (ChartIdx L) (ChartIdx L))
      hGn)
    (pairObs_isHermitian (μ := ChartIdx L) (pairEquiv13 (ChartIdx L) (ChartIdx L) (ChartIdx L))
      hGn)
    (G₃ := pairObs (pairEquiv21 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksNearGate L k))
    (G₄ := pairObs (pairEquiv12 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksNearGate L k))
    (G₅ := pairObs (pairEquiv32 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksNearGate L k))
    (G₆ := pairObs (pairEquiv23 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksNearGate L k))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    P
    (θ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (χ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ξ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ζ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (η := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    hψm hψm hψm hψm hψm hψm s
  obtain ⟨z, hz⟩ : ∃ z : ℝ,
      z = (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0 := ⟨_, rfl⟩
  have hT := fun p q : GenArena (ChartIdx L) =>
    freeShift_clocksNearGate_axisTurn_iterate hDev k j z p q s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun x : HexaSigma m => x.1.1.1.1.1.2) (hrun _)).trans
      ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
        (hz ▸ ((freeShift_pair31 hDev hDev hDev z _ _ _ s (clocksNearGate L k)).trans
          ((hT C A).trans
            (freeShift_pair31 hDev hDev hDev z A B C s (clocksNearGate L k)).symm)))).trans
        (congrArg (fun x : HexaSigma m => x.1.1.1.1.1.2) (hrun _)).symm)
  · exact (congrArg (fun x : HexaSigma m => x.1.1.1.1.2) (hrun _)).trans
      ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
        (hz ▸ ((freeShift_pair13 hDev hDev hDev z _ _ _ s (clocksNearGate L k)).trans
          ((hT A C).trans
            (freeShift_pair13 hDev hDev hDev z A B C s (clocksNearGate L k)).symm)))).trans
        (congrArg (fun x : HexaSigma m => x.1.1.1.1.2) (hrun _)).symm)
  · exact (congrArg (fun x : HexaSigma m => x.1.1.1.2) (hrun _)).trans
      ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
        (hz ▸ ((freeShift_pair21 hDev hDev hDev z _ _ _ s (clocksNearGate L k)).trans
          ((hT B A).trans
            (freeShift_pair21 hDev hDev hDev z A B C s (clocksNearGate L k)).symm)))).trans
        (congrArg (fun x : HexaSigma m => x.1.1.1.2) (hrun _)).symm)
  · exact (congrArg (fun x : HexaSigma m => x.1.1.2) (hrun _)).trans
      ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
        (hz ▸ ((freeShift_pair12 hDev hDev hDev z _ _ _ s (clocksNearGate L k)).trans
          ((hT A B).trans
            (freeShift_pair12 hDev hDev hDev z A B C s (clocksNearGate L k)).symm)))).trans
        (congrArg (fun x : HexaSigma m => x.1.1.2) (hrun _)).symm)
  · exact (congrArg (fun x : HexaSigma m => x.1.2) (hrun _)).trans
      ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
        (hz ▸ ((freeShift_pair32 hDev hDev hDev z _ _ _ s (clocksNearGate L k)).trans
          ((hT C B).trans
            (freeShift_pair32 hDev hDev hDev z A B C s (clocksNearGate L k)).symm)))).trans
        (congrArg (fun x : HexaSigma m => x.1.2) (hrun _)).symm)
  · exact (congrArg (fun x : HexaSigma m => x.2) (hrun _)).trans
      ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
        (hz ▸ ((freeShift_pair23 hDev hDev hDev z _ _ _ s (clocksNearGate L k)).trans
          ((hT B C).trans
            (freeShift_pair23 hDev hDev hDev z A B C s (clocksNearGate L k)).symm)))).trans
        (congrArg (fun x : HexaSigma m => x.2) (hrun _)).symm)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The triangle with the three clocks along another axis of the lattice.** The family
`k ≥ 1`, `L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`, `T = 2560 Q k`, `n` a unit vector, events with
`q − p = (T, T • (3/5) n)` and `s − q = (T, −T • (3/5) n)`. In the one flow of the three clocks'
carrier with its six gated pointers, started from the three placed clocks each turned `j` times
(`j = 1`: the moving clocks along the second axis; `j = 2`: along the third), the six pointers
have tick counts at the reading times of `torus_family_triangle_placed_clocks`; with the rest
tick `2π/(16/Q)` the out clock's reading, the returning clock's and the resting clock's are
within `10 Q`, `11 Q` and `14 Q` of the proper times of `q − p`, `s − q` and `s − p`, and the
third exceeds the sum of the first two by at least `1024 Q k − 35 Q`. The unit vector `n` is the
direction of `E` assigned to that axis; the assignment is supplied. -/
theorem torus_family_triangle_turned_axis {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {m : ℕ} (e : ThreeIdx L ≃ Fin (m + 1)) (j : ℕ)
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k)) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E}
    (hpq : q - p = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n)))) :
    ∃ NAp NCp NAq NBq NBs NCs : ℕ,
      IsTickCount {x : HexaSigma m | x.1.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.1.1.2 ∈ displayArc}
            (placedClocksRunFrom L Q k e (turnedTriple hk hQ hL j)
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) tAp NAp
      ∧ IsTickCount {x : HexaSigma m | x.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.1.2 ∈ displayArc}
            (placedClocksRunFrom L Q k e (turnedTriple hk hQ hL j)
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) tCp NCp
      ∧ IsTickCount {x : HexaSigma m | x.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.2 ∈ displayArc}
            (placedClocksRunFrom L Q k e (turnedTriple hk hQ hL j)
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) tAq NAq
      ∧ IsTickCount {x : HexaSigma m | x.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.2 ∈ displayArc}
            (placedClocksRunFrom L Q k e (turnedTriple hk hQ hL j)
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) tBq NBq
      ∧ IsTickCount {x : HexaSigma m | x.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.2 ∈ displayArc}
            (placedClocksRunFrom L Q k e (turnedTriple hk hQ hL j)
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) tBs NBs
      ∧ IsTickCount {x : HexaSigma m | x.2 ∈ readyArc 2}
          {x : HexaSigma m | x.2 ∈ displayArc}
            (placedClocksRunFrom L Q k e (turnedTriple hk hQ hL j)
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) tCs NCs
      ∧ (|((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (q - p)| ≤ (10 : ℝ) * Q)
      ∧ (|((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - q)| ≤ (11 : ℝ) * Q)
      ∧ (|((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - p)| ≤ (14 : ℝ) * Q)
      ∧ (1024 * (Q : ℝ) * k - 35 * Q
          ≤ ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))) := by
  obtain ⟨NAp, NCp, NAq, NBq, NBs, NCs, hNAp, hNCp, hNAq, hNBq, hNBs, hNCs, b1, b2, b3, b4⟩ :=
    torus_family_triangle_placed_clocks hk hQ hL e hAp hCp hAq hBq hBs hCs hn hpq hqs
  have hp := fun s : ℝ => placedClocksRunFrom_turned_pointers Q k e j
    (placedRay L Q k ![-2400, 0, 0]
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
    (placedRay L Q k ![14688, 0, 0]
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))
    (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) s
  refine ⟨NAp, NCp, NAq, NBq, NBs, NCs, ?_, ?_, ?_, ?_, ?_, ?_, b1, b2, b3, b4⟩
  · exact (isTickCount_pointer_congr (π := fun x : HexaSigma m => x.1.1.1.1.1.2)
      (π' := fun x : HexaSigma m => x.1.1.1.1.1.2) (γ := placedClocksRun hk hQ hL e)
      (fun s _ _ => (hp s).1.symm) NAp).1 hNAp
  · exact (isTickCount_pointer_congr (π := fun x : HexaSigma m => x.1.1.1.1.2)
      (π' := fun x : HexaSigma m => x.1.1.1.1.2) (γ := placedClocksRun hk hQ hL e)
      (fun s _ _ => (hp s).2.1.symm) NCp).1 hNCp
  · exact (isTickCount_pointer_congr (π := fun x : HexaSigma m => x.1.1.1.2)
      (π' := fun x : HexaSigma m => x.1.1.1.2) (γ := placedClocksRun hk hQ hL e)
      (fun s _ _ => (hp s).2.2.1.symm) NAq).1 hNAq
  · exact (isTickCount_pointer_congr (π := fun x : HexaSigma m => x.1.1.2)
      (π' := fun x : HexaSigma m => x.1.1.2) (γ := placedClocksRun hk hQ hL e)
      (fun s _ _ => (hp s).2.2.2.1.symm) NBq).1 hNBq
  · exact (isTickCount_pointer_congr (π := fun x : HexaSigma m => x.1.2)
      (π' := fun x : HexaSigma m => x.1.2) (γ := placedClocksRun hk hQ hL e)
      (fun s _ _ => (hp s).2.2.2.2.1.symm) NBs).1 hNBs
  · exact (isTickCount_pointer_congr (π := fun x : HexaSigma m => x.2)
      (π' := fun x : HexaSigma m => x.2) (γ := placedClocksRun hk hQ hL e)
      (fun s _ _ => (hp s).2.2.2.2.2.symm) NCs).1 hNCs

end Clocks

end CSD.RecordLayer
