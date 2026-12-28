/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.WeightedTransfer

/-!
# The torus against a box cut out of it, at the records' own speed

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP1, task 4; BACKLOG #448 block (4),
item (i); `specs/operational-spacetime-architecture.md` §8.11. No new assumption.

`RecordLayer/WeightedTransfer.lean` (UD-503) gives the estimate. Here it is used once: the
carrier on the three-dimensional torus is compared with the carrier cut down to a box
`{x : dist(x_k) ≤ ρ for k = 0, 1, 2}`. The cut is made one axis at a time, so that each
piece of the difference lies beyond one face and is met with the weight along that face's
axis.

* `cutP`, `cutP_mul_apply`, `mul_cutP_apply`, `norm_diagonal_ite_le_one`,
  `siteSuppG_sub_cut`, `siteSuppG_diagonal_conj`, `norm_diagonal_conj_le` — cutting a
  matrix down by a diagonal projection;
* `latticeDiracHam_step` — the carrier's energy joins sites whose distance from `0` along
  any axis differs by at most `1`;
* `boxP`, `boxHam`, `telescope_three`, `norm_weighted_torus_axis_le`, ★★ `box_pieces`;
* ★★★ `torus_box_transfer` — **the torus against the box**: for an observable `D` on sites
  within `r_X` of `0` along every axis,
  `‖τ_t^{box}(D) − τ_t^{torus}(D)‖ ≤ 12 ‖D‖ ‖H‖ e^{−λ (ρ − 1 − r_X) + 2|J| sinh(λ) t} t`.

## What it gives

With `λ` small the exponent is `−λ ((ρ − 1 − r_X) − 2|J| (sinh λ / λ) t)`. For the family
(`J = 2`, `t ≤ 6144 Q k`, `ρ` up to `32768 Q k`) a box of half-side `ρ` holds the run with a
margin of `ρ − 24576 Q k − r_X` sites, and the carrier in the box evolves every observable
of the apparatus as the carrier on the torus does, up to `e^{−λ · margin}`.

## Exact scope

* **One carrier's operators**, not the family's composite energy with devices and pointers.
* The box is a box around the site `0`; a box elsewhere is this one moved by the torus's
  translations (UD-487), not written out.
* The box cut out of the torus is not yet identified with a piece of a chart of the
  disclinated lattice (item (ii) of block (4)).
* `‖H‖` is left as it is.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§8.11);
`specs/unified-record-spacetime-plan.md` (UD-408, UD-503, UD-504);
`RecordLayer/WeightedTransfer.lean` (`norm_heisenbergFlow_sub_weighted_le`);
`RecordLayer/UniversalRecordSpeed.lean` (`norm_weighted_torus_propagator_le`,
`axisLip_axis`); `CV/DiracLatticeD.lean` (`latticeDiracHam`,
`latticeDiracHam_apply_eq_zero`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

section General

variable {n V : Type*} [Fintype n] [DecidableEq n]

open scoped Classical in
/-- **The diagonal projection on the indices where `c` holds.** -/
def cutP (c : n → Prop) : Matrix n n ℂ := Matrix.diagonal fun p => if c p then 1 else 0

theorem cutP_mul_apply (c : n → Prop) (A : Matrix n n ℂ) (p q : n) :
    (cutP c * A) p q = (open scoped Classical in if c p then A p q else 0) := by
  classical
  rw [cutP, Matrix.diagonal_mul]
  split_ifs <;> simp

theorem mul_cutP_apply (c : n → Prop) (A : Matrix n n ℂ) (p q : n) :
    (A * cutP c) p q = (open scoped Classical in if c q then A p q else 0) := by
  classical
  rw [cutP, Matrix.mul_diagonal]
  split_ifs <;> simp

/-- A diagonal matrix with entries of modulus at most `1` has norm at most `1`. -/
theorem norm_diagonal_le_one {d : n → ℂ} (hd : ∀ p, ‖d p‖ ≤ 1) :
    ‖(Matrix.diagonal d : Matrix n n ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 hd

theorem norm_cutP_le_one (c : n → Prop) : ‖cutP c‖ ≤ 1 := by
  classical
  refine norm_diagonal_le_one fun p => ?_
  split_ifs <;> simp

/-- What is cut away lies where the cut passes. -/
theorem siteSuppG_sub_cut {σ : n → V} {Y : Set V} {H : Matrix n n ℂ} {c : n → Prop}
    (hstep : ∀ p q, H p q ≠ 0 → (¬ c p ∨ ¬ c q) → σ p ∈ Y ∧ σ q ∈ Y) :
    SiteSuppG σ Y (H - cutP c * H * cutP c) := by
  classical
  intro p q hne
  rw [Matrix.sub_apply, mul_cutP_apply, cutP_mul_apply] at hne
  by_cases hp : c p
  · by_cases hq : c q
    · simp [hp, hq] at hne
    · simp only [hq, ↓reduceIte, sub_zero] at hne
      exact hstep p q hne (Or.inr hq)
  · by_cases hq : c q
    · simp only [hq, hp, ↓reduceIte, sub_zero] at hne
      exact hstep p q hne (Or.inl hp)
    · simp only [hq, ↓reduceIte, sub_zero] at hne
      exact hstep p q hne (Or.inl hp)

/-- Diagonal factors do not enlarge the support. -/
theorem siteSuppG_diagonal_conj {σ : n → V} {Y : Set V} {A : Matrix n n ℂ}
    (hA : SiteSuppG σ Y A) (d d' : n → ℂ) :
    SiteSuppG σ Y (Matrix.diagonal d * A * Matrix.diagonal d') := by
  intro p q hne
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hne
  exact hA p q fun h0 => hne (by rw [h0, mul_zero, zero_mul])

theorem norm_diagonal_conj_le {d d' : n → ℂ} (hd : ∀ p, ‖d p‖ ≤ 1) (hd' : ∀ p, ‖d' p‖ ≤ 1)
    (A : Matrix n n ℂ) : ‖Matrix.diagonal d * A * Matrix.diagonal d'‖ ≤ ‖A‖ := by
  calc ‖Matrix.diagonal d * A * Matrix.diagonal d'‖
      ≤ ‖(Matrix.diagonal d : Matrix n n ℂ)‖ * ‖A‖ * ‖(Matrix.diagonal d' : Matrix n n ℂ)‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
          (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 := by
        gcongr
        · exact norm_diagonal_le_one hd
        · exact norm_diagonal_le_one hd'
    _ = ‖A‖ := by ring

/-- Cutting three times, one projection after another. -/
theorem telescope_three {R : Type*} [Ring R] {P0 P1 P2 : R} (H : R) (c10 : P1 * P0 = P0 * P1)
    (c2 : P2 * (P0 * P1) = P0 * P1 * P2) :
    H - P0 * P1 * P2 * H * (P0 * P1 * P2)
      = (H - P0 * H * P0) + P0 * (H - P1 * H * P1) * P0
        + (P0 * P1) * (H - P2 * H * P2) * (P0 * P1) := by
  have e1 : P0 * (P1 * H * P1) * P0 = P0 * P1 * H * (P0 * P1) := by
    simp only [mul_assoc]
    rw [c10]
  have e2 : (P0 * P1) * (P2 * H * P2) * (P0 * P1) = P0 * P1 * P2 * H * (P0 * P1 * P2) := by
    calc (P0 * P1) * (P2 * H * P2) * (P0 * P1)
        = (P0 * P1 * P2) * H * (P2 * (P0 * P1)) := by simp only [mul_assoc]
      _ = P0 * P1 * P2 * H * (P0 * P1 * P2) := by rw [c2]
  rw [mul_sub, sub_mul, mul_sub, sub_mul, e1, e2]
  abel

end General

section Torus

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {L : ℕ} [NeZero L]
  {α : Fin 3 → Matrix S S ℂ} {β : Matrix S S ℂ}

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- The carrier's energy joins sites whose distance from `0` along an axis differs by at
most `1`. -/
theorem latticeDiracHam_step (J μ : ℝ) (i : Fin 3) {p q : (Fin 3 → ZMod L) × S}
    (h : latticeDiracHam (L := L) α β J μ p q ≠ 0) :
    |ringDist0 L (q.1 i) - ringDist0 L (p.1 i)| ≤ 1 := by
  by_cases h0 : q.1 = p.1
  · rw [h0, sub_self, abs_zero]
    exact zero_le_one
  · by_contra hgt
    refine h (latticeDiracHam_apply_eq_zero α β J μ
      (fun j => ⟨fun e => hgt ?_, fun e => hgt ?_⟩) h0)
    · have := axisLip_axis (L := L) i j p.1
      rw [e]
      refine this.trans ?_
      show (if j = i then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num
    · have := axisLip_axis (L := L) i j q.1
      have e' : p.1 = q.1 + Pi.single j 1 := by rw [e, sub_add_cancel]
      rw [abs_sub_comm, e']
      refine this.trans ?_
      show (if j = i then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num

/-- The indices within `ρ` of `0` along the axis `k`. -/
def slabC (L : ℕ) (S : Type*) (ρ : ℝ) (k : Fin 3) (p : (Fin 3 → ZMod L) × S) : Prop :=
  ringDist0 L (p.1 k) ≤ ρ

/-- **The projection on the box** of half-side `ρ` around `0`. -/
def boxP (L : ℕ) [NeZero L] (S : Type*) [Fintype S] [DecidableEq S] (ρ : ℝ) :
    Matrix ((Fin 3 → ZMod L) × S) ((Fin 3 → ZMod L) × S) ℂ :=
  cutP (slabC L S ρ 0) * cutP (slabC L S ρ 1) * cutP (slabC L S ρ 2)

/-- **The carrier cut down to the box.** -/
def boxHam (α : Fin 3 → Matrix S S ℂ) (β : Matrix S S ℂ) (J μ ρ : ℝ) :
    Matrix ((Fin 3 → ZMod L) × S) ((Fin 3 → ZMod L) × S) ℂ :=
  boxP L S ρ * latticeDiracHam (L := L) α β J μ * boxP L S ρ

/-- The weighted propagator of the torus's carrier, with the distance along one axis. -/
theorem norm_weighted_torus_axis_le (h : IsCliffordFamily α β) (J μ : ℝ) (k : Fin 3)
    {lam : ℝ} (hlam : 0 ≤ lam) {u : ℝ} (hu : 0 ≤ u) :
    ‖expW Prod.fst (fun x : Fin 3 → ZMod L => -ringDist0 L (x k)) lam
        * exp (u • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
        * expW Prod.fst (fun x : Fin 3 → ZMod L => -ringDist0 L (x k)) (-lam)‖
      ≤ Real.exp (2 * |J| * Real.sinh lam * u) := by
  have hw : AxisLip (fun x : Fin 3 → ZMod L => -ringDist0 L (x k))
      (fun i => if i = k then 1 else 0) := fun i x => by
    rw [neg_sub_neg, abs_sub_comm]
    exact axisLip_axis (L := L) k i x
  have e : ∑ i : Fin 3, Real.sinh (lam * (if i = k then (1 : ℝ) else 0)) = Real.sinh lam := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hG := norm_weighted_torus_propagator_le h J μ hw hlam hu
  rwa [e] at hG

omit [Nonempty S] in
/-- ★★ **The pieces of what the box cuts away**: three, one beyond each pair of faces. -/
theorem box_pieces (h : IsCliffordFamily α β) (J μ ρ : ℝ) :
    ∃ B : Fin 3 → Matrix ((Fin 3 → ZMod L) × S) ((Fin 3 → ZMod L) × S) ℂ,
      (-Complex.I) • boxHam (L := L) α β J μ ρ
          - (-Complex.I) • latticeDiracHam (L := L) α β J μ = ∑ k, B k
        ∧ (∀ k, SiteSuppG Prod.fst {x : Fin 3 → ZMod L | ρ - 1 < ringDist0 L (x k)} (B k))
        ∧ (∀ k, ‖B k‖ ≤ 2 * ‖latticeDiracHam (L := L) α β J μ‖)
        ∧ ((-Complex.I) • boxHam (L := L) α β J μ ρ)ᴴ
          = -((-Complex.I) • boxHam (L := L) α β J μ ρ) := by
  classical
  have hHh := (latticeDiracHam_isHermitian (L := L) h J μ).eq
  have hcomm : ∀ c c' : (Fin 3 → ZMod L) × S → Prop, cutP c * cutP c' = cutP c' * cutP c :=
    fun c c' => by
      rw [cutP, cutP, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext p
      exact mul_comm _ _
  have hPh : ∀ c : (Fin 3 → ZMod L) × S → Prop, (cutP c)ᴴ = cutP c := fun c => by
    rw [cutP, Matrix.diagonal_conjTranspose]
    congr 1
    funext p
    rw [Pi.star_apply]
    split_ifs <;> simp
  have c10 := hcomm (slabC L S ρ 1) (slabC L S ρ 0)
  have c2 : cutP (slabC L S ρ 2) * (cutP (slabC L S ρ 0) * cutP (slabC L S ρ 1))
      = cutP (slabC L S ρ 0) * cutP (slabC L S ρ 1) * cutP (slabC L S ρ 2) := by
    rw [← Matrix.mul_assoc, hcomm (slabC L S ρ 2) (slabC L S ρ 0), Matrix.mul_assoc,
      hcomm (slabC L S ρ 2) (slabC L S ρ 1), ← Matrix.mul_assoc]
  have hstep : ∀ (k : Fin 3) (p q : (Fin 3 → ZMod L) × S),
      latticeDiracHam (L := L) α β J μ p q ≠ 0 →
      (¬ slabC L S ρ k p ∨ ¬ slabC L S ρ k q) →
      p.1 ∈ {x : Fin 3 → ZMod L | ρ - 1 < ringDist0 L (x k)}
        ∧ q.1 ∈ {x : Fin 3 → ZMod L | ρ - 1 < ringDist0 L (x k)} := by
    intro k p q hne hc
    have hs := abs_le.1 (latticeDiracHam_step J μ k hne)
    simp only [slabC, not_le] at hc
    change ρ - 1 < ringDist0 L (p.1 k) ∧ ρ - 1 < ringDist0 L (q.1 k)
    rcases hc with hc | hc <;> constructor <;> linarith [hs.1, hs.2]
  have nP : ∀ c : (Fin 3 → ZMod L) × S → Prop, ‖cutP c‖ ≤ 1 := norm_cutP_le_one
  have ncut : ∀ c : (Fin 3 → ZMod L) × S → Prop,
      ‖latticeDiracHam (L := L) α β J μ
        - cutP c * latticeDiracHam (L := L) α β J μ * cutP c‖
        ≤ 2 * ‖latticeDiracHam (L := L) α β J μ‖ := by
    intro c
    have : ‖cutP c * latticeDiracHam (L := L) α β J μ * cutP c‖
        ≤ 1 * ‖latticeDiracHam (L := L) α β J μ‖ * 1 :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (nP c) (norm_nonneg _)))
        (nP c) (norm_nonneg _) (by positivity))
    exact (norm_sub_le _ _).trans (by linarith)
  have nconj : ∀ (Q A : Matrix ((Fin 3 → ZMod L) × S) ((Fin 3 → ZMod L) × S) ℂ), ‖Q‖ ≤ 1 →
      ‖Q * A * Q‖ ≤ ‖A‖ := fun Q A hQ => by
    have : ‖Q * A * Q‖ ≤ 1 * ‖A‖ * 1 :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)))
        hQ (norm_nonneg _) (by positivity))
    linarith
  have nQ : ‖cutP (slabC L S ρ 0) * cutP (slabC L S ρ 1)‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul _ _).trans (by
      have := mul_le_mul (nP (slabC L S ρ 0)) (nP (slabC L S ρ 1)) (norm_nonneg _) zero_le_one
      linarith)
  have sm : ∀ {Y : Set (Fin 3 → ZMod L)}
      {A : Matrix ((Fin 3 → ZMod L) × S) ((Fin 3 → ZMod L) × S) ℂ},
      SiteSuppG Prod.fst Y A → SiteSuppG Prod.fst Y (Complex.I • A) :=
    fun hA p q hne => hA p q fun h0 => hne (by rw [Matrix.smul_apply, h0, smul_zero])
  have hnI : ∀ A : Matrix ((Fin 3 → ZMod L) × S) ((Fin 3 → ZMod L) × S) ℂ,
      ‖Complex.I • A‖ = ‖A‖ := fun A => by rw [norm_smul, Complex.norm_I, one_mul]
  refine ⟨![Complex.I • (latticeDiracHam (L := L) α β J μ
        - cutP (slabC L S ρ 0) * latticeDiracHam (L := L) α β J μ * cutP (slabC L S ρ 0)),
      Complex.I • (cutP (slabC L S ρ 0) * (latticeDiracHam (L := L) α β J μ
        - cutP (slabC L S ρ 1) * latticeDiracHam (L := L) α β J μ * cutP (slabC L S ρ 1))
        * cutP (slabC L S ρ 0)),
      Complex.I • ((cutP (slabC L S ρ 0) * cutP (slabC L S ρ 1))
        * (latticeDiracHam (L := L) α β J μ
          - cutP (slabC L S ρ 2) * latticeDiracHam (L := L) α β J μ * cutP (slabC L S ρ 2))
        * (cutP (slabC L S ρ 0) * cutP (slabC L S ρ 1)))], ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [← smul_add, ← smul_add, ← telescope_three _ c10 c2, ← smul_sub, neg_smul, ← smul_neg,
      neg_sub]
    rfl
  · intro k
    fin_cases k
    · exact sm (siteSuppG_sub_cut (hstep 0))
    · exact sm (siteSuppG_diagonal_conj (siteSuppG_sub_cut (hstep 1)) _ _)
    · refine sm ?_
      show SiteSuppG Prod.fst _ ((cutP (slabC L S ρ 0) * cutP (slabC L S ρ 1)) * _
        * (cutP (slabC L S ρ 0) * cutP (slabC L S ρ 1)))
      rw [cutP, cutP, Matrix.diagonal_mul_diagonal]
      exact siteSuppG_diagonal_conj (siteSuppG_sub_cut (hstep 2)) _ _
  · intro k
    fin_cases k
    · exact (hnI _).le.trans (ncut _)
    · exact (hnI _).le.trans ((nconj _ _ (nP _)).trans (ncut _))
    · exact (hnI _).le.trans ((nconj _ _ nQ).trans (ncut _))
  · have hboxh : (boxHam (L := L) α β J μ ρ)ᴴ = boxHam (L := L) α β J μ ρ := by
      unfold boxHam boxP
      simp only [Matrix.conjTranspose_mul, hPh, hHh]
      rw [show cutP (slabC L S ρ 2) * (cutP (slabC L S ρ 1) * cutP (slabC L S ρ 0))
          = cutP (slabC L S ρ 0) * cutP (slabC L S ρ 1) * cutP (slabC L S ρ 2) by
        rw [c10]
        exact c2]
      simp only [Matrix.mul_assoc]
    rw [Matrix.conjTranspose_smul, hboxh]
    simp

/-- ★★★ **The torus against the box.** -/
theorem torus_box_transfer (h : IsCliffordFamily α β) (J μ ρ : ℝ)
    {X : Set (Fin 3 → ZMod L)} {D : Matrix ((Fin 3 → ZMod L) × S) ((Fin 3 → ZMod L) × S) ℂ}
    (hD : SiteSuppG Prod.fst X D) {lam rX : ℝ} (hlam : 0 ≤ lam)
    (hX : ∀ x ∈ X, ∀ k, ringDist0 L (x k) ≤ rX) {t : ℝ} (ht : 0 ≤ t) :
    ‖heisenbergFlow ((-Complex.I) • boxHam (L := L) α β J μ ρ) t D
        - heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) t D‖
      ≤ 12 * ‖D‖ * ‖latticeDiracHam (L := L) α β J μ‖
        * Real.exp (-lam * (ρ - 1 - rX) + 2 * |J| * Real.sinh lam * t) * t := by
  obtain ⟨B, hsumB, hsupp, hnorm, hS⟩ := box_pieces (L := L) h J μ ρ
  have hS' : ((-Complex.I) • latticeDiracHam (L := L) α β J μ)ᴴ
      = -((-Complex.I) • latticeDiracHam (L := L) α β J μ) := by
    rw [Matrix.conjTranspose_smul, (latticeDiracHam_isHermitian h J μ).eq]
    simp
  have key := norm_heisenbergFlow_sub_weighted_le hS hS' hD B hsumB
    (fun k => {x : Fin 3 → ZMod L | ρ - 1 < ringDist0 L (x k)}) hsupp
    (fun k x => -ringDist0 L (x k)) (fun _ => lam) (fun _ => -rX) (fun _ => -(ρ - 1))
    (fun _ => 2 * |J| * Real.sinh lam) (fun _ => hlam)
    (fun _ => mul_nonneg (by positivity) (Real.sinh_nonneg_iff.2 hlam))
    (fun k p hp => neg_le_neg (hX _ hp k)) (fun k p hp => neg_le_neg (le_of_lt hp)) ht
    (fun k u hu _ => norm_weighted_torus_axis_le h J μ k hlam hu)
  refine key.trans (mul_le_mul_of_nonneg_right ?_ ht)
  have hexp : -lam * (-rX - -(ρ - 1)) + 2 * |J| * Real.sinh lam * t
      = -lam * (ρ - 1 - rX) + 2 * |J| * Real.sinh lam * t := by ring
  have hterm : ∀ k : Fin 3, 2 * ‖D‖ * ‖B k‖
        * Real.exp (-lam * (-rX - -(ρ - 1)) + 2 * |J| * Real.sinh lam * t)
      ≤ 4 * ‖D‖ * ‖latticeDiracHam (L := L) α β J μ‖
        * Real.exp (-lam * (ρ - 1 - rX) + 2 * |J| * Real.sinh lam * t) := fun k => by
    rw [hexp]
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hnorm k) (by positivity : (0 : ℝ) ≤ 2 * ‖D‖))
      (Real.exp_pos (-lam * (ρ - 1 - rX) + 2 * |J| * Real.sinh lam * t)).le
    linarith
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (norm_nonneg D))
    (norm_nonneg (latticeDiracHam (L := L) α β J μ)))
    (Real.exp_pos (-lam * (ρ - 1 - rX) + 2 * |J| * Real.sinh lam * t)).le]

end Torus

end CSD.RecordLayer

end
