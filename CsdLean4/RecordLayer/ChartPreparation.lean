/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ChartBoxGeometry

/-!
# A torus preparation placed in a chart of the disclinated lattice

**Category:** 7-SigmaLayer (the record layer). BACKLOG #448 (SP1, tasks 4 and 5), #447. No
new assumption.

A preparation of the family's carrier on the torus, cut to the image of a chart's box and
placed on the disclinated lattice through the chart (the spinor turned on the chart's second
quadrant). A detector on the torus's sites `near`, all of which are images of box sites, is
the same detector of the box, placed on the disclinated lattice. What the torus's run gives
for the detector's expectation, the run on the disclinated lattice gives within the cut's
loss and the transfer's error.

* `boxJT`, `boxJC` — the box's two embeddings; `boxJT_isometry`, `boxJC_isometry`,
  `boxJT_mul_conjTranspose`;
* `boxDet`, `boxDet_eq_cutP`, `coneDet` — the detector of the box and of the disclinated
  lattice; `coneDet_isHermitian`, `coneDet_mul_self`;
* `boxPrep`, `conePrep`, `boxPrep_ne_zero` — the preparation cut to the box, and placed;
* `transferErr` — the error `8 (‖H_cone‖ + ‖H_torus‖) e^{−(ρ − 1 − r_X) + 2|J| sinh(1) t} t`;
* ★★★ `cone_obs_of_torus_obs` — **if the torus's preparation loses at most `δ` of its norm
  to the cut, then at the time `t`: an expectation of the torus's detector at most `a²`
  gives an expectation of the disclinated lattice's detector at most
  `((a + δ)/(1 − δ))² + transferErr t`; and an expectation of its complement at most `a²`
  gives at least `1 − ((a + δ)/(1 − δ))² − transferErr t`.**

## Exact scope

* **One carrier.** A resting clock has no place of its own on the lattice, so a clock's
  gate reduces to this; a moving clock is a second carrier and is not covered.
* **The detector's sites must be images of box sites**, within `r_X` of the box's centre in
  the chart's coordinates; the box as in UD-519.
* The error is UD-519's with `λ = 1`.

References: `specs/BACKLOG.md` #448, #447; `specs/operational-spacetime-architecture.md`
(§8.11); `specs/unified-record-spacetime-plan.md` (UD-519, UD-523, UD-525, UD-526);
`RecordLayer/ChartBoxTransfer.lean` (`chart_box_transfer`);
`RecordLayer/ConeStateTransfer.lean` (`abs_arenaObs_two_systems_sub_le`,
`arenaObs_proj_kick_le_of_near`); `RecordLayer/ChartBoxGeometry.lean`; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup NormedSpace
open scoped Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization

namespace CSD.RecordLayer

section Cut

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] in
theorem cutP_isHermitian (c : ν → Prop) : (cutP c).IsHermitian := by
  classical
  unfold cutP
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ (by
    ext p
    simp only [Pi.star_apply]
    split_ifs <;> simp)

theorem cutP_mul_self (c : ν → Prop) : cutP c * cutP c = cutP c := by
  rw [cutP_mul_cutP]
  exact cutP_congr fun p => and_self_iff

/-- A projector carried by an isometry is a projector. -/
theorem isometry_conj_mul_self {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    {Jm : Matrix A B ℂ} {P : Matrix B B ℂ} (hJ : Jmᴴ * Jm = 1) (hP : P * P = P) :
    Jm * P * Jmᴴ * (Jm * P * Jmᴴ) = Jm * P * Jmᴴ := by
  calc Jm * P * Jmᴴ * (Jm * P * Jmᴴ) = Jm * (P * (Jmᴴ * Jm) * P) * Jmᴴ := by
        simp only [Matrix.mul_assoc]
    _ = Jm * P * Jmᴴ := by rw [hJ, Matrix.mul_one, hP]

end Cut

section Defs

variable {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- The box's embedding in the torus. -/
abbrev boxJT (R L : ℕ) (ρ c : ℤ) (S : Type*) [DecidableEq S] :
    Matrix ((Fin 3 → ZMod L) × S) (BoxSite R L ρ c × S) ℂ :=
  twEmbed (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)) (fun _ => (1 : Matrix S S ℂ))

/-- The box's embedding in the disclinated lattice, through the chart `i`, the spinor turned
on the chart's second quadrant. -/
abbrev boxJC (α : Fin 3 → Matrix S S ℂ) (i : ZMod n) (R L : ℕ) (ρ c : ℤ) :
    Matrix ((ConeSite n R × ZMod L) × S) (BoxSite R L ρ c × S) ℂ :=
  twEmbed (boxConeSite (n := n) (R := R) (L := L) (ρ := ρ) (c := c) i) (boxTwist α)

/-- **The detector of the box**: the torus's sites `near`, seen from the box. -/
def boxDet (R L : ℕ) [NeZero L] (ρ c : ℤ) (S : Type*) [Fintype S] [DecidableEq S]
    (near : (Fin 3 → ZMod L) → Prop) : Matrix (BoxSite R L ρ c × S) (BoxSite R L ρ c × S) ℂ :=
  (boxJT R L ρ c S)ᴴ * cutP (fun p : (Fin 3 → ZMod L) × S => near p.1) * boxJT R L ρ c S

/-- **The detector on the disclinated lattice**: the box's detector placed through the
chart. -/
def coneDet (α : Fin 3 → Matrix S S ℂ) (i : ZMod n) (R L : ℕ) [NeZero L] (ρ c : ℤ)
    (near : (Fin 3 → ZMod L) → Prop) :
    Matrix ((ConeSite n R × ZMod L) × S) ((ConeSite n R × ZMod L) × S) ℂ :=
  boxJC α i R L ρ c * boxDet R L ρ c S near * (boxJC α i R L ρ c)ᴴ

/-- **The torus's preparation cut to the box.** -/
def boxPrep (R L : ℕ) [NeZero L] (ρ c : ℤ) (v : EuclideanSpace ℂ ((Fin 3 → ZMod L) × S)) :
    EuclideanSpace ℂ (BoxSite R L ρ c × S) :=
  Matrix.toEuclideanLin (boxJT R L ρ c S)ᴴ v

/-- **The preparation placed on the disclinated lattice** through the chart `i`. -/
def conePrep (α : Fin 3 → Matrix S S ℂ) (i : ZMod n) (R L : ℕ) [NeZero L]
    (ρ c : ℤ) (v : EuclideanSpace ℂ ((Fin 3 → ZMod L) × S)) :
    EuclideanSpace ℂ ((ConeSite n R × ZMod L) × S) :=
  Matrix.toEuclideanLin (boxJC α i R L ρ c) (boxPrep R L ρ c v)

/-- **The transfer's error** at the flow time `t`, for a detector within `r_X` of the box's
centre. -/
def transferErr (n R L : ℕ) [NeZero n] [NeZero L] (α : Fin 3 → Matrix S S ℂ)
    (β : Matrix S S ℂ) (J μ : ℝ) (ρ rX : ℤ) (t : ℝ) : ℝ :=
  8 * (‖coneDiracMat n R α β J μ L‖ + ‖latticeDiracHam (L := L) α β J μ‖)
    * Real.exp (-((ρ : ℝ) - 1 - rX) + 2 * |J| * Real.sinh 1 * t) * t

end Defs

section Facts

variable {n R L : ℕ} [NeZero n] [Fact (2 < n)] [NeZero L] {S : Type*} [Fintype S]
  [DecidableEq S] {ρ c : ℤ}
  {α : Fin 3 → Matrix S S ℂ} {β : Matrix S S ℂ}

theorem boxJT_isometry (hL : 2 * ρ + 1 < L) :
    (boxJT R L ρ c S)ᴴ * boxJT R L ρ c S = 1 :=
  twEmbed_isometry (T := fun _ => (1 : Matrix S S ℂ)) (boxTorusSite_injective hL)
    (fun _ => by simp)

theorem boxJT_mul_conjTranspose (hL : 2 * ρ + 1 < L) :
    boxJT R L ρ c S * (boxJT R L ρ c S)ᴴ
      = cutP (fun p : (Fin 3 → ZMod L) × S =>
        p.1 ∈ Set.range (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c))) :=
  twEmbed_mul_conjTranspose (T := fun _ => (1 : Matrix S S ℂ)) (boxTorusSite_injective hL)
    (fun _ => by simp)

theorem boxJC_isometry (h : IsCliffordFamily α β) (i : ZMod n) :
    (boxJC α i R L ρ c)ᴴ * boxJC α i R L ρ c = 1 :=
  twEmbed_isometry (T := boxTwist α) (boxConeSite_injective i ρ c)
    (fun b => (chartTwist_unitary h b.1.1).1)

/-- The box's detector is the diagonal cut on the box sites whose images are `near`. -/
theorem boxDet_eq_cutP (hL : 2 * ρ + 1 < L) (near : (Fin 3 → ZMod L) → Prop) :
    boxDet R L ρ c S near
      = cutP fun x : BoxSite R L ρ c × S => near (boxTorusSite x.1) := by
  classical
  ext x y
  unfold boxDet boxJT
  rw [twEmbed_conj_apply]
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.of_apply, cutP,
    Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hne : ¬ ((boxTorusSite x.1, x.2) : (Fin 3 → ZMod L) × S) = (boxTorusSite y.1, y.2) :=
      fun he => hxy (Prod.ext (boxTorusSite_injective hL
        (Prod.mk.inj he).1) (Prod.mk.inj he).2)
    simp [hxy, hne]

omit [NeZero n] [Fact (2 < n)] in
theorem coneDet_isHermitian (hL : 2 * ρ + 1 < L) (i : ZMod n)
    (near : (Fin 3 → ZMod L) → Prop) : (coneDet α i R L ρ c near).IsHermitian := by
  unfold coneDet
  rw [boxDet_eq_cutP hL]
  exact Matrix.isHermitian_mul_mul_conjTranspose _ (cutP_isHermitian _)

theorem coneDet_mul_self (h : IsCliffordFamily α β) (hL : 2 * ρ + 1 < L) (i : ZMod n)
    (near : (Fin 3 → ZMod L) → Prop) :
    coneDet α i R L ρ c near * coneDet α i R L ρ c near = coneDet α i R L ρ c near := by
  unfold coneDet
  rw [boxDet_eq_cutP hL]
  exact isometry_conj_mul_self (boxJC_isometry h i) (cutP_mul_self _)

/-- The cut preparation is not zero when the cut loses less than all of it. -/
theorem boxPrep_ne_zero (hL : 2 * ρ + 1 < L) {v : EuclideanSpace ℂ ((Fin 3 → ZMod L) × S)}
    (hv : v ≠ 0) {δ : ℝ} (hδ1 : δ < 1)
    (hcut : ‖v - Matrix.toEuclideanLin (cutP (fun p : (Fin 3 → ZMod L) × S =>
        p.1 ∈ Set.range (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)))) v‖ ≤ δ * ‖v‖) :
    boxPrep R L ρ c v ≠ 0 := by
  intro h0
  have e : Matrix.toEuclideanLin (cutP (fun p : (Fin 3 → ZMod L) × S =>
        p.1 ∈ Set.range (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)))) v
      = Matrix.toEuclideanLin (boxJT R L ρ c S) (boxPrep R L ρ c v) := by
    rw [← boxJT_mul_conjTranspose hL, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rfl
  rw [e, h0, map_zero, sub_zero] at hcut
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  nlinarith

end Facts

section Main

variable {n R L : ℕ} [NeZero n] [Fact (2 < n)] [NeZero L] {S : Type*} [Fintype S]
  [DecidableEq S] [Nonempty S] {ρ c rX : ℤ} {α : Fin 3 → Matrix S S ℂ} {β : Matrix S S ℂ}

set_option maxHeartbeats 6400000 in
/-- ★★★ **A torus preparation placed in a chart.** The box as in `chart_box_transfer`; a set
`near` of torus sites, all images of box sites that lie within `r_X` of the box's centre; a
preparation `v` of the torus that loses at most `δ ‖v‖` to the cut on the box's image. At the
flow time `t`: if the torus's detector reads at most `a²` from `v`, the disclinated lattice's
detector reads at most `((a + δ)/(1 − δ))² + transferErr t` from the placed preparation; if
the complement of the torus's detector reads at most `a²`, the disclinated lattice's detector
reads at least `1 − ((a + δ)/(1 − δ))² − transferErr t`. -/
theorem cone_obs_of_torus_obs (h : IsCliffordFamily α β) (J μ : ℝ) (i : ZMod n) (hρ : 0 ≤ ρ)
    (hL : 2 * ρ + 1 < L) (h1 : 1 ≤ c - ρ) (h2 : c + ρ ≤ (R : ℤ) - 1) (h3 : ρ ≤ (R : ℤ) - 1)
    (near : (Fin 3 → ZMod L) → Prop)
    (hrange : ∀ s, near s → s ∈ Set.range (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)))
    (hXr : ∀ u : BoxSite R L ρ c, near (boxTorusSite u) →
      |(flatCoord u.1.1).1| ≤ rX ∧ |(flatCoord u.1.1).2 - c| ≤ rX)
    {v : EuclideanSpace ℂ ((Fin 3 → ZMod L) × S)} (hv : v ≠ 0) {a δ : ℝ} (ha : 0 ≤ a)
    (hδ1 : δ < 1)
    (hcut : ‖v - Matrix.toEuclideanLin (cutP (fun p : (Fin 3 → ZMod L) × S =>
        p.1 ∈ Set.range (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)))) v‖ ≤ δ * ‖v‖)
    {t : ℝ} (ht : 0 ≤ t) :
    (arenaObs (cutP (fun p : (Fin 3 → ZMod L) × S => near p.1))
          (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t)
            (Projectivization.mk ℂ v hv)) ≤ a ^ 2 →
        arenaObs (coneDet α i R L ρ c near)
          (arenaKick (idxFreeU (coneDiracMat_isHermitian (n := n) (R := R) h J μ L) t)
            (Projectivization.mk ℂ (conePrep α i R L ρ c v)
              (toEuclideanLin_isometry_ne_zero (boxJC_isometry h i)
                (boxPrep_ne_zero hL hv hδ1 hcut))))
          ≤ ((a + δ) / (1 - δ)) ^ 2 + transferErr n R L α β J μ ρ rX t)
      ∧ (arenaObs (cutP (fun p : (Fin 3 → ZMod L) × S => ¬ near p.1))
          (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t)
            (Projectivization.mk ℂ v hv)) ≤ a ^ 2 →
        1 - ((a + δ) / (1 - δ)) ^ 2 - transferErr n R L α β J μ ρ rX t
          ≤ arenaObs (coneDet α i R L ρ c near)
            (arenaKick (idxFreeU (coneDiracMat_isHermitian (n := n) (R := R) h J μ L) t)
              (Projectivization.mk ℂ (conePrep α i R L ρ c v)
                (toEuclideanLin_isometry_ne_zero (boxJC_isometry h i)
                  (boxPrep_ne_zero hL hv hδ1 hcut))))) := by
  classical
  have hne := boxSite_nonempty (R := R) (L := L) hρ h1 h2 h3
  have hχ := boxPrep_ne_zero (R := R) (c := c) hL hv hδ1 hcut
  have hJT := boxJT_isometry (R := R) (c := c) (S := S) hL
  have hJC := boxJC_isometry (R := R) (L := L) (ρ := ρ) (c := c) h i
  -- the cut preparation, in the torus
  have hw : Matrix.toEuclideanLin (boxJT R L ρ c S) (boxPrep R L ρ c v)
      = Matrix.toEuclideanLin (cutP (fun p : (Fin 3 → ZMod L) × S =>
        p.1 ∈ Set.range (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)))) v := by
    rw [← boxJT_mul_conjTranspose hL, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rfl
  have hvw : ‖v - Matrix.toEuclideanLin (boxJT R L ρ c S) (boxPrep R L ρ c v)‖ ≤ δ * ‖v‖ := by
    rw [hw]
    exact hcut
  -- the box's detector, in the torus, is the torus's detector
  have hDT : boxJT R L ρ c S * boxDet R L ρ c S near * (boxJT R L ρ c S)ᴴ
      = cutP (fun p : (Fin 3 → ZMod L) × S => near p.1) := by
    unfold boxDet
    rw [show boxJT R L ρ c S * ((boxJT R L ρ c S)ᴴ
          * cutP (fun p : (Fin 3 → ZMod L) × S => near p.1) * boxJT R L ρ c S)
          * (boxJT R L ρ c S)ᴴ
        = (boxJT R L ρ c S * (boxJT R L ρ c S)ᴴ)
          * cutP (fun p : (Fin 3 → ZMod L) × S => near p.1)
          * (boxJT R L ρ c S * (boxJT R L ρ c S)ᴴ) by simp only [Matrix.mul_assoc],
      boxJT_mul_conjTranspose hL, cutP_mul_cutP, cutP_mul_cutP]
    exact cutP_congr fun p => ⟨fun hp => hp.1.2, fun hp => ⟨⟨hrange _ hp, hp⟩,
      hrange _ hp⟩⟩
  -- the transfer
  have hsupp : SiteSuppG (Prod.fst : BoxSite R L ρ c × S → BoxSite R L ρ c)
      {u | near (boxTorusSite u)} (boxDet R L ρ c S near) := by
    rw [boxDet_eq_cutP hL]
    intro p q hpq
    simp only [cutP, Matrix.diagonal_apply] at hpq
    by_cases e : p = q
    · subst e
      by_cases hn : near (boxTorusSite p.1)
      · exact ⟨hn, hn⟩
      · simp [hn] at hpq
    · simp [e] at hpq
  have hDn : ‖boxDet R L ρ c S near‖ ≤ 1 := by
    rw [boxDet_eq_cutP hL]
    exact norm_cutP_le_one _
  have htr := chart_box_transfer (n := n) h J μ i hρ hL h1 h2 h3 hsupp
    (fun u hu => hXr u hu) (lam := 1) zero_le_one ht
  have hobs := abs_arenaObs_two_systems_sub_le
    (coneDiracMat_isHermitian (n := n) (R := R) h J μ L)
    (latticeDiracHam_isHermitian (L := L) h J μ) hJC hJT (boxDet R L ρ c S near) t hχ
  have hE : |arenaObs (coneDet α i R L ρ c near)
          (arenaKick (idxFreeU (coneDiracMat_isHermitian (n := n) (R := R) h J μ L) t)
            (Projectivization.mk ℂ (conePrep α i R L ρ c v)
              (toEuclideanLin_isometry_ne_zero hJC hχ)))
        - arenaObs (cutP (fun p : (Fin 3 → ZMod L) × S => near p.1))
          (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t)
            (Projectivization.mk ℂ (Matrix.toEuclideanLin (boxJT R L ρ c S) (boxPrep R L ρ c v))
              (toEuclideanLin_isometry_ne_zero hJT hχ)))|
      ≤ transferErr n R L α β J μ ρ rX t := by
    unfold coneDet conePrep
    have hb := hobs.trans htr
    rw [hDT] at hb
    refine hb.trans ?_
    unfold transferErr
    have hH0 : 0 ≤ ‖coneDiracMat n R α β J μ L‖ + ‖latticeDiracHam (L := L) α β J μ‖ := by
      positivity
    have e1 : 8 * ‖boxDet R L ρ c S near‖
          * (‖coneDiracMat n R α β J μ L‖ + ‖latticeDiracHam (L := L) α β J μ‖)
        ≤ 8 * (‖coneDiracMat n R α β J μ L‖ + ‖latticeDiracHam (L := L) α β J μ‖) := by
      nlinarith [norm_nonneg (boxDet R L ρ c S near)]
    have e2 : -(1 : ℝ) * ((ρ : ℝ) - 1 - rX) + 2 * |J| * Real.sinh 1 * t
        = -((ρ : ℝ) - 1 - rX) + 2 * |J| * Real.sinh 1 * t := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le) ht
  have hE' := abs_le.1 hE
  have hPh := cutP_isHermitian (fun p : (Fin 3 → ZMod L) × S => near p.1)
  have hPP := cutP_mul_self (fun p : (Fin 3 → ZMod L) × S => near p.1)
  have hQh := cutP_isHermitian (fun p : (Fin 3 → ZMod L) × S => ¬ near p.1)
  have hQQ := cutP_mul_self (fun p : (Fin 3 → ZMod L) × S => ¬ near p.1)
  refine ⟨fun hlo => ?_, fun hhi => ?_⟩
  · have hn := arenaObs_proj_kick_le_of_near hPh hPP
      (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t) hv
      (toEuclideanLin_isometry_ne_zero hJT hχ) ha hδ1 hvw hlo
    linarith [hE'.2]
  · have hn := arenaObs_proj_kick_le_of_near hQh hQQ
      (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t) hv
      (toEuclideanLin_isometry_ne_zero hJT hχ) ha hδ1 hvw hhi
    rw [← one_sub_cutP, arenaObs_one_sub] at hn
    linarith [hE'.1]

end Main

end CSD.RecordLayer

end
