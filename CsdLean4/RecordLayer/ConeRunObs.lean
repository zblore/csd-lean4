/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ChartPreparation
public import CsdLean4.RecordLayer.ShortAxisObs
public import CsdLean4.RecordLayer.FamilyRestStoppedReading

/-!
# The family's messenger at a clock on the disclinated lattice

**Category:** 7-SigmaLayer (the record layer). BACKLOG #448 (SP1, tasks 4 and 5), #447.
Assumptions UA-18 (c′), UA-25; no new assumption.

The family's messenger, moved on the torus so that it starts at the image of a box site, cut
to the box's image and placed on the disclinated lattice through a chart; a detector on the
sites near a clock a third of the family's distance away. `cone_obs_of_torus_obs` (UD-526)
turns the torus's estimate (UD-524) into the same estimate on the disclinated lattice, once
the sizes are checked.

* `famα`, `famβ`, `famRho`, `famRX` — the family's couplings, and its box: half-side
  `32000 Q k`, clocks within `21002 Q k` of the centre;
* ★★ `famTransferErr_le` — **the transfer's error for these boxes is at most `1/(10⁶ k)`** up
  to the flow time `2049 Q k`, on at most four quadrants of side `L`;
* `rayOf`, `rayOf_eq` — the ray of a vector;
* `famBox_conds`, `famRing_le`, `coneNear`, `movedVec`, `movedVec_ne_zero`;
* ★★ `coneNear_geometry` — the sites near a clock are images of box sites within
  `21002 Q k` of the centre;
* ★★ `torus_moved_obs` — the moved messenger at the clock, on the torus;
* ★★ `norm_movedVec_sub_cut_le` — the moved messenger loses at most `√(1/(10⁶ k))` of its
  norm to the cut;
* ★★★ `cone_run_obs` — **on the disclinated lattice, with `T = 2048 Q k`: the detector reads
  at most `6/(10⁶ k)` up to `T − T/(2900 k)` and at least `1 − 6/(10⁶ k)` on
  `[T − T/(15100 k), T + T/(15100 k)]`.**

## Exact scope

* **The sizes:** `L = 65536 Q k`, quadrants of side `L`, at most four of them; `k ≥ 2` for the
  geometry. The box's half-side is just under half the torus, the clock at most `21000 Q k`
  from the box's centre, which leaves `10998 Q k` for a run of `8192 Q k` sites.
* **The error's bound is crude**: it uses `e^{−x} ≤ 8!/x⁸` and norms bounded by the square of
  the number of indices (UD-523).
* One carrier; the preparation is supplied.

References: `specs/BACKLOG.md` #448, #447; `specs/operational-spacetime-architecture.md`
(§8.11); `specs/unified-record-spacetime-plan.md` (UA-18, UA-25, UD-519, UD-523, UD-524,
UD-525, UD-526); `RecordLayer/ChartPreparation.lean` (`cone_obs_of_torus_obs`);
`RecordLayer/ShortAxisObs.lean` (`torus_family_short_obs`);
`RecordLayer/RunTranslation.lean` (`arenaObs_run_moved`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup NormedSpace
open scoped Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization Kronecker

namespace CSD.RecordLayer

/-- The family's couplings. -/
abbrev famα : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun i => pauli 0 ⊗ₖ pauli i

/-- The family's mass matrix. -/
abbrev famβ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The half-side of the family's boxes: `32000 Q k`. -/
def famRho (Q k : ℕ) : ℤ := ((32000 * Q * k : ℕ) : ℤ)

/-- The radius, about a box's centre, within which the family's clocks stand:
`21002 Q k`. -/
def famRX (Q k : ℕ) : ℤ := ((21002 * Q * k : ℕ) : ℤ)

section Size

variable {L : ℕ} [NeZero L] {n : ℕ} [NeZero n]

set_option maxHeartbeats 1600000 in
/-- **The transfer's error for the family's boxes** is at most `1/(10⁶ k)` up to the flow time
`2049 Q k`, on a disclinated lattice of at most four quadrants of side `L`. -/
theorem famTransferErr_le (hn : n ≤ 4) {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 2049 * (Q : ℝ) * k) :
    transferErr n L L famα famβ 2 (famMu k) (famRho Q k) (famRX Q k) t
      ≤ 1 / (10 ^ 6 * (k : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ40 : (10 : ℝ) ^ 40 ≤ Q := by nlinarith
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by norm_num]
  set N : ℝ := (Q : ℝ) * k with hN
  have hN40 : (10 : ℝ) ^ 40 * k ≤ N := by
    rw [hN]
    exact mul_le_mul_of_nonneg_right hQ40 hk0.le
  have hN1 : (1 : ℝ) ≤ N := by nlinarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hLr : (L : ℝ) = 65536 * N := by rw [hL, hN]; push_cast; ring
  have hL0 : (0 : ℝ) < L := by rw [hLr]; positivity
  have hnr : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have hμ0 : 0 ≤ famMu k := (famMu_pos hk).le
  have hμ1 : famMu k ≤ 1 := by
    unfold famMu
    rw [div_le_one (by positivity)]
    nlinarith [one_le_pow₀ hk1 (n := 2)]
  -- the two norms
  have hcardC : (Fintype.card ((ConeSite n L × ZMod L) × (Fin 2 × Fin 2)) : ℝ)
      ≤ 16 * (L : ℝ) ^ 3 := by
    have e : Fintype.card ((ConeSite n L × ZMod L) × (Fin 2 × Fin 2))
        = n * (L * L) * L * (2 * 2) := by
      simp [Fintype.card_prod, ZMod.card]
    rw [e]
    push_cast
    nlinarith [pow_pos hL0 3, Nat.cast_nonneg (α := ℝ) n]
  have hcardT : (Fintype.card ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) : ℝ) = 4 * (L : ℝ) ^ 3 := by
    have e : Fintype.card ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) = L ^ 3 * (2 * 2) := by
      simp [Fintype.card_prod, ZMod.card]
    rw [e]
    push_cast
    ring
  have hHc := norm_coneDiracMat_le (n := n) (R := L) cliffordThree 2 (famMu k) L
  have hHt := norm_latticeDiracHam_le (L := L) cliffordThree 2 (famMu k)
  rw [hcardT] at hHt
  rw [abs_of_nonneg hμ0, abs_two] at hHc hHt
  have hHc' : ‖coneDiracMat n L famα famβ 2 (famMu k) L‖ ≤ 7 * (16 * (L : ℝ) ^ 3) ^ 2 := by
    refine hHc.trans ?_
    have c0 : (0 : ℝ) ≤ (Fintype.card ((ConeSite n L × ZMod L) × (Fin 2 × Fin 2)) : ℝ) :=
      Nat.cast_nonneg _
    have c2 := pow_le_pow_left₀ c0 hcardC 2
    nlinarith [sq_nonneg (16 * (L : ℝ) ^ 3)]
  have hHt' : ‖latticeDiracHam (L := L) famα famβ 2 (famMu k)‖ ≤ 13 * (4 * (L : ℝ) ^ 3) ^ 2 := by
    refine hHt.trans ?_
    nlinarith [sq_nonneg (4 * (L : ℝ) ^ 3)]
  have hsum : ‖coneDiracMat n L famα famβ 2 (famMu k) L‖
      + ‖latticeDiracHam (L := L) famα famβ 2 (famMu k)‖ ≤ 2000 * (L : ℝ) ^ 6 := by
    have : 7 * (16 * (L : ℝ) ^ 3) ^ 2 + 13 * (4 * (L : ℝ) ^ 3) ^ 2 = 2000 * (L : ℝ) ^ 6 := by ring
    linarith
  -- the exponent
  have hρ : ((famRho Q k : ℤ) : ℝ) = 32000 * N := by
    unfold famRho
    rw [hN]
    push_cast
    ring
  have hrX : ((famRX Q k : ℤ) : ℝ) = 21002 * N := by
    unfold famRX
    rw [hN]
    push_cast
    ring
  have hsinh := sinh_one_le
  have hexp : -(((famRho Q k : ℤ) : ℝ) - 1 - ((famRX Q k : ℤ) : ℝ))
      + 2 * |(2 : ℝ)| * Real.sinh 1 * t ≤ -(1000 * N) := by
    rw [hρ, hrX, abs_two]
    have h1 : 2 * 2 * Real.sinh 1 * t ≤ 2 * 2 * 1.18 * (2049 * N) := by
      have : t ≤ 2049 * N := by
        rw [hN]
        linarith [show 2049 * (Q : ℝ) * k = 2049 * ((Q : ℝ) * k) by ring]
      have hs0 : 0 ≤ Real.sinh 1 := (Real.sinh_nonneg_iff).2 zero_le_one
      nlinarith
    linarith
  have hE := (Real.exp_le_exp.2 hexp).trans
    (exp_neg_le_factorial_div (x := 1000 * N) (by positivity))
  unfold transferErr
  have hfac : 8 * (‖coneDiracMat n L famα famβ 2 (famMu k) L‖
      + ‖latticeDiracHam (L := L) famα famβ 2 (famMu k)‖) ≤ 16000 * (L : ℝ) ^ 6 := by linarith
  have h1 := mul_le_mul hfac hE (Real.exp_pos _).le (by positivity)
  have ht' : t ≤ 2049 * N := by
    rw [hN]
    linarith [show 2049 * (Q : ℝ) * k = 2049 * ((Q : ℝ) * k) by ring]
  have h2 := mul_le_mul h1 ht' ht0 (by positivity)
  refine h2.trans ?_
  rw [hLr]
  have e : 16000 * (65536 * N) ^ 6 * (40320 / (1000 * N) ^ 8) * (2049 * N)
      = 16000 * 65536 ^ 6 * 40320 * 2049 / 1000 ^ 8 / N := by
    field_simp
  rw [e, div_le_div_iff₀ hN0 (by positivity)]
  have hnum : (16000 * 65536 ^ 6 * 40320 * 2049 / 1000 ^ 8 : ℝ) ≤ 10 ^ 18 := by norm_num
  calc 16000 * 65536 ^ 6 * 40320 * 2049 / 1000 ^ 8 * (10 ^ 6 * (k : ℝ))
      ≤ 10 ^ 18 * (10 ^ 6 * (k : ℝ)) := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ ≤ 1 * N := by nlinarith

end Size

/-! ### A ray from a vector -/

section Ray

variable {ν : Type*} [Fintype ν] [DecidableEq ν] [Nonempty ν]

open Classical in
/-- The ray of a vector; of a fixed basis vector if the vector is zero. -/
def rayOf (v : EuclideanSpace ℂ ν) : GenArena ν :=
  if h : v = 0 then
    Projectivization.mk ℂ (EuclideanSpace.single (Classical.arbitrary ν) (1 : ℂ)) (by
      intro h0
      have := congrArg (fun x : EuclideanSpace ℂ ν => x (Classical.arbitrary ν)) h0
      simp at this)
  else Projectivization.mk ℂ v h

theorem rayOf_eq {v : EuclideanSpace ℂ ν} (hv : v ≠ 0) : rayOf v = Projectivization.mk ℂ v hv := by
  unfold rayOf
  split_ifs with h
  · exact absurd h hv
  · rfl

end Ray

/-! ### The family's boxes -/

/-- The family's box lies in a chart of side `L`, clear of the apex and of half the torus. -/
theorem famBox_conds {L Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) :
    0 ≤ famRho Q k ∧ 2 * famRho Q k + 1 < (L : ℤ) ∧ 1 ≤ famRho Q k + 1 - famRho Q k
      ∧ famRho Q k + 1 + famRho Q k ≤ (L : ℤ) - 1 ∧ famRho Q k ≤ (L : ℤ) - 1
      ∧ 2 * famRho Q k + ((4 * Q : ℕ) : ℤ) < (L : ℤ) := by
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Q * k := ⟨_, rfl⟩
  have hQN : Q ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_right Q (by omega)
  have e1 : 32000 * Q * k = 32000 * N := by rw [hN, Nat.mul_assoc]
  have e2 : 65536 * Q * k = 65536 * N := by rw [hN, Nat.mul_assoc]
  unfold famRho
  rw [hL, e1, e2]
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> omega

section Run

variable {L : ℕ} [NeZero L] {n : ℕ} [NeZero n] [Fact (2 < n)]

/-- **The sites near a clock**: within `π/(20000 k)` on every axis of the image of the box
site `bc`. -/
def coneNear (Q k : ℕ) (bc : BoxSite L L (famRho Q k) (famRho Q k + 1)) :
    (Fin 3 → ZMod L) → Prop :=
  fun s => torusNear L (fun _ => Real.pi / (20000 * (k : ℝ))) s (boxTorusSite bc)

/-- **The family's messenger `j` moved so that it starts at the image of the box site
`be`.** -/
abbrev movedVec (Q k : ℕ) (j : Fin 4) (be : BoxSite L L (famRho Q k) (famRho Q k + 1)) :
    EuclideanSpace ℂ (MsgIdx L) :=
  Matrix.toEuclideanLin (siteShiftOp (S := Fin 2 × Fin 2) (-(boxTorusSite be))) (famVec L Q k j)

omit [NeZero n] [Fact (2 < n)] in
theorem movedVec_ne_zero {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (be : BoxSite L L (famRho Q k) (famRho Q k + 1)) :
    movedVec Q k j be ≠ 0 :=
  Matrix.UnitaryGroup.toEuclideanLin_unitary_ne_zero
    (siteShiftUnitary (S := Fin 2 × Fin 2) (-(boxTorusSite be))) (famVec_ne_zero hk hQ hL j)

omit [NeZero L] [NeZero n] [Fact (2 < n)] in
/-- The ring distance that the family's widths allow is at most `4 Q` sites. -/
theorem famRing_le {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) :
    (L : ℝ) * (2 * (Real.pi / (20000 * (k : ℝ)))) / (2 * Real.pi) ≤ (((4 * Q : ℕ) : ℤ) : ℝ)
      ∧ (L : ℝ) * (Real.pi / (60000 * (k : ℝ))) / (2 * Real.pi) ≤ (((4 * Q : ℕ) : ℤ) : ℝ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQ0 : (0 : ℝ) < Q := one_Q_pos hk hQ
  have hπ := Real.pi_pos
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have e1 : (L : ℝ) * (2 * (Real.pi / (20000 * (k : ℝ)))) / (2 * Real.pi) = 65536 * Q / 20000 := by
    rw [hLr]
    field_simp
  have e2 : (L : ℝ) * (Real.pi / (60000 * (k : ℝ))) / (2 * Real.pi) = 65536 * Q / 120000 := by
    rw [hLr]
    field_simp
    norm_num
  rw [e1, e2]
  push_cast
  constructor <;> linarith

omit [NeZero n] [Fact (2 < n)] in
/-- **The sites near a clock are images of box sites**, and those box sites are within
`21002 Q k` of the box's centre. -/
theorem coneNear_geometry {Q k : ℕ} (hk : 2 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (bc : BoxSite L L (famRho Q k) (famRho Q k + 1))
    (hcx : |(flatCoord bc.1.1).1| ≤ ((21000 * Q * k : ℕ) : ℤ))
    (hcy : |(flatCoord bc.1.1).2 - (famRho Q k + 1)| ≤ ((21000 * Q * k : ℕ) : ℤ)) :
    (∀ s, coneNear Q k bc s → s ∈ Set.range
        (boxTorusSite (R := L) (L := L) (ρ := famRho Q k) (c := famRho Q k + 1)))
      ∧ ∀ u : BoxSite L L (famRho Q k) (famRho Q k + 1), coneNear Q k bc (boxTorusSite u) →
        |(flatCoord u.1.1).1| ≤ famRX Q k
          ∧ |(flatCoord u.1.1).2 - (famRho Q k + 1)| ≤ famRX Q k := by
  have hk1 : 1 ≤ k := by omega
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  obtain ⟨-, hc2, hc3, hc4, hc5, hc6⟩ := famBox_conds hk1 hQ hL
  obtain ⟨hr1, -⟩ := famRing_le hk1 hQ hL
  have hw0 : 0 < Real.pi / (20000 * (k : ℝ)) := by positivity
  have hw : 2 * (Real.pi / (20000 * (k : ℝ))) ≤ Real.pi := by
    have : Real.pi / (20000 * (k : ℝ)) ≤ Real.pi / 20000 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by nlinarith)
    linarith [Real.pi_pos]
  have hd : ∀ {s : Fin 3 → ZMod L}, coneNear Q k bc s → ∀ i,
      ringDist0 L (s i - boxTorusSite bc i) ≤ (((4 * Q : ℕ) : ℤ) : ℝ) := fun hs i =>
    (ringDist0_sub_le_of_ringNear hw0 hw (hs i)).trans hr1
  -- sizes as integers
  have h4 : ((4 * Q : ℕ) : ℤ) ≤ ((2 * Q * k : ℕ) : ℤ) := by
    have : 4 * Q ≤ 2 * Q * k := by nlinarith
    exact_mod_cast this
  have hρe : famRho Q k = ((32000 * Q * k : ℕ) : ℤ) := rfl
  have hXe : famRX Q k = ((21002 * Q * k : ℕ) : ℤ) := rfl
  have e21 : ((21002 * Q * k : ℕ) : ℤ) = ((21000 * Q * k : ℕ) : ℤ) + ((2 * Q * k : ℕ) : ℤ) := by
    push_cast
    ring
  have e32 : ((32000 * Q * k : ℕ) : ℤ) = ((21000 * Q * k : ℕ) : ℤ) + ((11000 * Q * k : ℕ) : ℤ) := by
    push_cast
    ring
  have h11 : ((2 * Q * k : ℕ) : ℤ) ≤ ((11000 * Q * k : ℕ) : ℤ) := by
    have : 2 * Q * k ≤ 11000 * Q * k := by nlinarith
    exact_mod_cast this
  refine ⟨fun s hs => ?_, fun u hu => ?_⟩
  · exact mem_range_boxTorusSite hc3 hc4 hc5 bc (m := ((4 * Q : ℕ) : ℤ))
      (by linarith) (by linarith) (hd hs 0) (hd hs 1)
  · obtain ⟨a1, a2⟩ := abs_flatCoord_sub_le_of_ringDist0 bc u (m := ((4 * Q : ℕ) : ℤ)) hc6
      (hd hu 0) (hd hu 1)
    constructor
    · have := abs_sub_abs_le_abs_sub (flatCoord u.1.1).1 (flatCoord bc.1.1).1
      linarith
    · have e : (flatCoord u.1.1).2 - (famRho Q k + 1)
          = ((flatCoord u.1.1).2 - (flatCoord bc.1.1).2)
            + ((flatCoord bc.1.1).2 - (famRho Q k + 1)) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (by linarith)

set_option maxHeartbeats 3200000 in
omit [NeZero n] [Fact (2 < n)] in
/-- **The moved messenger at the clock, on the torus.** The clock's site is the family's
`sv Q k` beyond the messenger's start, `3 sv = 4 · 2048 · n̂_j`; `T = 2048 Q k`. The sites near
the clock are read at most `1/(10⁶ k)` up to `T − T/(2900 k)`, and their complement at most
`1/(10⁶ k)` on `[T − T/(15100 k), T + T/(15100 k)]`. -/
theorem torus_moved_obs {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (sv : Fin 3 → ℕ)
    (hsv : ∀ l, 3 * sv l = 4 * 2048 * isoDir j l) (i₀ : Fin 3)
    (hi₀ : 6144 ≤ 2048 * isoDir j i₀) (bc be : BoxSite L L (famRho Q k) (famRho Q k + 1))
    (hsite : boxTorusSite bc = famSite L Q k sv + boxTorusSite be) :
    (∀ s, 0 ≤ s → s ≤ 2048 * (Q : ℝ) * k - 2048 * (Q : ℝ) * k / (2900 * k) →
        arenaObs (cutP (fun p : MsgIdx L => coneNear Q k bc p.1))
          (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)) s)
            (Projectivization.mk ℂ (movedVec Q k j be) (movedVec_ne_zero hk hQ hL j be)))
          ≤ 1 / (10 ^ 6 * (k : ℝ)))
      ∧ ∀ s, 2048 * (Q : ℝ) * k - 2048 * (Q : ℝ) * k / (15100 * k) ≤ s →
        s ≤ 2048 * (Q : ℝ) * k + 2048 * (Q : ℝ) * k / (15100 * k) →
        arenaObs (cutP (fun p : MsgIdx L => ¬ coneNear Q k bc p.1))
          (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)) s)
            (Projectivization.mk ℂ (movedVec Q k j be) (movedVec_ne_zero hk hQ hL j be)))
          ≤ 1 / (10 ^ 6 * (k : ℝ)) := by
  classical
  obtain ⟨hlo, hhi⟩ := torus_family_short_obs (L := L) (τ := 2048) hk hQ hL j sv hsv le_rfl i₀
    hi₀ (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
  simp only [Nat.cast_ofNat] at hlo hhi
  have hH := latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)
  -- the gate on a product ray is the cut of the messenger
  have hred : ∀ (p : GenArena (MsgIdx L)) (q : GenArena (Fin 2)),
      arenaObs (coincProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L)
          (fun _ : Fin 2 => famSite L Q k sv)
          (torusNear L (fun _ => Real.pi / (20000 * (k : ℝ))))) (prodRay p q)
        = arenaObs (cutP (fun x : MsgIdx L =>
          torusNear L (fun _ => Real.pi / (20000 * (k : ℝ))) x.1 (famSite L Q k sv))) p := by
    intro p q
    rw [arenaObs_coincProj_const_prodRay _ _ _
      (Finset.univ.filter fun s =>
        torusNear L (fun _ => Real.pi / (20000 * (k : ℝ))) s (famSite L Q k sv))
      (fun s => by simp) p q]
    congr 1
    unfold siteSetProj cutP
    congr 1
    funext x
    simp
  -- the moved run
  have hmov : ∀ (c₀ : (Fin 3 → ZMod L) → Prop) (s : ℝ),
      arenaObs (cutP (fun p : MsgIdx L => c₀ (p.1 + -(boxTorusSite be))))
          (arenaKick (idxFreeU hH s)
            (Projectivization.mk ℂ (movedVec Q k j be) (movedVec_ne_zero hk hQ hL j be)))
        = arenaObs (cutP (fun p : MsgIdx L => c₀ p.1))
          (arenaKick (idxFreeU hH s)
            (Projectivization.mk ℂ (famVec L Q k j) (famVec_ne_zero hk hQ hL j))) := by
    intro c₀ s
    have e : Projectivization.mk ℂ (movedVec Q k j be) (movedVec_ne_zero hk hQ hL j be)
        = arenaKick (siteShiftUnitary (S := Fin 2 × Fin 2) (-(boxTorusSite be)))
          (Projectivization.mk ℂ (famVec L Q k j) (famVec_ne_zero hk hQ hL j)) :=
      (arenaKick_mk (siteShiftUnitary (S := Fin 2 × Fin 2) (-(boxTorusSite be)))
        (famVec_ne_zero hk hQ hL j)).symm
    rw [e, arenaObs_run_moved hH (W := siteShiftUnitary (S := Fin 2 × Fin 2)
      (-(boxTorusSite be))) (siteShiftOp_commute 2 (famMu k) (-(boxTorusSite be)))]
    congr 1
    exact shift_conj_cutP (-(boxTorusSite be)) (fun p : MsgIdx L => c₀ p.1)
  have hnear : ∀ x : Fin 3 → ZMod L, coneNear Q k bc x
      ↔ torusNear L (fun _ => Real.pi / (20000 * (k : ℝ))) (x + -(boxTorusSite be))
        (famSite L Q k sv) := fun x => by
    unfold coneNear
    rw [hsite, ← torusNear_add_add _ (x + -(boxTorusSite be)) (famSite L Q k sv)
      (boxTorusSite be), neg_add_cancel_right]
  have hc1 : cutP (fun p : MsgIdx L => coneNear Q k bc p.1)
      = cutP (fun p : MsgIdx L => torusNear L (fun _ => Real.pi / (20000 * (k : ℝ)))
        (p.1 + -(boxTorusSite be)) (famSite L Q k sv)) := cutP_congr fun p => hnear p.1
  have hc2 : cutP (fun p : MsgIdx L => ¬ coneNear Q k bc p.1)
      = cutP (fun p : MsgIdx L => ¬ torusNear L (fun _ => Real.pi / (20000 * (k : ℝ)))
        (p.1 + -(boxTorusSite be)) (famSite L Q k sv)) :=
    cutP_congr fun p => not_congr (hnear p.1)
  refine ⟨fun s h0 h1 => ?_, fun s h0 h1 => ?_⟩
  · rw [hc1, hmov (fun x => torusNear L (fun _ => Real.pi / (20000 * (k : ℝ))) x
      (famSite L Q k sv)) s, ← hred _ (arenaKick (idxFreeU
        (tickClockH_isHermitian (50 / (Q : ℝ))) s) tickRay)]
    exact hlo s h0 h1
  · rw [hc2, hmov (fun x => ¬ torusNear L (fun _ => Real.pi / (20000 * (k : ℝ))) x
      (famSite L Q k sv)) s, ← one_sub_cutP, arenaObs_one_sub, ← hred _ (arenaKick (idxFreeU
        (tickClockH_isHermitian (50 / (Q : ℝ))) s) tickRay)]
    exact sub_le_comm.1 (hhi s h0 h1)

set_option maxHeartbeats 3200000 in
omit [NeZero n] [Fact (2 < n)] in
/-- **The moved messenger loses little to the cut on the box's image**: at most
`√(1/(10⁶ k))` of its norm, when its start is `4 Q` inside the box. -/
theorem norm_movedVec_sub_cut_le {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (be : BoxSite L L (famRho Q k) (famRho Q k + 1))
    (hex : |(flatCoord be.1.1).1| + ((4 * Q : ℕ) : ℤ) ≤ famRho Q k)
    (hey : |(flatCoord be.1.1).2 - (famRho Q k + 1)| + ((4 * Q : ℕ) : ℤ) ≤ famRho Q k) :
    ‖movedVec Q k j be - Matrix.toEuclideanLin (cutP (fun p : MsgIdx L =>
        p.1 ∈ Set.range (boxTorusSite (R := L) (L := L) (ρ := famRho Q k)
          (c := famRho Q k + 1)))) (movedVec Q k j be)‖
      ≤ Real.sqrt (1 / (10 ^ 6 * (k : ℝ))) * ‖movedVec Q k j be‖ := by
  classical
  obtain ⟨-, -, hc3, hc4, hc5, -⟩ := famBox_conds hk hQ hL
  obtain ⟨-, hr2⟩ := famRing_le hk hQ hL
  have hδ0 : (0 : ℝ) ≤ Real.pi / (60000 * (k : ℝ)) := by positivity
  have hG2 : ∀ p : MsgIdx L, (p.1 + -(boxTorusSite be)) ∈ famSourceBox L k →
      p.1 ∈ Set.range (boxTorusSite (R := L) (L := L) (ρ := famRho Q k)
        (c := famRho Q k + 1)) := by
    intro p hp
    have hp' := mem_torusArcBox.1 hp
    have hd : ∀ i, ringDist0 L (p.1 i - boxTorusSite be i) ≤ (((4 * Q : ℕ) : ℤ) : ℝ) :=
      fun i => by
        have h1 := ringDist0_le_of_mem_ringArc_zero hδ0 (hp' i)
        rw [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg] at h1
        exact h1.trans hr2
    exact mem_range_boxTorusSite hc3 hc4 hc5 be hex hey (hd 0) (hd 1)
  have h1 := norm_sub_cutP_le_of_imp
    (c₁ := fun p : MsgIdx L => (p.1 + -(boxTorusSite be)) ∈ famSourceBox L k)
    (c₂ := fun p : MsgIdx L => p.1 ∈ Set.range (boxTorusSite (R := L) (L := L)
      (ρ := famRho Q k) (c := famRho Q k + 1))) hG2 (movedVec Q k j be)
  have h2 := norm_shift_sub_cutP (-(boxTorusSite be))
    (fun p : MsgIdx L => p.1 ∈ famSourceBox L k) (famVec L Q k j)
  have hsrc : cutP (fun p : MsgIdx L => p.1 ∈ famSourceBox L k) = famSrcProj L k := by
    unfold famSrcProj siteSetProj cutP
    congr 1
    funext x
    simp
  have h3 := norm_famVec_sub_famCutVec_le hk hQ hL j
  unfold famCutVec at h3
  rw [← hsrc] at h3
  have hn : ‖movedVec Q k j be‖ = ‖famVec L Q k j‖ :=
    Projectivization.norm_toEuclideanLin_unitary
      (siteShiftUnitary (S := Fin 2 × Fin 2) (-(boxTorusSite be))) _
  rw [hn]
  exact h1.trans (h2.le.trans h3)

set_option maxHeartbeats 3200000 in
/-- ★★★ **The family's messenger at a clock, on the disclinated lattice.** A lattice of at
most four quadrants of side `L`; the chart `i`; the family's box (half-side `32000 Q k`, its
centre one site above that height). The clock at the box site `bc`, within `21000 Q k` of the
centre; the messenger `j` started at the box site `be`, `4 Q` inside the box, with the clock
the family's `sv Q k` beyond it. With `T = 2048 Q k`, from the messenger cut to the box and
placed through the chart: the detector on the clock's sites reads at most `6/(10⁶ k)` up to
`T − T/(2900 k)` and at least `1 − 6/(10⁶ k)` on `[T − T/(15100 k), T + T/(15100 k)]`. -/
theorem cone_run_obs (hn : n ≤ 4) {Q k : ℕ} (hk : 2 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (i : ZMod n) (j : Fin 4) (sv : Fin 3 → ℕ)
    (hsv : ∀ l, 3 * sv l = 4 * 2048 * isoDir j l) (i₀ : Fin 3)
    (hi₀ : 6144 ≤ 2048 * isoDir j i₀) (bc be : BoxSite L L (famRho Q k) (famRho Q k + 1))
    (hsite : boxTorusSite bc = famSite L Q k sv + boxTorusSite be)
    (hcx : |(flatCoord bc.1.1).1| ≤ ((21000 * Q * k : ℕ) : ℤ))
    (hcy : |(flatCoord bc.1.1).2 - (famRho Q k + 1)| ≤ ((21000 * Q * k : ℕ) : ℤ))
    (hex : |(flatCoord be.1.1).1| + ((4 * Q : ℕ) : ℤ) ≤ famRho Q k)
    (hey : |(flatCoord be.1.1).2 - (famRho Q k + 1)| + ((4 * Q : ℕ) : ℤ) ≤ famRho Q k) :
    (∀ s, 0 ≤ s → s ≤ 2048 * (Q : ℝ) * k - 2048 * (Q : ℝ) * k / (2900 * k) →
        arenaObs (coneDet famα i L L (famRho Q k) (famRho Q k + 1) (coneNear Q k bc))
          (arenaKick (idxFreeU (coneDiracMat_isHermitian (n := n) (R := L) cliffordThree 2
            (famMu k) L) s)
            (rayOf (conePrep famα i L L (famRho Q k) (famRho Q k + 1) (movedVec Q k j be))))
          ≤ 6 / (10 ^ 6 * (k : ℝ)))
      ∧ ∀ s, 2048 * (Q : ℝ) * k - 2048 * (Q : ℝ) * k / (15100 * k) ≤ s →
        s ≤ 2048 * (Q : ℝ) * k + 2048 * (Q : ℝ) * k / (15100 * k) →
        1 - 6 / (10 ^ 6 * (k : ℝ))
          ≤ arenaObs (coneDet famα i L L (famRho Q k) (famRho Q k + 1) (coneNear Q k bc))
            (arenaKick (idxFreeU (coneDiracMat_isHermitian (n := n) (R := L) cliffordThree 2
              (famMu k) L) s)
              (rayOf (conePrep famα i L L (famRho Q k) (famRho Q k + 1)
                (movedVec Q k j be)))) := by
  have hk1 : 1 ≤ k := by omega
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk0 : (0 : ℝ) < k := by linarith
  have hQ0 : (0 : ℝ) < Q := one_Q_pos hk1 hQ
  have hQk : (Q : ℝ) ≤ Q * k := le_mul_of_one_le_right hQ0.le hkr
  obtain ⟨hc1, hc2, hc3, hc4, hc5, -⟩ := famBox_conds hk1 hQ hL
  obtain ⟨hrange, hXr⟩ := coneNear_geometry hk hQ hL bc hcx hcy
  obtain ⟨hlo, hhi⟩ := torus_moved_obs hk1 hQ hL j sv hsv i₀ hi₀ bc be hsite
  have hcut := norm_movedVec_sub_cut_le hk1 hQ hL j be hex hey
  have hd2 : Real.sqrt (1 / (10 ^ 6 * (k : ℝ))) ^ 2 = 1 / (10 ^ 6 * (k : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hd0 : 0 ≤ Real.sqrt (1 / (10 ^ 6 * (k : ℝ))) := Real.sqrt_nonneg _
  have hX1 : 1 / (10 ^ 6 * (k : ℝ)) ≤ 1 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hd1 : Real.sqrt (1 / (10 ^ 6 * (k : ℝ))) ≤ 1 / 1000 := by
    by_contra hcon
    rw [not_le] at hcon
    have : (1 / 1000 : ℝ) ^ 2 < Real.sqrt (1 / (10 ^ 6 * (k : ℝ))) ^ 2 :=
      pow_lt_pow_left₀ hcon (by norm_num) (by norm_num)
    rw [hd2] at this
    norm_num at this hX1
    linarith
  have hfrac : ((Real.sqrt (1 / (10 ^ 6 * (k : ℝ))) + Real.sqrt (1 / (10 ^ 6 * (k : ℝ))))
      / (1 - Real.sqrt (1 / (10 ^ 6 * (k : ℝ))))) ^ 2 ≤ 5 / (10 ^ 6 * (k : ℝ)) := by
    have hpos : 0 < 1 - Real.sqrt (1 / (10 ^ 6 * (k : ℝ))) := by linarith
    rw [div_pow, div_le_iff₀ (pow_pos hpos 2)]
    have h45 : (4 : ℝ) / 5 ≤ (1 - Real.sqrt (1 / (10 ^ 6 * (k : ℝ)))) ^ 2 := by nlinarith
    have e : (Real.sqrt (1 / (10 ^ 6 * (k : ℝ))) + Real.sqrt (1 / (10 ^ 6 * (k : ℝ)))) ^ 2
        = 4 * Real.sqrt (1 / (10 ^ 6 * (k : ℝ))) ^ 2 := by ring
    rw [e, hd2]
    have h5 : (0 : ℝ) ≤ 5 / (10 ^ 6 * (k : ℝ)) := by positivity
    calc 4 * (1 / (10 ^ 6 * (k : ℝ))) = 5 / (10 ^ 6 * (k : ℝ)) * (4 / 5) := by ring
      _ ≤ 5 / (10 ^ 6 * (k : ℝ)) * (1 - Real.sqrt (1 / (10 ^ 6 * (k : ℝ)))) ^ 2 :=
          mul_le_mul_of_nonneg_left h45 h5
  have hne := movedVec_ne_zero hk1 hQ hL j be
  have hlt : Real.sqrt (1 / (10 ^ 6 * (k : ℝ))) < 1 := by linarith
  have hmain := fun (s : ℝ) (hs : 0 ≤ s) => cone_obs_of_torus_obs (n := n) (R := L) (L := L)
    (rX := famRX Q k) cliffordThree 2 (famMu k) i hc1 hc2 hc3 hc4 hc5 (coneNear Q k bc)
    hrange hXr hne hd0 hlt hcut hs
  have hray : rayOf (conePrep famα i L L (famRho Q k) (famRho Q k + 1) (movedVec Q k j be))
      = Projectivization.mk ℂ
        (conePrep famα i L L (famRho Q k) (famRho Q k + 1) (movedVec Q k j be))
        (toEuclideanLin_isometry_ne_zero (boxJC_isometry (R := L) (L := L)
          (ρ := famRho Q k) (c := famRho Q k + 1) cliffordThree i)
          (boxPrep_ne_zero hc2 hne hlt hcut)) := rayOf_eq _
  have e29 : 2048 * (Q : ℝ) * k / (2900 * k) = 2048 * Q / 2900 := by field_simp
  have e15 : 2048 * (Q : ℝ) * k / (15100 * k) = 2048 * Q / 15100 := by field_simp
  have hT : 2048 * (Q : ℝ) * k = 2048 * ((Q : ℝ) * k) := by ring
  have h49 : 2049 * (Q : ℝ) * k = 2049 * ((Q : ℝ) * k) := by ring
  refine ⟨fun s h0 h1 => ?_, fun s h0 h1 => ?_⟩
  · have h := (hmain s h0).1 (by rw [hd2]; exact hlo s h0 h1)
    have hE := famTransferErr_le (n := n) hn hk1 hQ hL h0 (by rw [e29] at h1; linarith)
    rw [hray]
    exact h.trans ((add_le_add hfrac hE).trans (le_of_eq (by ring)))
  · have hs0 : 0 ≤ s := by rw [e15] at h0; linarith
    have h := (hmain s hs0).2 (by rw [hd2]; exact hhi s h0 h1)
    have hE := famTransferErr_le (n := n) hn hk1 hQ hL hs0 (by rw [e15] at h1; linarith)
    rw [hray]
    refine le_trans ?_ h
    have h6 := add_le_add hfrac hE
    have e6 : 5 / (10 ^ 6 * (k : ℝ)) + 1 / (10 ^ 6 * (k : ℝ)) = 6 / (10 ^ 6 * (k : ℝ)) := by ring
    rw [e6] at h6
    linarith

end Run

end CSD.RecordLayer

end
