/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.WeightedTwoSystems
public import CsdLean4.RecordLayer.FlatKernelTorus

/-!
# An embedding of a region with a turn of the internal space

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP1, task 4; BACKLOG #448 block (4),
item (ii); `specs/operational-spacetime-architecture.md` §8.11. No new assumption.

A chart of the disclinated lattice embeds a region into the lattice with the spinor turned
on the chart's second quadrant (UD-491). Here that kind of embedding is set up once: a map
of sites `ι : B → A` with a unitary `T b` of the internal space at each site of the region.

* `twEmbed`, ★★ `twEmbed_isometry`, `twEmbed_conj_apply` (the block of `H` seen through the
  embedding is `T† H T`, site by site), `twEmbed_mul_conjTranspose` (the projection on the
  region's sites), `expW_mul_twEmbed` (a weight on sites passes through);
* `cutP_mul_cutP`, `cutP_congr`, ★★ `two_cut_pieces` — if the region's projection is the
  product of two diagonal cuts, what the system has beyond the embedded block is the sum of
  what the first cut removes and what the second removes inside the first;
* `ringDist0_intCast` — on a ring of length `L`, the distance of an integer `d` from `0` is
  `|d|` when `2|d| ≤ L`;
* `exists_int_ringDist0` — every site of the ring is an integer at its own distance.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§8.11);
`specs/unified-record-spacetime-plan.md` (UD-491, UD-505, UD-516, UD-518);
`RecordLayer/WeightedTwoSystems.lean` (`norm_compress_two_systems_weighted_le`);
`RecordLayer/DisclinationTransfer.lean` (`embedMat`); `RecordLayer/SharpDiracCone.lean`
(`ringDist0`); `RecordLayer/TorusBoxTransfer.lean` (`cutP`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix

namespace CSD.RecordLayer

section Twist

variable {A B S : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype S]
  [DecidableEq S]

/-- **The embedding of a region's sites with a turn of the internal space at each.** -/
def twEmbed (ι : B → A) (T : B → Matrix S S ℂ) : Matrix (A × S) (B × S) ℂ :=
  Matrix.of fun p x => if p.1 = ι x.1 then T x.1 p.2 x.2 else 0

omit [Fintype B] [DecidableEq B] [DecidableEq S] in
/-- The block of `H` seen through the embedding. -/
theorem twEmbed_conj_apply {ι : B → A} (T : B → Matrix S S ℂ) (H : Matrix (A × S) (A × S) ℂ)
    (x y : B × S) :
    ((twEmbed ι T)ᴴ * H * twEmbed ι T) x y
      = ((T x.1)ᴴ * (Matrix.of fun a b => H (ι x.1, a) (ι y.1, b)) * T y.1) x.2 y.2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, twEmbed, Matrix.of_apply,
    Fintype.sum_prod_type]
  have e1 : ∀ (q : A) (b : S),
      (∑ a : A, ∑ s : S, star (if a = ι x.1 then T x.1 s x.2 else 0) * H (a, s) (q, b))
        = ∑ s : S, star (T x.1 s x.2) * H (ι x.1, s) (q, b) := by
    intro q b
    rw [Finset.sum_eq_single (ι x.1)]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  simp only [e1]
  rw [Finset.sum_eq_single (ι y.1)]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

omit [Fintype B] in
/-- ★★ **It is an isometry** when the map of sites is injective and each turn is unitary. -/
theorem twEmbed_isometry {ι : B → A} (hι : Function.Injective ι) {T : B → Matrix S S ℂ}
    (hT : ∀ b, (T b)ᴴ * T b = 1) : (twEmbed ι T)ᴴ * twEmbed ι T = 1 := by
  ext x y
  have e := twEmbed_conj_apply (ι := ι) T (1 : Matrix (A × S) (A × S) ℂ) x y
  rw [Matrix.mul_one] at e
  rw [e]
  by_cases h : x.1 = y.1
  · have hb : (Matrix.of fun a b => (1 : Matrix (A × S) (A × S) ℂ) (ι x.1, a) (ι y.1, b))
        = (1 : Matrix S S ℂ) := by
      ext a b
      simp [h, Matrix.one_apply]
    rw [hb, Matrix.mul_one, h, hT]
    simp [Matrix.one_apply, Prod.ext_iff, h]
  · have hb : (Matrix.of fun a b => (1 : Matrix (A × S) (A × S) ℂ) (ι x.1, a) (ι y.1, b))
        = (0 : Matrix S S ℂ) := by
      ext a b
      simp [hι.ne h]
    rw [hb, Matrix.mul_zero, Matrix.zero_mul]
    have hxy : x ≠ y := fun e' => h (by rw [e'])
    simp [hxy]

/-- A weight that depends on the site passes through the embedding. -/
theorem expW_mul_twEmbed {V Vr : Type*} {ι : B → A} (T : B → Matrix S S ℂ) {σ : A × S → V}
    {σr : B × S → Vr} {w : V → ℝ} {wr : Vr → ℝ}
    (hw : ∀ b s s', w (σ (ι b, s)) = wr (σr (b, s'))) (c : ℝ) :
    expW σ w c * twEmbed ι T = twEmbed ι T * expW σr wr c := by
  ext p x
  simp only [expW, Matrix.diagonal_mul, Matrix.mul_diagonal, twEmbed, Matrix.of_apply]
  by_cases h : p.1 = ι x.1
  · have hp : p = (ι x.1, p.2) := Prod.ext h rfl
    simp only [h, ↓reduceIte]
    rw [hp, hw x.1 p.2 x.2]
    ring
  · simp only [h, ↓reduceIte, mul_zero, zero_mul]

omit [Fintype A] [DecidableEq B] in
open scoped Classical in
/-- Embedding and then its adjoint is the projection on the region's sites. -/
theorem twEmbed_mul_conjTranspose {ι : B → A} (hι : Function.Injective ι)
    {T : B → Matrix S S ℂ} (hT : ∀ b, T b * (T b)ᴴ = 1) :
    twEmbed ι T * (twEmbed ι T)ᴴ = cutP (fun p : A × S => p.1 ∈ Set.range ι) := by
  ext p q
  rw [cutP, Matrix.diagonal_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [twEmbed, Matrix.of_apply, Matrix.conjTranspose_apply]
  by_cases hp : p.1 ∈ Set.range ι
  · obtain ⟨b0, hb0⟩ := hp
    rw [Finset.sum_eq_single b0]
    · by_cases hq : q.1 = ι b0
      · have e : ∑ s : S, (if p.1 = ι b0 then T b0 p.2 s else 0)
            * star (if q.1 = ι b0 then T b0 q.2 s else 0)
            = (T b0 * (T b0)ᴴ) p.2 q.2 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp [hb0.symm, hq, Matrix.conjTranspose_apply]
        rw [e, hT, Matrix.one_apply]
        have hiff : p = q ↔ p.2 = q.2 :=
          ⟨fun h => by rw [h], fun h => Prod.ext (by rw [← hb0, hq]) h⟩
        have hmem : p.1 ∈ Set.range ι := ⟨b0, hb0⟩
        by_cases h2 : p.2 = q.2
        · simp [hiff.2 h2]
          exact ⟨b0, by rw [← hiff.2 h2]; exact hb0⟩
        · have : p ≠ q := fun h => h2 (hiff.1 h)
          simp [h2, this]
      · have hpq : p ≠ q := fun h => hq (by rw [← h, ← hb0])
        simp [hq, hpq]
    · intro b _ hb
      have : p.1 ≠ ι b := fun h => hb (hι (by rw [← h, ← hb0])).symm
      simp [this]
    · simp
  · have h0 : ∀ b, p.1 ≠ ι b := fun b h => hp ⟨b, h.symm⟩
    simp [h0, hp]

end Twist

section TwoCuts

variable {m r V : Type*} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

theorem cutP_mul_cutP (c c' : m → Prop) : cutP c * cutP c' = cutP fun p => c p ∧ c' p := by
  classical
  rw [cutP, cutP, cutP, Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  by_cases h : c p <;> by_cases h' : c' p <;> simp [h, h']

omit [Fintype m] in
theorem cutP_congr {c c' : m → Prop} (h : ∀ p, c p ↔ c' p) : cutP c = cutP c' := by
  have : c = c' := funext fun p => propext (h p)
  rw [this]

omit [DecidableEq r] in
/-- ★★ **What two cuts remove, in two pieces.** If the region's projection is the product of
two diagonal cuts, the system's generator minus the embedded block is the sum of what the
first cut removes and what the second removes inside the first. -/
theorem two_cut_pieces {J : Matrix m r ℂ} {c0 c1 : m → Prop} (H : Matrix m m ℂ)
    (hP : J * Jᴴ = cutP c0 * cutP c1) :
    (-Complex.I) • H - J * ((-Complex.I) • (Jᴴ * H * J)) * Jᴴ
      = (-Complex.I) • (H - cutP c0 * H * cutP c0)
        + (-Complex.I) • (cutP c0 * (H - cutP c1 * H * cutP c1) * cutP c0) := by
  classical
  have hcomm : cutP c1 * cutP c0 = cutP c0 * cutP c1 := by
    rw [cutP_mul_cutP, cutP_mul_cutP]
    exact cutP_congr fun p => and_comm
  have e : J * ((-Complex.I) • (Jᴴ * H * J)) * Jᴴ
      = (-Complex.I) • (cutP c0 * cutP c1 * H * (cutP c0 * cutP c1)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← hP]
    simp only [Matrix.mul_assoc]
  have e1 : cutP c0 * (cutP c1 * H * cutP c1) * cutP c0
      = cutP c0 * cutP c1 * H * (cutP c0 * cutP c1) := by
    calc cutP c0 * (cutP c1 * H * cutP c1) * cutP c0
        = cutP c0 * cutP c1 * H * (cutP c1 * cutP c0) := by simp only [Matrix.mul_assoc]
      _ = cutP c0 * cutP c1 * H * (cutP c0 * cutP c1) := by rw [hcomm]
  rw [e, ← smul_sub, ← smul_add, Matrix.mul_sub, Matrix.sub_mul, e1]
  congr 1
  abel

end TwoCuts

section Ring

variable {L : ℕ} [NeZero L]

/-- On a ring of length `L`, the distance of an integer `d` from `0` is `|d|` when
`2 |d| ≤ L`. -/
theorem ringDist0_intCast {d : ℤ} (h : 2 * |d| ≤ L) :
    ringDist0 L ((d : ℤ) : ZMod L) = ((|d| : ℤ) : ℝ) := by
  have hL : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hv := ZMod.val_intCast (n := L) d
  rw [ringDist0]
  rcases le_or_gt 0 d with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    have hm : d % (L : ℤ) = d := Int.emod_eq_of_lt h0 (by omega)
    rw [hm] at hv
    have hr : (((d : ZMod L).val : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hv
    rw [hr, min_eq_left]
    have : (2 : ℝ) * d ≤ L := by exact_mod_cast h
    linarith
  · rw [abs_of_neg h0] at h ⊢
    have hm : d % (L : ℤ) = d + L := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm] at hv
    have hr : (((d : ZMod L).val : ℕ) : ℝ) = (d : ℝ) + L := by exact_mod_cast hv
    rw [hr, min_eq_right]
    · push_cast
      ring
    · have : (2 : ℝ) * (-(d : ℝ)) ≤ L := by exact_mod_cast h
      linarith

/-- Every site of the ring is an integer at its own distance from `0`. -/
theorem exists_int_ringDist0 (j : ZMod L) :
    ∃ d : ℤ, ((d : ℤ) : ZMod L) = j ∧ ((|d| : ℤ) : ℝ) = ringDist0 L j := by
  have hlt : j.val < L := ZMod.val_lt j
  by_cases h : 2 * j.val ≤ L
  · refine ⟨(j.val : ℤ), by rw [Int.cast_natCast, ZMod.natCast_zmod_val], ?_⟩
    rw [ringDist0, abs_of_nonneg (by positivity), min_eq_left]
    · push_cast
      rfl
    · have : (2 : ℝ) * (j.val : ℝ) ≤ L := by exact_mod_cast h
      linarith
  · refine ⟨(j.val : ℤ) - L, by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, sub_zero], ?_⟩
    rw [ringDist0, abs_of_neg (by omega), min_eq_right]
    · push_cast
      ring
    · have : (L : ℝ) < 2 * (j.val : ℝ) := by
        have : L < 2 * j.val := by omega
        exact_mod_cast this
      linarith

end Ring

end CSD.RecordLayer

end
