/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TorusRemoteRecordSpeed

/-!
# The family's messenger at a detector a third as far

**Category:** 7-SigmaLayer (the record layer). BACKLOG #448 (SP1, task 5), #447. No new
assumption.

`torus_family_aimed_obs` (UD-379) is for detectors at least `16384 Q k` sites from the
source along one axis. A box of a chart of the disclinated lattice must be narrower than
half the torus, and a run of that length leaves no room in it for a clock on both sides of a
seam. Here the same estimate for a run a third as long at most: `τ ≤ 2048`, one axis with
`τ n̂ ≥ 6144`, so `8192 Q k` sites along an axis.

* ★★ `torus_family_short_obs` — **with `T = τ Q k`: the projector "within `π/(20000 k)` on
  every axis" has expectation at most `1/(10⁶ k)` up to `T − T/(2900 k)` and at least
  `1 − 1/(10⁶ k)` on `[T − T/(15100 k), T + T/(15100 k)]`.**

## Exact scope

* The proof is UD-379's with the angles `π/4` in place of `π/2` and `3π/4`; the lead and the
  window are `2900` and `15100` in place of `5900` and `46000`. Nothing else changes.
* Flow times (UA-7); the packet is the family's, on the whole torus.

References: `specs/BACKLOG.md` #448, #447; `specs/operational-spacetime-architecture.md`
(§8.11); `specs/unified-record-spacetime-plan.md` (UA-7, UA-18, UD-343, UD-379, UD-524);
`RecordLayer/TorusRemoteRecordSpeed.lean` (`torus_aimed_gate_obs`,
`torus_family_aimed_obs`); `RecordLayer/UnifiedTorusRestFamily.lean` (`fam_angle_le`,
`flatTailD_fam_le`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Family

variable {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ] [DecidableEq κ] {C₀ : Matrix κ κ ℂ}

set_option maxHeartbeats 1600000 in
/-- ★★ **The family's messenger `j` at a detector a third as far.** The detector at the site
`sv Q k`, `3 sv = 4 τ n̂_j`, `τ ≤ 2048`, one axis `i₀` with `τ n̂_{j,i₀} ≥ 6144`; `T = τ Q k`.
The projector "within `π/(20000 k)` on every axis" has expectation at most `1/(10⁶ k)` up to
`T − T/(2900 k)` and at least `1 − 1/(10⁶ k)` on `[T − T/(15100 k), T + T/(15100 k)]`. -/
theorem torus_family_short_obs {Q k τ : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (sv : Fin 3 → ℕ)
    (hsv : ∀ l, 3 * sv l = 4 * τ * isoDir j l) (hτ : τ ≤ 2048) (i₀ : Fin 3)
    (hi₀ : 6144 ≤ τ * isoDir j i₀) (hC : C₀.IsHermitian) (q : GenArena κ) :
    (∀ s, 0 ≤ s → s ≤ (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (2900 * k) →
        arenaObs (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (fun _ : κ => famSite L Q k sv) (torusNear L (fun _ => Real.pi / (20000 * k))))
          (prodRay (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
            (famMu k)) s) (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j)))
            (arenaKick (idxFreeU hC s) q)) ≤ 1 / (10 ^ 6 * k))
      ∧ ∀ s, (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (15100 * k) ≤ s →
        s ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (15100 * k) →
        1 - 1 / (10 ^ 6 * k) ≤
          arenaObs (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (fun _ : κ => famSite L Q k sv) (torusNear L (fun _ => Real.pi / (20000 * k))))
          (prodRay (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
            (famMu k)) s) (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j)))
            (arenaKick (idxFreeU hC s) q)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hτr : (τ : ℝ) ≤ 2048 := by exact_mod_cast hτ
  have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
  have hi₀r : (6144 : ℝ) ≤ (τ : ℝ) * (isoDir j i₀ : ℝ) := by exact_mod_cast hi₀
  have hn3 := isoDir_cast_le j
  have hn0 : ∀ l, (0 : ℝ) ≤ isoDir j l := fun l => Nat.cast_nonneg _
  set T : ℝ := (τ : ℝ) * Q * k with hT
  have hT0 : 0 ≤ T := by positivity
  have hTpos : 0 < T := by
    have : (0 : ℝ) < τ := by
      by_contra h
      rw [not_lt] at h
      have : (τ : ℝ) = 0 := le_antisymm h hτ0
      rw [this] at hi₀r
      linarith
    positivity
  set εa : ℝ := Real.pi / (200000 * (k : ℝ) ^ 2) with hεa
  have hεa0 : 0 ≤ εa := by positivity
  have hεak : εa * k ≤ Real.pi / 200000 := by
    have e : εa * k = Real.pi / 200000 / k := by
      rw [hεa]
      field_simp
    rw [e]
    exact div_le_self (by positivity) hk1
  -- the box's angles at `T`, in absolute value
  have hA : ∀ l, Real.pi * τ * (isoDir j l : ℝ) / 24576 - εa
        ≤ |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T
      ∧ |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T
        ≤ Real.pi * τ * (isoDir j l : ℝ) / 24576 + εa := fun l => by
    have h := fam_angle_le hk hQ1 hL (hτ.trans (by norm_num)) j l
    have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T
        = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T| := by
      rw [abs_mul (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l) T,
        abs_of_nonneg hT0]
    rw [e]
    have hθ : 0 ≤ Real.pi * τ * (isoDir j l : ℝ) / 24576 := by positivity
    have h1 := (abs_le.1 h).1
    have h2 := abs_sub_abs_le_abs_sub
      (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T)
      (Real.pi * τ * (isoDir j l : ℝ) / 24576)
    rw [abs_of_nonneg hθ] at h2
    exact ⟨by
      linarith [le_abs_self (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T)],
      by linarith⟩
  have hθhi : ∀ l, Real.pi * τ * (isoDir j l : ℝ) / 24576 ≤ Real.pi / 4 := fun l => by
    have h1 : (τ : ℝ) * (isoDir j l : ℝ) ≤ 2048 * 3 :=
      mul_le_mul hτr (hn3 l) (hn0 l) (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 hπ0.le
    linarith
  have hθlo : Real.pi / 4 ≤ Real.pi * τ * (isoDir j i₀ : ℝ) / 24576 := by
    have := mul_le_mul_of_nonneg_left hi₀r hπ0.le
    linarith
  -- the site
  have hsvr : ∀ l, (sv l : ℝ) = 4 * τ * (isoDir j l : ℝ) / 3 := fun l => by
    have h := hsv l
    have h' : (3 : ℝ) * sv l = 4 * τ * isoDir j l := by exact_mod_cast h
    linarith
  have hsite : ∀ l, (famSite L Q k sv l).val = sv l * Q * k := fun l => by
    refine ZMod.val_natCast_of_lt ?_
    have h1 : sv l ≤ 24576 := by
      have := hsv l
      have h2 : τ * isoDir j l ≤ 2048 * 3 := Nat.mul_le_mul hτ (isoDir_le j l)
      have h3 : 4 * τ * isoDir j l = 4 * (τ * isoDir j l) := by ring
      omega
    rw [hL]
    calc sv l * Q * k ≤ 24576 * Q * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      _ < 65536 * Q * k := by
        have : 0 < Q * k := Nat.mul_pos (by omega) (by omega)
        nlinarith
  have harg : ∀ l, 2 * Real.pi * ((famSite L Q k sv l).val : ℝ) / L
      = Real.pi * τ * (isoDir j l : ℝ) / 24576 := fun l => by
    rw [hsite, hLr]
    push_cast
    rw [hsvr]
    field_simp
    ring
  -- the widths
  have hδ0 : (0 : ℝ) ≤ Real.pi / (60000 * k) := by positivity
  have hδπ : Real.pi / (60000 * k) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hδ1 : Real.pi / (60000 * k) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hγ : Real.cos (Real.pi / (60000 * k)) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / (60000 * k))
      (by rw [abs_of_pos (by positivity)]; exact hδ1)
    have h2 : 0 < (Real.pi / (60000 * k)) ^ 2 / 4 := by positivity
    linarith
  have hw2 : 2 * (Real.pi / (60000 * k)) ≤ Real.pi / (20000 * k) := by
    have e : 2 * (Real.pi / (60000 * k)) = Real.pi / (20000 * k) * (2 / 3) := by
      field_simp
      ring
    rw [e]
    have : 0 < Real.pi / (20000 * k) := by positivity
    linarith
  have hwπ : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)) ≤ Real.pi := by
    have a1 : Real.pi / (20000 * k) ≤ Real.pi / 20000 :=
      div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
    have a2 : Real.pi / (60000 * k) ≤ Real.pi / 60000 :=
      div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
    linarith
  have hεaδ : εa < Real.pi / (60000 * k) := by
    rw [hεa, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hwT : ∀ (D : ℝ), 0 < D → (T - (T - T / (D * k))) = T / (D * k) := fun D _ => by ring
  have hTk : ∀ (c D : ℝ), 0 < D → c * (T / (D * k)) = c * T / D / k := fun c D hD => by
    field_simp
  -- the tail
  have htc : T + T / (15100 * k) ≤ 7000 * Q * k := by
    have h1 : T / (15100 * k) ≤ T := div_le_self hT0 (by nlinarith)
    have h2 : T ≤ 6144 * Q * k := by
      rw [hT]
      have := mul_le_mul_of_nonneg_right hτr (by positivity : (0 : ℝ) ≤ Q * k)
      linarith [show (τ : ℝ) * Q * k = τ * (Q * k) by ring,
        show (6144 : ℝ) * Q * k = 6144 * (Q * k) by ring]
    have h3 : T / (15100 * k) ≤ 6144 * Q * k / 15100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 15100)]
    nlinarith
  exact torus_aimed_gate_obs cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (famMu_pos hk) hC (fastLo Q j)
    (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL) (famMom k j)
    (wk := fun _ => (famN k : ℕ) * (2 * Real.pi / L)) (fun _ => by positivity)
    (abs_angleZD_window_le (fastLo Q j) (famMom k j)
      (fun l => famMom_eq_angle hk hQ1 hL j l) (famN k))
    (famPacket_ne_zero hk hQ hL j) q
    (famSite L Q k sv)
    (w := fun _ => Real.pi / (20000 * k)) (δ := fun _ => Real.pi / (60000 * k))
    (fun _ => hδ0) (fun _ => hγ)
    (fun _ => hw2)
    (fun _ => hwπ)
    (ε := 1 / (10 ^ 6 * k)) (ta := T - T / (2900 * k)) (tb := T - T / (15100 * k))
    (tc := T + T / (15100 * k)) (T := T)
    (fun l => by
      have h := (hA l)
      rw [harg l]
      have hd : |Real.pi * τ * (isoDir j l : ℝ) / 24576
          - 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T| ≤ εa := by
        have := fam_angle_le hk hQ1 hL (hτ.trans (by norm_num)) j l
        rw [abs_sub_comm]
        exact this
      rw [← Real.cos_abs (Real.pi * τ * (isoDir j l : ℝ) / 24576 - _)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hδπ (lt_of_le_of_lt hd hεaδ))
    (flatTailD_fam_le hk hQ hL (by positivity) htc)
    (by
      have : T / (2900 * k) ≤ T := div_le_self hT0 (by nlinarith)
      linarith)
    (by
      have : T / (15100 * k) ≤ T / (2900 * k) :=
        div_le_div_of_nonneg_left hT0 (by positivity) (by nlinarith)
      linarith)
    (by
      have : 0 ≤ T / (15100 * k) := by positivity
      linarith)
    (by
      have : 0 ≤ T / (15100 * k) := by positivity
      linarith)
    (i₀ := i₀)
    (by
      rw [hwT 2900 (by norm_num)]
      have h := (hA i₀).1
      have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i₀| * (T / (2900 * k))
          = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i₀| * T / 2900 / k := by
        field_simp
      have e2 : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k))
          = Real.pi / 12000 / k := by
        field_simp
        ring
      rw [e, e2, div_lt_div_iff_of_pos_right hk0]
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)
    (by
      have h := (hA i₀).2
      have h2 := hθhi i₀
      have e2 : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)) ≤ Real.pi / 12000 := by
        have : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k))
            = Real.pi / 12000 / k := by
          field_simp
          ring
        rw [this]
        exact div_le_self (by positivity) hk1
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)
    (fun l => by
      rw [hwT 15100 (by norm_num)]
      have h := (hA l).2
      have h2 := hθhi l
      have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * (T / (15100 * k))
          = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T / 15100 / k := by
        field_simp
      have e2 : Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k))
          = Real.pi / 60000 / k := by
        field_simp
        ring
      rw [e, e2, div_le_div_iff_of_pos_right hk0]
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)
    (fun l => by
      have e0 : T + T / (15100 * k) - T = T / (15100 * k) := by ring
      rw [e0]
      have h := (hA l).2
      have h2 := hθhi l
      have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * (T / (15100 * k))
          = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T / 15100 / k := by
        field_simp
      have e2 : Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k))
          = Real.pi / 60000 / k := by
        field_simp
        ring
      rw [e, e2, div_le_div_iff_of_pos_right hk0]
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)


end Family

end CSD.RecordLayer

end
