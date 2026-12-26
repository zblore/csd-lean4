/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ThirdGroupFamily
public import CsdLean4.RecordLayer.TorusReceptionHistory
public import CsdLean4.RecordLayer.TriangleOpenPreparation

/-!
# The third group's runs from starts of non-zero measure

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, owed item (a) of block (25);
work package 4; node N1 and item F7 of `specs/operational-spacetime-architecture.md`. No new
assumption.

`torus_cross_family_charts` (UD-447) holds for each of the third group's ten runs from one
start: a product ray, on the fibre where the pointers' profiles vanish, where the pointer does
not act on the carriers. Here each run starts anywhere in a set of non-zero measure: the two
carriers' ray turned by any unitary within `1/(5 · 10⁶ k)` of the identity, the gated pointer
within `1/(2 · 10¹¹ k²)` of `(1/12, 0)` in both angles, and the other pointer anywhere. Off
the fibre the gated pointer acts back on the messenger and the clock: they move by the free
flow of the uncoupled matrix plus the gate times the conserved profile value.

* ★★ `coincFlow_fibre_snd` — the two-pointer run on any fibre, from any ray, when the first
  pointer has no observable: the last pointer is at `pshift (freeShift …)` along the free
  orbit of `H + h(ψ₂) G`;
* `norm_levelGate_le_one` — the gate has norm at most `1`;
* ★★★ `torus_cross_history` — the history of the pointer that reads the family's messenger at
  a clock of the third group;
* ★★★ `torus_cross_count_open` — **one clock of the third group from such a start: a tick
  count whose product with the rest tick is within `14 Q` of `(4/5) τ Q k`**;
* `crossStartSet`, ★★ `echoMuL_crossStartSet_pos` — **the set of those starts has non-zero
  measure in the run's arena**, for `μ_FS ⊗ vol²`;
* ★★★ `torus_cross_family_charts_open` — **the third group's ten runs, each from any start of
  its set: corrected readings within `56 Q` of the group's distances from the first event and
  of `4800 Q k` plus those distances from the second.**

## Exact scope

* **The sets shrink along the family**: radius `1/(5 · 10⁶ k)` for the ray and
  `1/(2 · 10¹¹ k²)` for the gated pointer. Non-zero measure at each `k`, not uniformly in `k`,
  as `torus_family_triangle_robust`. The drift bound is the operator-norm bound with the
  factor of the run's length.
* **The readings' bound is `56 Q`, against `52 Q` on the fibre**: one more `Q` in each count.
  `three_groups_charts_linear` (UD-448) asks for `e ≤ 24 Q k`, which `56 Q` meets for `k ≥ 3`.
* **Ten runs, each with its own arena and its own set of starts**; not one arena for the ten.
  The runs of the other two groups off the fibre are those of
  `RecordLayer/TorusOneArenaOpenStarts.lean`, in another arena.
* The velocity, the places and the offsets are supplied; flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/operational-spacetime-architecture.md` (N1, F7);
`specs/unified-record-spacetime-plan.md` (UA-18, UD-447, UD-448, UD-458);
`RecordLayer/ThirdGroupFamily.lean` (`torus_cross_count`, `torus_cross_family_charts`);
`RecordLayer/TorusReceptionHistory.lean` (`torus_family_moving_history`);
`RecordLayer/TriangleOpenPreparation.lean` (`family_pointer_robust_reading`,
`torus_family_triangle_robust`); `RecordLayer/TriangleBackReaction.lean`
(`fibre_pointer_robust_count`); `RecordLayer/UnifiedTwoPointer.lean`
(`twoCoupledFlow_reindex`); `RecordLayer/UnifiedTriFibre.lean` (`NearStart`,
`scaledTrainF_near`); `RecordLayer/UnifiedTurnedRays.lean` (`turnedRays`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The two-pointer run on any fibre -/

section Fibre

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {a b : ℕ}
  (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f h : ℝ → ℝ}
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {G : Matrix (ι × κ) (ι × κ) ℂ}

/-- ★★ **The last pointer of the two-pointer run, on any fibre and from any ray**, when the
first pointer has no observable: it is turned by `freeShift` along the free orbit of the
uncoupled matrix plus the gate times the conserved value of the last pointer's profile. -/
theorem coincFlow_fibre_snd (hA : A₀.IsHermitian) (hC : C₀.IsHermitian) (hG : G.IsHermitian)
    (hf : Function.Periodic f 1) (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f)
    (hch : ContDiff ℝ ∞ h) (P : GenArena (ι × κ)) (θ ψ : KTorus) (t : ℝ) :
    (coincFlow e₁ e₂ A₀ C₀ 0 G hf hh hc hch t
        ((idxArenaEquiv (prodIdx e₁ e₂) P, θ), ψ)).2
      = pshift (freeShift (idxCoupledH_isHermitian (compositeH_isHermitian hA hC) hG hh ψ.2)
          G (hh.deriv_periodic.lift ψ.2) P t) ψ := by
  have key : ∀ s, idxTwoCarrierU (compositeH_isHermitian hA hC)
      (Matrix.isHermitian_zero (n := ι × κ) (α := ℂ)) hG hf hh θ.2 ψ.2 s
      = idxFreeU (idxCoupledH_isHermitian (compositeH_isHermitian hA hC) hG hh ψ.2) s :=
    fun s => by
      apply Subtype.ext
      rw [idxTwoCarrierU_val, idxFreeU_val, idxTwoH, idxCoupledH]
      simp
  rw [coincFlow, twoCoupledFlow_reindex (prodIdx e₁ e₂) (compositeH_isHermitian hA hC)
    Matrix.isHermitian_zero hG hf hh hc hch t P θ ψ, idxTwoShiftSnd_eq]
  simp only [key]
  rfl

end Fibre

section Runs

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- The gate of a messenger and a two-level device, through the level swap, has norm at most
`1`. -/
theorem norm_levelGate_le_one (σ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (c : Fin 3 → ZMod L) (w : ℝ) :
    ‖gateOp σ (shiftedDeviceSiteD (S := Fin 2 × Fin 2) c)
      (fun k' k'' => ¬ torusNear L (fun _ => w) k' k'')
      (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))‖ ≤ 1 :=
  norm_idem_mul_invol_le_one (coincProj_isHermitian _ _ _) (coincProj_mul_self _ _ _)
    (kronecker_isHermitian Matrix.isHermitian_one (levelSwap_isHermitian _))
    (by rw [← Matrix.mul_kronecker_mul, one_mul, levelSwap_mul_self,
      Matrix.one_kronecker_one])

set_option maxHeartbeats 4000000 in
/-- ★★★ **The history of the pointer that reads the family's messenger at a clock of the
third group.** The statement of `torus_family_moving_history` for a clock whose momentum
`κ/k` is along the second axis, started at `Q k · c` with `crossRelV j · τ = c`: the
displacement is within `41/1000` of `A (1 − cos R t)` up to `T − T/(D k)`, with `R` between
`4/5` and `4/5 + 10⁻⁶/k` of `16/Q` and `19/100 ≤ A ≤ 1/4`, and changes by at most `1/1000`
inside `[T − T/(W k), T + T/(W k)]`. -/
theorem torus_cross_history {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, crossRelV j l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) :
    ∃ R A : ℝ, 0 < R ∧ 4 / 5 * (16 / (Q : ℝ)) ≤ R
      ∧ R ≤ (4 / 5 + 1 / (10 ^ 6 * (k : ℝ))) * (16 / (Q : ℝ))
      ∧ 19 / 100 ≤ A ∧ A ≤ 1 / 4
      ∧ (∀ t, 0 ≤ t → t ≤ (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (D * k) →
          |coincShift (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
              (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
                (famMovMu k + 16 / (Q : ℝ)))
              (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
                (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
                (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
                (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
              (-(16 / (10 * (Q : ℝ))))
              (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famDevice_ne_zero hk hQ hL (famMovMu_pos hk) (dirLo Q
                  crossDir))) t
              - A * (1 - Real.cos (R * t))| ≤ 41 / 1000)
      ∧ ∀ s t, (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ s → s ≤ t →
          t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k) →
          |coincShift (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
              (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
                (famMovMu k + 16 / (Q : ℝ)))
              (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
                (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
                (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
                (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
              (-(16 / (10 * (Q : ℝ))))
              (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famDevice_ne_zero hk hQ hL (famMovMu_pos hk) (dirLo Q
                  crossDir))) t
              - coincShift (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
              (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
                (famMovMu k + 16 / (Q : ℝ)))
              (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
                (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
                (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
                (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
              (-(16 / (10 * (Q : ℝ))))
              (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famDevice_ne_zero hk hQ hL (famMovMu_pos hk) (dirLo Q
                  crossDir))) s| ≤ 1 / 1000 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have hL0 : (L : ℝ) ≠ 0 := by rw [hLr]; positivity
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hτ0r : (0 : ℝ) < τ := by exact_mod_cast hτ0
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hDk : (0 : ℝ) < D * k := by positivity
  have hWr : (1000 : ℝ) ≤ W := by exact_mod_cast hW
  have hDWr : (D : ℝ) ≤ W := by exact_mod_cast hDW
  have hWk : (1000 : ℝ) ≤ W * k := by nlinarith
  set T : ℝ := (τ : ℝ) * Q * k with hT
  have hT0 : 0 < T := by positivity
  have hμ := famMovMu_pos hk
  have hμlo := one_div_le_famMovMu hk
  -- the rest splitting and the profile
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hΔQ : 16 / (Q : ℝ) * Q = 16 := by field_simp
  have hΔμ : 16 / (Q : ℝ) ≤ 1 / (10 ^ 12 * (k : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hQ0 (by positivity)]
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith
  have hΔ : 16 / (Q : ℝ) ≤ famMovMu k / (10 ^ 9 * k) := by
    have h1 : 1 / (10 ^ 12 * (k : ℝ) ^ 2) = 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) := by
      field_simp
      ring
    have h2 : 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) ≤ famMovMu k / (10 ^ 9 * k) :=
      div_le_div_of_nonneg_right hμlo (by positivity)
    linarith
  have hΔμ9 : 16 / (Q : ℝ) / famMovMu k ≤ 1 / 10 ^ 9 := by
    rw [div_le_iff₀ hμ]
    have : famMovMu k / (10 ^ 9 * k) ≤ famMovMu k / 10 ^ 9 :=
      div_le_div_of_nonneg_left hμ.le (by norm_num) (by nlinarith)
    have e : 1 / 10 ^ 9 * famMovMu k = famMovMu k / 10 ^ 9 := by ring
    linarith
  have hg0 : (0 : ℝ) < 16 / (10 * (Q : ℝ)) := by positivity
  have hgΔ : 16 / (10 * (Q : ℝ)) = 16 / (Q : ℝ) / 10 := by
    field_simp
  obtain ⟨hRlo, hRhi⟩ := dirRate_mem hk crossDir_sq_sum hΔ0 hΔ
  have hR : 0 < latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (dirMom k crossDir)
      - latticeED 2 (famMovMu k) (dirMom k crossDir) := by linarith
  have hd6 : 1 / (10 ^ 6 * (k : ℝ)) ≤ 1 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hR81 : latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (dirMom k crossDir)
      - latticeED 2 (famMovMu k) (dirMom k crossDir) ≤ 81 / 100 * (16 / (Q : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hd6 hΔ0.le
    nlinarith
  -- the lattice spacing in angle
  have hx0 : 0 < 2 * Real.pi / (L : ℝ) := by rw [hLr]; positivity
  have hxQ : 2 * Real.pi / (L : ℝ) * (Q * k) = Real.pi / 32768 := by
    rw [hLr]
    field_simp
    ring
  have hxs' : ∀ s : ℝ, 2 * Real.pi / (L : ℝ) * s = Real.pi / 32768 * (s / (Q * k)) :=
    fun s => by
      rw [← hxQ]
      field_simp
  have hK : (10 : ℝ) ^ 40 * (k : ℝ) ^ 9 ≤ Q * k := by
    have := mul_le_mul_of_nonneg_right hQr hk0.le
    linarith [show (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 * k = 10 ^ 40 * (k : ℝ) ^ 9 by ring]
  have hx9 : 2 * Real.pi / (L : ℝ) * (k : ℝ) ^ 9 ≤ 1 / 10 ^ 44 := by
    have h1 : 2 * Real.pi / (L : ℝ) * (10 ^ 40 * (k : ℝ) ^ 9)
        ≤ 2 * Real.pi / (L : ℝ) * (Q * k) := mul_le_mul_of_nonneg_left hK hx0.le
    rw [hxQ] at h1
    have h2 : Real.pi / 32768 ≤ 1 / 10 ^ 4 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    nlinarith
  -- cosines and widths
  have hδ1 : Real.pi / (120000 * k) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hδ1' : Real.pi / (60000 * k) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hγd : Real.cos (Real.pi / (120000 * k)) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / (120000 * k))
      (by rw [abs_of_pos (by positivity)]; exact hδ1)
    have h2 : 0 < (Real.pi / (120000 * k)) ^ 2 / 4 := by positivity
    linarith
  have hγ : Real.cos (Real.pi / (60000 * k)) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / (60000 * k))
      (by rw [abs_of_pos (by positivity)]; exact hδ1')
    have h2 : 0 < (Real.pi / (60000 * k)) ^ 2 / 4 := by positivity
    linarith
  have hδ'd : Real.pi / (120000 * k) ≤ Real.pi / (60000 * k) :=
    div_le_div_of_nonneg_left hπ0.le (by positivity) (by nlinarith)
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
  have hwπ' : Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k)) ≤ Real.pi := by
    have : 0 ≤ Real.pi / (60000 * k) := by positivity
    linarith
  -- the windows
  have hwk := abs_angleZD_window_le (L := L) (fastLo Q j) (famMom k j)
    (fun l => famMom_eq_angle hk hQ1 hL j l) (famN k)
  have hwd := abs_angleZD_window_le (L := L) (dirLo Q crossDir) (dirMom k crossDir)
    (fun l => dirMom_eq_angle hk hQ1 hL crossDir l) (famDevN k)
  -- the alignment
  obtain ⟨hAlo, hAhi⟩ := flatAlignD_mem (L := L) cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) hμ
    (by linarith : famMovMu k ≤ famMovMu k + 16 / (Q : ℝ))
    (dirLo Q crossDir) (Nw := fun _ : Fin 3 => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
  have hA99 : 99 / 100 ≤ flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (famMovMu k)
      (famMovMu k + 16 / (Q : ℝ)) chartSpinor (dirLo Q crossDir) (fun _ : Fin 3 => famDevN k) := by
    refine le_trans ?_ hAlo
    rw [add_sub_cancel_left]
    have h4 : 0 ≤ 16 / (Q : ℝ) / famMovMu k := by positivity
    nlinarith
  -- the relative velocity and the site
  have hcosval : ∀ (θ : ℝ) (i : Fin 3),
      Real.cos (θ - 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
        = Real.cos (θ - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L) :=
    fun θ i => cos_sub_intCast_val _ θ
  have hrel : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (dirMom k crossDir) i * s
        - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
      = (groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (famMovMu k) (dirMom k crossDir) i
            - crossRelV j i) * (Real.pi / 32768 * (s / (Q * k)))
        + crossRelV j i * (Real.pi / 32768 * (s / (Q * k) - τ)) := fun s i => by
    have e1a : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = Real.pi / 32768 * (cv i : ℝ) := by
      rw [hLr]
      push_cast
      field_simp
      ring
    have e1 : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = crossRelV j i * (Real.pi / 32768 * τ) := by
      rw [e1a, ← hcv i]
      ring
    rw [e1]
    linear_combination (groupVelD 2 (famMu k) (famMom k j) i
      - groupVelD 2 (famMovMu k) (dirMom k crossDir) i) * hxs' s
  have hsplit : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (dirMom k crossDir) i * s
          + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
      = 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (dirMom k crossDir) i * s
        - 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L := fun s i => by ring
  -- the times
  have hTD0 : T / (W * k) ≤ T / (D * k) :=
    div_le_div_of_nonneg_left hT0.le hDk (by nlinarith)
  have hTDT : T / (D * k) ≤ T := div_le_self hT0.le (by nlinarith)
  have hta0 : (0 : ℝ) ≤ T - T / (D * k) := by linarith
  have hTle : T ≤ 6144 * (Q * k) := by
    rw [hT]
    have := mul_le_mul_of_nonneg_right hτr hQk.le
    linarith [show (τ : ℝ) * Q * k = τ * (Q * k) by ring]
  have hTW : T / (W * k) ≤ T / 1000 := div_le_div_of_nonneg_left hT0.le (by norm_num) hWk
  have htc7 : T + T / (W * k) ≤ 7000 * Q * k := by
    have : (7000 : ℝ) * Q * k = 7000 * (Q * k) := by ring
    linarith
  have hTDk0 : (0 : ℝ) ≤ T / (D * k) := by positivity
  have hTWk0 : (0 : ℝ) ≤ T / (W * k) := by positivity
  -- the clock's drift error
  have hεta : 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k)) * (T - T / (D * k)) ≤ 40 / 1000 := by
    have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k)) * T = 64 / 10 ^ 7 * τ := by
      rw [hT]
      field_simp
      ring
    have h1 : 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k)) * (T - T / (D * k))
        ≤ 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k)) * T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hεta0 : 0 ≤ 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k)) * (T - T / (D * k)) := by
    positivity
  have hAl : 6 / 25 ≤ -2 * -(16 / (10 * (Q : ℝ)))
      * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (famMovMu k)
        (famMovMu k + 16 / (Q : ℝ)) chartSpinor (dirLo Q crossDir) (fun _ : Fin 3 => famDevN k)
      / (latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (dirMom k crossDir)
        - latticeED 2 (famMovMu k) (dirMom k crossDir)) := by
    rw [le_div_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_left hA99 hΔ0.le
    nlinarith
  have hAu : -2 * -(16 / (10 * (Q : ℝ)))
      * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (famMovMu k)
        (famMovMu k + 16 / (Q : ℝ)) chartSpinor (dirLo Q crossDir) (fun _ : Fin 3 => famDevN k)
      / (latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (dirMom k crossDir)
        - latticeED 2 (famMovMu k) (dirMom k crossDir)) ≤ 1 / 4 := by
    rw [div_le_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_left hAhi hΔ0.le
    nlinarith
  obtain ⟨hS, hC⟩ := torus_moving_clock_history cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := famMu k) (famMu_pos hk) (Jd := 2)
    (μ₀ := famMovMu k) (μ₁ := famMovMu k + 16 / (Q : ℝ)) hμ (by linarith)
    (fastLo Q j) (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL)
    (famMom k j) (wk := fun _ => ((famN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (famPacket_ne_zero hk hQ hL j)
    (dirLo Q crossDir) (Nd := fun _ => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
    (dirMom k crossDir) (wd := fun _ => ((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwd
    (wsum := 3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
    (fun m hm => by
      rw [Fin.sum_univ_three]
      linarith [hwd m hm 0, hwd m hm 1, hwd m hm 2])
    (famMovSite L Q k cv) hR
    (-(16 / (10 * (Q : ℝ))))
    (w := fun _ => Real.pi / (20000 * k)) (δ' := fun _ => Real.pi / (60000 * k))
    (δd := fun _ => Real.pi / (120000 * k))
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) (dirMom k crossDir) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => hδ'd) (fun _ => hγ)
    (fun _ => hw2) (fun _ => hwπ)
    (δ₀ := 1 / 1000) (ε := 2 / (10 ^ 6 * k)) (ta := T - T / (D * k))
    (tb := T - T / (W * k)) (tc := T + T / (W * k))
    (by positivity)
    (by
      have a1 := flatTailD_fam_le hk hQ hL (by positivity) htc7
      have a2 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k) hμlo (by positivity) htc7
      have a3 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k + 16 / (Q : ℝ))
        (by linarith) (by positivity) htc7
      have e : (2 : ℝ) / (10 ^ 6 * k) = 1 / (10 ^ 6 * k) + 1 / (10 ^ 6 * k) := by ring
      rw [e]
      linarith)
    hta0 (by linarith) (by
      have : 0 ≤ T / (W * k) := by positivity
      linarith)
    (by
      rw [abs_neg, abs_of_pos hg0, add_sub_cancel_left]
      have hμ2 : 1 ≤ 10 ^ 6 * (k : ℝ) ^ 2 * famMovMu k ^ 2 := by
        have h1 : 1 ≤ 1000 * (k : ℝ) * famMovMu k := by
          have := mul_le_mul_of_nonneg_left hμlo (by positivity : (0 : ℝ) ≤ 1000 * k)
          have e : 1000 * (k : ℝ) * (1 / (1000 * k)) = 1 := by field_simp
          linarith
        nlinarith
      have h1 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / famMovMu k ^ 2
          ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2) := by
        rw [div_le_iff₀ (pow_pos hμ 2)]
        calc 4 * 2 ^ 2 * (16 / (Q : ℝ)) = 16 * (16 / (Q : ℝ)) * 1 := by ring
          _ ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2 * famMovMu k ^ 2) :=
              mul_le_mul_of_nonneg_left hμ2 (by positivity)
          _ = 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2) * famMovMu k ^ 2 := by ring
      have hn : ((famDevN k : ℕ) : ℝ) = 10 ^ 20 * (k : ℝ) ^ 3 := by
        unfold famDevN
        push_cast
        ring
      have h2 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / famMovMu k ^ 2
            * (3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
          ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2)
            * (3 * (10 ^ 20 * (k : ℝ) ^ 3 * (2 * Real.pi / L))) := by
        rw [hn]
        exact mul_le_mul h1 le_rfl (by positivity) (by positivity)
      have h3 := mul_le_mul hAhi h2 (by positivity) zero_le_one
      have h4 : (T - T / (D * k)) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hta0 (by linarith) 2
      have h5 := mul_le_mul (mul_le_mul_of_nonneg_left h3 hg0.le) h4 (sq_nonneg _)
        (by positivity)
      refine h5.trans ?_
      have h6 : 16 / (10 * (Q : ℝ)) * (1 * (16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2)
            * (3 * (10 ^ 20 * (k : ℝ) ^ 3 * (2 * Real.pi / L))))) * T ^ 2
          = 16 / 10 * 16 * 16 * 10 ^ 6 * 3 * 10 ^ 20 * (τ : ℝ) ^ 2
            * (2 * Real.pi / L * (k : ℝ) ^ 7) := by
        rw [hT]
        field_simp
      rw [h6]
      have h7 : 2 * Real.pi / L * (k : ℝ) ^ 7 ≤ 1 / 10 ^ 44 := by
        have : (k : ℝ) ^ 7 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hk1 (by norm_num)
        nlinarith
      have h8 : (τ : ℝ) ^ 2 ≤ 6144 ^ 2 := pow_le_pow_left₀ hτ0r.le hτr 2
      have h9 := mul_le_mul h8 h7 (by positivity) (by positivity)
      nlinarith)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => by
      have hd := abs_groupVelD_levels_sub_le hμ
        (by linarith : famMovMu k ≤ famMovMu k + 16 / (Q : ℝ)) 2 (dirMom k crossDir) i
      rw [abs_two, add_sub_cancel_left] at hd
      have hd' : |groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (dirMom k crossDir) i
          - groupVelD 2 (famMovMu k) (dirMom k crossDir) i| ≤ 4 / (10 ^ 9 * k) := by
        refine hd.trans ?_
        rw [div_le_iff₀ hμ]
        have : 4 / (10 ^ 9 * k) * famMovMu k = 4 * (famMovMu k / (10 ^ 9 * k)) := by ring
        linarith
      have hxs1 : 2 * Real.pi / (L : ℝ) * s ≤ 1 := by
        rw [hxs' s]
        have : s / ((Q : ℝ) * k) ≤ 7000 := by
          rw [div_le_iff₀ hQk]
          linarith
        nlinarith
      have hxs0 : 0 ≤ 2 * Real.pi / (L : ℝ) * s := mul_nonneg hx0.le hs0
      show Real.cos (Real.pi / (60000 * k) - Real.pi / (120000 * k))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (dirMom k
            crossDir) i * s
          - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (dirMom k crossDir) i * s)
      rw [← Real.cos_abs (2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ))
          (dirMom k crossDir) i * s - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (dirMom k
              crossDir) i * s)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by
        have : 0 ≤ Real.pi / (120000 * k) := by positivity
        have : Real.pi / (60000 * k) ≤ Real.pi / 60000 :=
          div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
        linarith) ?_
      rw [show 2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (dirMom k crossDir) i * s
            - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (dirMom k crossDir) i * s
          = 2 * Real.pi / L * s * (groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (dirMom k crossDir) i
            - groupVelD 2 (famMovMu k) (dirMom k crossDir) i) by ring, abs_mul, abs_of_nonneg hxs0]
      have h9 := mul_le_mul hxs1 hd' (abs_nonneg _) zero_le_one
      have h10 : (1 : ℝ) * (4 / (10 ^ 9 * k)) ≤ Real.pi / (60000 * k) - Real.pi / (120000 * k) := by
        have e : Real.pi / (60000 * k) - Real.pi / (120000 * k) = Real.pi / 120000 / k := by
          field_simp
          ring
        have e2 : (1 : ℝ) * (4 / (10 ^ 9 * k)) = 4 / 10 ^ 9 / k := by
          field_simp
        rw [e, e2]
        exact div_le_div_of_nonneg_right (by linarith) hk0.le
      linarith)
    (fun s hs0 hs => ⟨i₀, by
      have hy0 : 0 ≤ s / ((Q : ℝ) * k) := div_nonneg hs0 hQk.le
      have hy : s / ((Q : ℝ) * k) ≤ τ - τ / (D * k) := by
        rw [div_le_iff₀ hQk]
        have e : ((τ : ℝ) - τ / (D * k)) * (Q * k) = T - T / (D * k) := by
          rw [hT]
          ring
        linarith
      obtain ⟨h1, h2⟩ := fam_apart_bound hk1 (cross_rel_le hk j i₀) (hcv i₀) hτ0r hτr
        hci hD1r hap hy0 hy
      show Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i₀ * s
          - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (dirMom k crossDir) i₀ * s
            + 2 * Real.pi * ((famMovSite L Q k cv i₀).val : ℝ) / L))
        < Real.cos (Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)))
      rw [hsplit, hcosval, hrel s i₀, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (famMom k j) i₀ - groupVelD 2 (famMovMu k) (dirMom k crossDir) i₀
            - crossRelV j i₀) * (Real.pi / 32768 * (s / (Q * k)))
          + crossRelV j i₀ * (Real.pi / 32768 * (s / (Q * k) - τ)))]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) h2 h1⟩)
    (fun s hbs hs i => by
      have hy : |s / ((Q : ℝ) * k) - τ| ≤ τ / (W * k) := by
        have e : s / ((Q : ℝ) * k) - τ = (s - T) / (Q * k) := by
          rw [hT]
          field_simp
        have e2 : (τ : ℝ) / (W * k) * (Q * k) = T / (W * k) := by
          rw [hT]
          ring
        rw [e, abs_div, abs_of_pos hQk, div_le_iff₀ hQk, e2, abs_le]
        constructor <;> linarith
      have h1 := fam_near_bound hk1 (cross_rel_le hk j i) (hcv i) hτ0r hWr (hsn i) hy
      show Real.cos (Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k)))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
          - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (dirMom k crossDir) i * s
            + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L))
      rw [hsplit, hcosval, hrel s i, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (famMovMu k) (dirMom k crossDir) i
            - crossRelV j i) * (Real.pi / 32768 * (s / (Q * k)))
          + crossRelV j i * (Real.pi / 32768 * (s / (Q * k) - τ)))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hwπ' h1)
  refine ⟨_, _, hR, hRlo, hRhi, le_trans (by norm_num) hAl, hAu,
    fun t ht0 hta' => ?_, fun s t hs hst ht => ?_⟩
  · have h1 := hS t ht0 hta'
    rw [abs_neg, abs_of_pos hg0] at h1
    linarith
  · have h1 := hC s t hs hst ht
    rw [abs_neg, abs_of_pos hg0] at h1
    have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k))
          * (T + T / (W * k) - (T - T / (W * k)))
        = 128 / 10 ^ 7 * τ / (W * (k : ℝ)) := by
      rw [hT]
      field_simp
      ring
    have h2 : 128 / 10 ^ 7 * (τ : ℝ) / (W * (k : ℝ)) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

/-- **The run of one clock of the third group from any start**: the two carriers' ray turned by
the unitary `V`, the first pointer at `θ` and the gated pointer at `ψ`. -/
def crossClockRunFrom {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (m : Fin 4)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (V : Matrix.unitaryGroup (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × (((Fin 3 → ZMod L) × (Fin 2
        × Fin 2)) × Fin 2)) ℂ) (θ ψ : KTorus) (s : ℝ) :
    EchoSigma (a * (b + 1) + b) :=
  coincFlow e₁ e₂
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
      (famMovMu k + 16 / (Q : ℝ))) 0
    (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
      (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
      (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
      (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
    ((idxArenaEquiv (prodIdx e₁ e₂)
      (arenaKick V (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL m))
        (Projectivization.mk ℂ _
          (famDevice_ne_zero hk hQ hL (famMovMu_pos hk) (dirLo Q crossDir))))), θ), ψ)

set_option maxHeartbeats 3200000 in
/-- ★★★ **One clock of the third group, from a set of starts of non-zero measure.** Under the
hypotheses of `torus_cross_count` with `famMovB τ D W ≤ 13`: from the two carriers' ray turned
by any unitary within `1/(5 · 10⁶ k)` of the identity, the gated pointer within
`1/(2 · 10¹¹ k²)` of `(1/12, 0)` and the first pointer anywhere, at every reading time within
`T/(W k)` of `T = τ Q k` the gated pointer has a tick count whose product with the rest tick is
within `14 Q` of `(4/5) T`. -/
theorem torus_cross_count_open {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (m : Fin 4)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, crossRelV m l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7))
    (hB : famMovB τ D W ≤ 13) {θ ψ : KTorus}
    (hψ : NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) ψ)
    (V : Matrix.unitaryGroup (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × (((Fin 3 → ZMod L) × (Fin 2
        × Fin 2)) × Fin 2)) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (5 * 10 ^ 6 * (k : ℝ))) {t : ℝ}
    (ht : |t - (τ : ℝ) * Q * k| ≤ (τ : ℝ) * Q * k / (W * k)) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (crossClockRunFrom hk hQ hL m e₁ e₂ cv V θ ψ) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)| ≤ 14 * Q := by
  obtain ⟨η₁, x₁, hη₁, hx₁, hψ1, hψ2⟩ := hψ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hτ0r : (0 : ℝ) < τ := by exact_mod_cast hτ0
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hDWr : (D : ℝ) ≤ W := by exact_mod_cast hDW
  have hWr : (1000 : ℝ) ≤ W := by exact_mod_cast hW
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 16 / (10 * (Q : ℝ)) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  have hρ1000 : ρ ≤ 1 / 1000 := by
    rw [hρ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [← hρ] at hη₁ hx₁
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / (5 * 10 ^ 6 * (k : ℝ)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  rw [← hr] at hV
  have aψ := scaledTrainF_near (g := g) hψ2 (abs_of_pos hg0).le hx₁.le
  rw [hg] at aψ
  have hD := latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)
  have hDev := deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
    (famMovMu k + 16 / (Q : ℝ))
  have hP := compositeH_isHermitian hD hDev
  have hGh : (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
      (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
      (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
      (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))).IsHermitian :=
    gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
      have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
      simp [levelSwap, h1])
  have hGn := norm_levelGate_le_one (L := L) (Prod.fst)
    (famMovSite L Q k cv) (Real.pi / (20000 * k))
  obtain ⟨R, A, hR, hr1, hr2, hAl, hAu, hS, hC⟩ := torus_cross_history (τ := τ) (D := D)
    (W := W) hk hQ hL m cv hτ0 hτ hcv hsn i₀ hci hD1 hDW hW hap
  simp only [coincShift_eq_freeShift] at hS hC
  have hH' := idxCoupledH_isHermitian hP hGh
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) ψ.2
  -- the back-reaction
  have hE : ‖idxCoupledH (compositeH
        (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
        (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
          (famMovMu k + 16 / (Q : ℝ))))
        (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
          (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
          (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
          (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
        (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) ψ.2
      - compositeH
        (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
        (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
          (famMovMu k + 16 / (Q : ℝ)))‖ ≤ 16 / (10 * (Q : ℝ)) * ρ := by
    rw [idxCoupledH, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ 16 / (10 * (Q : ℝ)) * ρ * 1 :=
          mul_le_mul aψ.1 hGn (norm_nonneg _) (by positivity)
      _ = 16 / (10 * (Q : ℝ)) * ρ := mul_one _
  -- the times
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (τ : ℝ) * Q * k := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hWk : (1000 : ℝ) ≤ W * k := by nlinarith
  have hTW : T / (W * k) ≤ T / 1000 := div_le_div_of_nonneg_left hT0.le (by norm_num) hWk
  have hTle : T ≤ 6144 * (Q * k) := by
    rw [hT]
    have := mul_le_mul_of_nonneg_right hτr (by positivity : (0 : ℝ) ≤ Q * k)
    linarith [show (τ : ℝ) * Q * k = τ * (Q * k) by ring]
  have htc0 : 0 ≤ T + T / (W * k) := by positivity
  have htcU : T + T / (W * k) ≤ 6200 * (Q * k) := by
    have : (0 : ℝ) < Q * k := by positivity
    linarith
  -- the drift rate
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ,
      lam = ρ * (4 * g ^ 2 * (6200 * ((Q : ℝ) * k)) + 14 * g) + 4 * g * r := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hgU : g * (6200 * ((Q : ℝ) * k)) = 9920 * k := by
    rw [hg]
    field_simp
    ring
  have hρk2 : ρ * (k : ℝ) ^ 2 = 1 / (2 * 10 ^ 11) := by
    rw [hρ]
    field_simp
  have hρk : ρ * (k : ℝ) ≤ 1 / (2 * 10 ^ 11) := by
    have : ρ * (k : ℝ) ≤ ρ * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hρ0.le
    linarith
  have hrk : r * (k : ℝ) = 1 / (5 * 10 ^ 6) := by
    rw [hr]
    field_simp
  have hlamT : lam * (T + T / (W * k)) ≤ 1 / 50 := by
    have h1 : lam * (T + T / (W * k)) ≤ lam * (6200 * ((Q : ℝ) * k)) :=
      mul_le_mul_of_nonneg_left htcU hlam0
    have e : lam * (6200 * ((Q : ℝ) * k))
        = ρ * (4 * (g * (6200 * ((Q : ℝ) * k))) ^ 2 + 14 * (g * (6200 * ((Q : ℝ) * k))))
          + 4 * (g * (6200 * ((Q : ℝ) * k))) * r := by
      rw [hlam]
      ring
    have e2 : ρ * (4 * (9920 * (k : ℝ)) ^ 2 + 14 * (9920 * (k : ℝ))) + 4 * (9920 * (k : ℝ)) * r
        = 4 * 9920 ^ 2 * (ρ * (k : ℝ) ^ 2) + 14 * 9920 * (ρ * (k : ℝ))
          + 4 * 9920 * (r * (k : ℝ)) := by ring
    rw [e, hgU, e2, hρk2, hrk] at h1
    linarith
  have hz' := aψ.2.1
  have hzz := aψ.2.2
  have hlam' : 4 * |(scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift ψ.2|
        * ‖gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
          (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
          (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
          (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))‖
        * ((τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k))
        * ‖idxCoupledH (compositeH
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))))
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) ψ.2
        - compositeH
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ)))‖
      + 2 * |(scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift ψ.2
          - -(16 / (10 * (Q : ℝ)))|
        * ‖gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
          (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
          (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
          (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))‖
      + 4 * (16 / (10 * (Q : ℝ)))
        * ‖gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
          (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
          (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
          (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))‖ * ‖V.val - 1‖ ≤ lam := by
    rw [← hT, ← hg] at *
    have hG0 := norm_nonneg (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2)
        → Fin 3 → ZMod L)
      (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
      (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
      (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
    have s1 := mul_le_mul hz' hGn hG0 hg0.le
    have s2 := mul_le_mul s1 htcU htc0 (by positivity)
    have s3 := mul_le_mul s2 hE (norm_nonneg _) (by positivity)
    have s4 := mul_le_mul hzz hGn hG0 (by positivity)
    have s5 := mul_le_mul (mul_le_mul_of_nonneg_left hGn hg0.le) hV (norm_nonneg _)
      (by positivity)
    rw [hlam]
    nlinarith [s3, s4, s5]
  have hη : |η₁| ≤ 1 / 1000 := by linarith
  obtain ⟨N, hN, hb⟩ := family_pointer_robust_reading hP hH' _
    (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL m))
      (Projectivization.mk ℂ _
        (famDevice_ne_zero hk hQ hL (famMovMu_pos hk) (dirLo Q crossDir)))) V
    (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
    (γ := crossClockRunFrom hk hQ hL m e₁ e₂ cv V θ ψ) (θ := ψ)
    (Q := (Q : ℝ)) (k := (k : ℝ)) (τ := (τ : ℝ)) (D := (D : ℝ)) (W := (W : ℝ))
    (η := η₁) (ρ := 4 / 5) (R := R) (A := A) (lam := lam) (cB := 13)
    hQ0 hk1 hτ0r hD1r hDWr
    (fun t => coincFlow_fibre_snd e₁ e₂ hD hDev hGh trainF_periodic
      (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
      (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) _ θ ψ t)
    hψ1 hGn hR hr1 hr2 le_rfl hAl hAu hS hC hlam' hη (by rw [← hT]; exact hlamT)
    (by rw [sub_self, zero_mul, add_zero]; exact hB) ht
  exact ⟨N, hN, hb.trans (by norm_num)⟩

/-- **The set of starts of one run**: the two carriers' ray turned by a unitary within `r` of
the identity, the first pointer anywhere, the gated pointer within `ρ` of `(1/12, 0)`. -/
def crossStartSet {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (m : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (r ρ : ℝ) :
    Set (EchoSigma (a * (b + 1) + b)) :=
  {z | ∃ V : Matrix.unitaryGroup (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × (((Fin 3 → ZMod L) ×
      (Fin 2 × Fin 2)) × Fin 2)) ℂ, ‖V.val - 1‖ < r ∧ ∃ θ ψ : KTorus, NearStart ρ ψ
    ∧ z = ((idxArenaEquiv (prodIdx e₁ e₂)
      (arenaKick V (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL m))
        (Projectivization.mk ℂ _
          (famDevice_ne_zero hk hQ hL (famMovMu_pos hk) (dirLo Q crossDir))))), θ), ψ)}

/-- ★★ **The set of starts has non-zero measure in the run's arena**, for `μ_FS ⊗ vol²`. -/
theorem echoMuL_crossStartSet_pos {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (m : Fin 4)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    (p₀ : CPN (a * (b + 1) + b + 1)) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    0 < echoMuL p₀ (crossStartSet hk hQ hL m e₁ e₂ r ρ) := by
  have hsub : ((idxArenaEquiv (prodIdx e₁ e₂) '' turnedRays
        (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL m))
          (Projectivization.mk ℂ _
            (famDevice_ne_zero hk hQ hL (famMovMu_pos hk) (dirLo Q crossDir)))) r)
      ×ˢ (Set.univ : Set KTorus)) ×ˢ {ψ : KTorus | NearStart ρ ψ}
      ⊆ crossStartSet hk hQ hL m e₁ e₂ r ρ := by
    rintro ⟨⟨x, θ⟩, ψ⟩ ⟨⟨⟨y, ⟨V, hV, rfl⟩, rfl⟩, -⟩, hψ⟩
    exact ⟨V, hV, θ, ψ, hψ, rfl⟩
  have hpos : (volume : Measure KTorus).IsOpenPosMeasure := isOpenPosMeasure_volume_prod
  have hB : (volume : Measure KTorus) {ψ : KTorus | NearStart ρ ψ} ≠ 0 :=
    ((isOpen_nearStart ρ).measure_pos volume ⟨_, nearStart_start hρ⟩).ne'
  have hU : (volume : Measure KTorus) Set.univ ≠ 0 :=
    (isOpen_univ.measure_pos volume ⟨((((1 / 12 : ℝ) : CircleFibre)), 0), trivial⟩).ne'
  have hA := (fsMeasure_image_turnedRays_pos (prodIdx e₁ e₂) p₀
    (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL m))
      (Projectivization.mk ℂ _
        (famDevice_ne_zero hk hQ hL (famMovMu_pos hk) (dirLo Q crossDir)))) hr).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [echoMuL, Measure.prod_prod, kMuL, Measure.prod_prod]
  exact ENNReal.mul_pos (ENNReal.mul_pos hA hU).ne' hB

set_option maxHeartbeats 6400000 in
/-- ★★★ **The third group's ten runs, each from a set of starts of non-zero measure.** For
`k ≥ 1`, `Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k`: each of the ten runs from its two carriers' ray turned
by any unitary within `1/(5 · 10⁶ k)` of the identity, its gated pointer within
`1/(2 · 10¹¹ k²)` of `(1/12, 0)` and its first pointer anywhere, read in its window. There are
ten tick counts whose corrected readings are within `56 Q` of the group's five distances from
the first event, and of `4800 Q k` plus those distances from the second. -/
theorem torus_cross_family_charts_open {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {u₁ u₂ : Fin 4 → ℝ} {uE₁ uE₂ : ℝ}
    (hu₁ : ∀ m, |u₁ m - (3840 : ℕ) * (Q : ℝ) * k| ≤ (3840 : ℕ) * (Q : ℝ) * k / ((32000 : ℕ) * (k
        : ℝ)))
    (huE₁ : |uE₁ - (5120 : ℕ) * (Q : ℝ) * k| ≤ (5120 : ℕ) * (Q : ℝ) * k / ((32000 : ℕ) * (k : ℝ)))
    (hu₂ : ∀ m, |u₂ m - (4800 : ℕ) * (Q : ℝ) * k| ≤ (4800 : ℕ) * (Q : ℝ) * k / ((48000 : ℕ) * (k
        : ℝ)))
    (huE₂ : |uE₂ - (6080 : ℕ) * (Q : ℝ) * k| ≤ (6080 : ℕ) * (Q : ℝ) * k / ((24000 : ℕ) * (k : ℝ)))
    {θ₁ θ₂ ψ₁ ψ₂ : Fin 4 → KTorus} {θE₁ θE₂ ψE₁ ψE₂ : KTorus}
    (hψ₁ : ∀ m, NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) (ψ₁ m))
    (hψ₂ : ∀ m, NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) (ψ₂ m))
    (hψE₁ : NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) ψE₁)
    (hψE₂ : NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) ψE₂)
    (V₁ V₂ : Fin 4 → Matrix.unitaryGroup (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × (((Fin 3 → ZMod
        L) × (Fin 2 × Fin 2)) × Fin 2)) ℂ)
    (VE₁ VE₂ : Matrix.unitaryGroup (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × (((Fin 3 → ZMod L) ×
        (Fin 2 × Fin 2)) × Fin 2)) ℂ)
    (hV₁ : ∀ m, ‖(V₁ m).val - 1‖ ≤ 1 / (5 * 10 ^ 6 * (k : ℝ)))
    (hV₂ : ∀ m, ‖(V₂ m).val - 1‖ ≤ 1 / (5 * 10 ^ 6 * (k : ℝ)))
    (hVE₁ : ‖VE₁.val - 1‖ ≤ 1 / (5 * 10 ^ 6 * (k : ℝ)))
    (hVE₂ : ‖VE₂.val - 1‖ ≤ 1 / (5 * 10 ^ 6 * (k : ℝ))) :
    ∃ (C₁ C₂ : Fin 4 → ℕ) (CE₁ CE₂ : ℕ),
      (∀ m, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (crossClockRunFrom hk hQ hL m e₁ e₂ (fun l => 1024 * crossC m l) (V₁ m) (θ₁ m)
          (ψ₁ m)) (u₁ m) (C₁ m))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (crossClockRunFrom hk hQ hL 1 e₁ e₂ (![0, 8192, 0] : Fin 3 → ℤ) VE₁ θE₁ ψE₁) uE₁ CE₁
      ∧ (∀ m, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (crossClockRunFrom hk hQ hL m e₁ e₂ (fun l => 1280 * crossC m l) (V₂ m) (θ₂ m)
          (ψ₂ m)) (u₂ m) (C₂ m))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (crossClockRunFrom hk hQ hL 1 e₁ e₂ (![0, 9728, 0] : Fin 3 → ℤ) VE₂ θE₂ ψE₂) uE₂ CE₂
      ∧ FiveReadingsNear (crossReadingsFirst Q k C₁ CE₁) (movDists ((Q : ℝ) * k)) 0 (56 * Q)
      ∧ FiveReadingsNear (crossReadingsSecond Q k C₂ CE₂) (movDists ((Q : ℝ) * k))
          (4800 * ((Q : ℝ) * k)) (56 * Q) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hrec₁ : ∀ m l, crossRelV m l * ((3840 : ℕ) : ℝ) = (((1024 * crossC m l : ℤ)) : ℝ) := by
    intro m l
    fin_cases m <;> fin_cases l <;> norm_num [crossRelV, crossC, crossDir, isoDir]
  have hcl₁ : ∀ m l, |(((1024 * crossC m l : ℤ)) : ℝ)| ≤ 15360 := fun m l => by
    have := abs_crossC_le m l
    have h : |((crossC m l : ℤ) : ℝ)| ≤ 15 := by exact_mod_cast this
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
    linarith
  have hc5₁ : ∀ m, (5120 : ℝ) ≤ |(((1024 * crossC m (crossAx m) : ℤ)) : ℝ)| := fun m => by
    have := le_abs_crossC_crossAx m
    have h : (5 : ℝ) ≤ |((crossC m (crossAx m) : ℤ) : ℝ)| := by exact_mod_cast this
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
    linarith
  have hcount₁ := fun m => torus_cross_count_open (τ := 3840) (D := 1500) (W := 32000)
    hk hQ hL m e₁ e₂ (fun l => 1024 * crossC m l) (by norm_num) (by norm_num) (hrec₁ m)
    (fun l => by
      have := hcl₁ m l
      push_cast at this ⊢
      linarith)
    (crossAx m) ((hcl₁ m _).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have := hc5₁ m
      push_cast at this ⊢
      linarith)
    (by
      have := famMovB_reception
      push_cast
      exact this)
    (θ := θ₁ m) (hψ₁ m) (V₁ m) (hV₁ m)
    (by have := hu₁ m; push_cast at this ⊢; exact this)
  choose C₁ hC₁ using hcount₁
  have hE₁ : ∀ l, crossRelV 1 l * ((5120 : ℕ) : ℝ)
      = (((![0, 8192, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [crossRelV, crossDir, isoDir]
  obtain ⟨CE₁, hCE₁, hCE₁b⟩ := torus_cross_count_open (τ := 5120) (D := 2800) (W := 32000)
    hk hQ hL 1 e₁ e₂ (![0, 8192, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hE₁
    (fun l => by fin_cases l <;> norm_num)
    1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have := famMovB_fifth
      push_cast
      exact this)
    (θ := θE₁) hψE₁ VE₁ hVE₁
    (by have := huE₁; push_cast at this ⊢; exact this)
  have hrec₂ : ∀ m l, crossRelV m l * ((4800 : ℕ) : ℝ) = (((1280 * crossC m l : ℤ)) : ℝ) := by
    intro m l
    fin_cases m <;> fin_cases l <;> norm_num [crossRelV, crossC, crossDir, isoDir]
  have hcl₂ : ∀ m l, |(((1280 * crossC m l : ℤ)) : ℝ)| ≤ 19200 := fun m l => by
    have := abs_crossC_le m l
    have h : |((crossC m l : ℤ) : ℝ)| ≤ 15 := by exact_mod_cast this
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1280)]
    linarith
  have hc5₂ : ∀ m, (6400 : ℝ) ≤ |(((1280 * crossC m (crossAx m) : ℤ)) : ℝ)| := fun m => by
    have := le_abs_crossC_crossAx m
    have h : (5 : ℝ) ≤ |((crossC m (crossAx m) : ℤ) : ℝ)| := by exact_mod_cast this
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1280)]
    linarith
  have hcount₂ := fun m => torus_cross_count_open (τ := 4800) (D := 2000) (W := 48000)
    hk hQ hL m e₁ e₂ (fun l => 1280 * crossC m l) (by norm_num) (by norm_num) (hrec₂ m)
    (fun l => by
      have := hcl₂ m l
      push_cast at this ⊢
      linarith)
    (crossAx m) ((hcl₂ m _).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have := hc5₂ m
      push_cast at this ⊢
      linarith)
    (by
      have := famMovB_later_reception
      push_cast
      exact this)
    (θ := θ₂ m) (hψ₂ m) (V₂ m) (hV₂ m)
    (by have := hu₂ m; push_cast at this ⊢; exact this)
  choose C₂ hC₂ using hcount₂
  have hE₂ : ∀ l, crossRelV 1 l * ((6080 : ℕ) : ℝ)
      = (((![0, 9728, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [crossRelV, crossDir, isoDir]
  obtain ⟨CE₂, hCE₂, hCE₂b⟩ := torus_cross_count_open (τ := 6080) (D := 3300) (W := 24000)
    hk hQ hL 1 e₁ e₂ (![0, 9728, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hE₂
    (fun l => by fin_cases l <;> norm_num)
    1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have := famMovB_later_fifth
      push_cast
      exact this)
    (θ := θE₂) hψE₂ VE₂ hVE₂
    (by have := huE₂; push_cast at this ⊢; exact this)
  have hr₁ : ∀ (m : Fin 4) (c₀ : ℝ),
      |movReading ((Q : ℝ) * k) ((C₁ m : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
        - (16 / 5 * (((3840 : ℕ) : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))|
        ≤ 56 * Q := fun m c₀ => by
    have e : movReading ((Q : ℝ) * k) ((C₁ m : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
        - (16 / 5 * (((3840 : ℕ) : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))
        = 4 * ((C₁ m : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
          - 4 / 5 * (((3840 : ℕ) : ℝ) * Q * k)) := by
      unfold movReading
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [(hC₁ m).2]
  have hrE₁ : |movReading ((Q : ℝ) * k) ((CE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
      - (16 / 5 * (((5120 : ℕ) : ℝ) * Q * k) - 3 / 4 * 8 * (1024 * ((Q : ℝ) * k)))|
      ≤ 56 * Q := by
    have e : movReading ((Q : ℝ) * k) ((CE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
        - (16 / 5 * (((5120 : ℕ) : ℝ) * Q * k) - 3 / 4 * 8 * (1024 * ((Q : ℝ) * k)))
        = 4 * ((CE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
          - 4 / 5 * (((5120 : ℕ) : ℝ) * Q * k)) := by
      unfold movReading
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [hCE₁b]
  have hr₂ : ∀ (m : Fin 4) (c₀ : ℝ),
      |movReading ((Q : ℝ) * k) ((C₂ m : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
        - (16 / 5 * (((4800 : ℕ) : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))|
        ≤ 56 * Q := fun m c₀ => by
    have e : movReading ((Q : ℝ) * k) ((C₂ m : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
        - (16 / 5 * (((4800 : ℕ) : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))
        = 4 * ((C₂ m : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
          - 4 / 5 * (((4800 : ℕ) : ℝ) * Q * k)) := by
      unfold movReading
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [(hC₂ m).2]
  have hrE₂ : |movReading ((Q : ℝ) * k) ((CE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (23 / 4)
      - (16 / 5 * (((6080 : ℕ) : ℝ) * Q * k) - 3 / 4 * (23 / 4) * (1024 * ((Q : ℝ) * k)))|
      ≤ 56 * Q := by
    have e : movReading ((Q : ℝ) * k) ((CE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (23 / 4)
        - (16 / 5 * (((6080 : ℕ) : ℝ) * Q * k) - 3 / 4 * (23 / 4) * (1024 * ((Q : ℝ) * k)))
        = 4 * ((CE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
          - 4 / 5 * (((6080 : ℕ) : ℝ) * Q * k)) := by
      unfold movReading
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [hCE₂b]
  have hnear₁ : FiveReadingsNear
      ![movReading ((Q : ℝ) * k) ((C₁ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
        movReading ((Q : ℝ) * k) ((C₁ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((C₁ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((C₁ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
        movReading ((Q : ℝ) * k) ((CE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]
      (movDists ((Q : ℝ) * k)) 0 (56 * Q) := by
    intro i
    fin_cases i
    · exact (show |movReading ((Q : ℝ) * k) ((C₁ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6
          - 0 - 1024 * ((Q : ℝ) * k) * (15 / 2)| ≤ 56 * Q by
        convert hr₁ 1 6 using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₁ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 0 - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 56 * Q by
        convert hr₁ 0 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₁ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 0 - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 56 * Q by
        convert hr₁ 2 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₁ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1
          - 0 - 1024 * ((Q : ℝ) * k) * (45 / 4)| ≤ 56 * Q by
        convert hr₁ 3 1 using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((CE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
          - 0 - 1024 * ((Q : ℝ) * k) * 10| ≤ 56 * Q by
        convert hrE₁ using 2
        push_cast
        ring)
  have hnear₂ : FiveReadingsNear
      ![movReading ((Q : ℝ) * k) ((C₂ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (15 / 4),
        movReading ((Q : ℝ) * k) ((C₂ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-45 / 4),
        movReading ((Q : ℝ) * k) ((C₂ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-45 / 4),
        movReading ((Q : ℝ) * k) ((C₂ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-5 / 4),
        movReading ((Q : ℝ) * k) ((CE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (23 / 4)]
      (movDists ((Q : ℝ) * k)) (4800 * ((Q : ℝ) * k)) (56 * Q) := by
    intro i
    fin_cases i
    · exact (show |movReading ((Q : ℝ) * k) ((C₂ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (15 / 4)
          - 4800 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (15 / 2)| ≤ 56 * Q by
        convert hr₂ 1 (15 / 4) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₂ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-45 / 4)
          - 4800 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 56 * Q by
        convert hr₂ 0 (-45 / 4) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₂ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-45 / 4)
          - 4800 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 56 * Q by
        convert hr₂ 2 (-45 / 4) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₂ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-5 / 4)
          - 4800 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (45 / 4)| ≤ 56 * Q by
        convert hr₂ 3 (-5 / 4) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((CE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (23 / 4)
          - 4800 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * 10| ≤ 56 * Q by
        convert hrE₂ using 2
        push_cast
        ring)
  exact ⟨C₁, C₂, CE₁, CE₂, fun m => (hC₁ m).1, hCE₁, fun m => (hC₂ m).1, hCE₂, hnear₁, hnear₂⟩


end Runs

end CSD.RecordLayer

end
