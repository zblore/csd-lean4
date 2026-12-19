/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusMovingFamily

/-!
# The moving clock with its momentum reversed: a second velocity with values

**Category:** 7-SigmaLayer (the record layer). BACKLOG #446 (towards #298; the cone route, a run
with values at a second velocity). No new assumption: the arena, the clock and the coupling are
those of UD-329 and UD-344.

The moving clock of `torus_family_moving_count` has its window of momenta about `κ/k` on the first
axis and moves at `12/5`, which is `3/5` of the lattice's speed. Here the window is about `−κ/k`.
The lattice energy is even in the momentum and the group velocity is odd, so the clock's rate is
unchanged and its velocity is `−12/5`.

* `backLo`, `backMom`, `latticeED_neg`, `groupVelD_neg`, `latticeED_backMom`,
  `groupVelD_backMom`, `backMom_eq_angle`;
* ★ `backRate_mem` — **the rate is between `4/5` and `4/5 + 10⁻⁶/k` of the rest rate**, as for the
  forward clock;
* `backRelV`, ★ `back_rel_le` — the messenger `j` gains on the returning clock at
  `4 n̂_j/3 + (12/5, 0, 0)` within `151/(10⁷ k)`;
* `backDevice_ne_zero`;
* ★★★ `torus_family_back_count` — **one returning clock of the family: its count times the rest
  tick is within `Q · famMovB τ D W` of `(4/5) τ Q k`.**

## Exact scope

* **One run, one clock, one messenger**, as `torus_family_moving_count`; the proof is that
  theorem's with the window of momenta reflected. The velocity is along the first axis, reversed.
* **The reading is of `t_a`**; flow times (UA-7); the start is supplied from the lattice's speeds.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #446, #444;
`specs/unified-record-spacetime-plan.md` (UD-328, UD-329, UD-344);
`RecordLayer/UnifiedTorusMovingFamily.lean` (`torus_family_moving_count`, `famMovRate_mem`,
`fam_near_bound`, `fam_apart_bound`); `RecordLayer/UnifiedTorusMovingClock.lean`
(`torus_moving_clock_reading`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The reflected momentum -/

/-- The lower corner of the returning clock's window of momenta. -/
def backLo (Q : ℕ) : Fin 3 → ℤ := fun l => -fastLo Q 0 l

/-- The returning clock's momentum: `−κ/k` on the first axis. -/
def backMom (k : ℕ) : Fin 3 → ℝ := fun l => -famMom k 0 l

/-- The lattice energy is even in the momentum. -/
theorem latticeED_neg {ι : Type*} [Fintype ι] (J μ : ℝ) (k : ι → ℝ) :
    latticeED J μ (fun l => -k l) = latticeED J μ k := by
  unfold latticeED sNorm sinS
  simp only [Real.sin_neg, mul_neg, neg_sq]

/-- The group velocity is odd in the momentum. -/
theorem groupVelD_neg {ι : Type*} [Fintype ι] (J μ : ℝ) (k : ι → ℝ) (i : ι) :
    groupVelD J μ (fun l => -k l) i = -groupVelD J μ k i := by
  unfold groupVelD
  rw [latticeED_neg]
  simp only [sinS, Real.sin_neg, Real.cos_neg]
  ring

theorem latticeED_backMom (k : ℕ) (μ : ℝ) :
    latticeED 2 μ (backMom k) = latticeED 2 μ (famMom k 0) := latticeED_neg 2 μ _

theorem groupVelD_backMom (k : ℕ) (μ : ℝ) (i : Fin 3) :
    groupVelD 2 μ (backMom k) i = -groupVelD 2 μ (famMom k 0) i := groupVelD_neg 2 μ _ i

theorem backMom_eq_angle {L Q k : ℕ} (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hL : L = 65536 * Q * k)
    (l : Fin 3) : backMom k l = 2 * Real.pi * ((backLo Q l : ℤ) : ℝ) / L := by
  unfold backMom backLo
  rw [famMom_eq_angle hk hQ hL 0 l]
  push_cast
  ring

/-- ★ **The returning clock's rate** is the forward clock's. -/
theorem backRate_mem {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ famMovMu k / (10 ^ 9 * k)) :
    4 / 5 * Δ ≤ latticeED 2 (famMovMu k + Δ) (backMom k) - latticeED 2 (famMovMu k) (backMom k)
      ∧ latticeED 2 (famMovMu k + Δ) (backMom k) - latticeED 2 (famMovMu k) (backMom k)
        ≤ (4 / 5 + 1 / (10 ^ 6 * k)) * Δ := by
  rw [latticeED_backMom, latticeED_backMom]
  exact famMovRate_mem hk hΔ0 hΔ

/-- The ideal velocity at which the messenger `j` gains on the returning clock:
`4 n̂_j/3 + (12/5, 0, 0)`. -/
def backRelV (j : Fin 4) (i : Fin 3) : ℝ := (20 * (isoDir j i : ℝ) + if i = 0 then 36 else 0) / 15

/-- ★ **The messenger `j` gains on the returning clock at `backRelV j`** within
`151/(10⁷ k)`. -/
theorem back_rel_le {k : ℕ} (hk : 1 ≤ k) (j : Fin 4) (i : Fin 3) :
    |groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (famMovMu k) (backMom k) i
      - backRelV j i| ≤ 151 / (10 ^ 7 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hm := abs_le.1 (abs_groupVelD_fam_sub_le hk j i)
  have hn3 := isoDir_cast_le j i
  have hn0 : (0 : ℝ) ≤ isoDir j i := Nat.cast_nonneg _
  have hq : 148 / 10 ^ 7 / (k : ℝ) ^ 2 ≤ 148 / (10 ^ 7 * k) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hq0 : 0 ≤ 148 / 10 ^ 7 / (k : ℝ) ^ 2 := by positivity
  have hmn : (isoDir j i : ℝ) / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) ≤ 148 / (10 ^ 7 * k) :=
    (mul_le_of_le_one_left hq0 (by linarith)).trans hq
  rw [groupVelD_backMom]
  by_cases hi : i = 0
  · subst hi
    have hu := abs_le.1 (abs_groupVelD_famMov_sub_le hk)
    have hq3 : 3 / (10 ^ 7 * (k : ℝ) ^ 2) ≤ 3 / (10 ^ 7 * k) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have ec : backRelV j 0 = 4 * (isoDir j 0 : ℝ) / 3 + 12 / 5 := by
      rw [backRelV, ite_eq_left rfl]
      ring
    have e151 : (151 : ℝ) / (10 ^ 7 * k) = 148 / (10 ^ 7 * k) + 3 / (10 ^ 7 * k) := by ring
    rw [ec, abs_le, e151]
    constructor <;> linarith [hm.1, hm.2, hu.1, hu.2]
  · have ec : backRelV j i = 4 * (isoDir j i : ℝ) / 3 := by
      rw [backRelV, ite_eq_right hi]
      ring
    have h151 : (148 : ℝ) / (10 ^ 7 * k) ≤ 151 / (10 ^ 7 * k) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    rw [ec, groupVelD_famMom_zero_of_ne k _ _ hi, abs_le]
    constructor <;> linarith [hm.1, hm.2]

/-! ### One returning clock of the family -/

section Count

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- The returning clock's packet is not zero. -/
theorem backDevice_ne_zero {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) :
    (WithLp.toLp 2 (devicePacketD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ))
      chartSpinor (boxWindowD (backLo Q) (fun _ : Fin 3 => famDevN k))
      (flatDeviceAmpD L 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)) (backLo Q)
        (fun _ : Fin 3 => famDevN k)) 0) :
        EuclideanSpace ℂ (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2)) ≠ 0 :=
  flatDevicePacketD_ne_zero cliffordThree chartSpinor_fixed star_chartSpinor_dotProduct
    (famMovMu_pos hk) (add_pos_of_pos_of_nonneg (famMovMu_pos hk) (by positivity)) _
    (fun _ => by unfold famDevN; positivity) (fun _ => famDevN_lt hk hQ hL) 0

set_option maxHeartbeats 4000000 in
/-- ★★ **One returning clock of the family.** As `torus_family_moving_count`, with the clock's
window of momenta about `−κ/k` on the first axis, so that it moves at `−12/5`: the lattice
`L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`; the messenger `j` of the family; the clock started at `Q k · c`
where `backRelV j · τ = c`, so the messenger meets it at `T = τ Q k`. At every reading time
within `T/(W k)` of `T` the pointer has a tick count `N` whose product with the rest tick
`2π/(16/Q)` is within `Q · famMovB τ D W` of `(4/5) T`. -/
theorem torus_family_back_count {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, backRelV j l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k)) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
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
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (backDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)|
          ≤ Q * famMovB τ D W := by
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
  obtain ⟨hRlo, hRhi⟩ := backRate_mem hk hΔ0 hΔ
  have hR : 0 < latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (backMom k)
      - latticeED 2 (famMovMu k) (backMom k) := by linarith
  have hd6 : 1 / (10 ^ 6 * (k : ℝ)) ≤ 1 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hR81 : latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (backMom k)
      - latticeED 2 (famMovMu k) (backMom k) ≤ 81 / 100 * (16 / (Q : ℝ)) := by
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
  have hwd := abs_angleZD_window_le (L := L) (backLo Q) (backMom k)
    (fun l => backMom_eq_angle hk hQ1 hL l) (famDevN k)
  -- the alignment
  obtain ⟨hAlo, hAhi⟩ := flatAlignD_mem (L := L) cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) hμ
    (by linarith : famMovMu k ≤ famMovMu k + 16 / (Q : ℝ))
    (backLo Q) (Nw := fun _ : Fin 3 => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
  have hA99 : 99 / 100 ≤ flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (famMovMu k)
      (famMovMu k + 16 / (Q : ℝ)) chartSpinor (backLo Q) (fun _ : Fin 3 => famDevN k) := by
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
        - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (backMom k) i * s
        - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
      = (groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (famMovMu k) (backMom k) i
            - backRelV j i) * (Real.pi / 32768 * (s / (Q * k)))
        + backRelV j i * (Real.pi / 32768 * (s / (Q * k) - τ)) := fun s i => by
    have e1a : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = Real.pi / 32768 * (cv i : ℝ) := by
      rw [hLr]
      push_cast
      field_simp
      ring
    have e1 : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = backRelV j i * (Real.pi / 32768 * τ) := by
      rw [e1a, ← hcv i]
      ring
    rw [e1]
    linear_combination (groupVelD 2 (famMu k) (famMom k j) i
      - groupVelD 2 (famMovMu k) (backMom k) i) * hxs' s
  have hsplit : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (backMom k) i * s
          + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
      = 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (backMom k) i * s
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
        (famMovMu k + 16 / (Q : ℝ)) chartSpinor (backLo Q) (fun _ : Fin 3 => famDevN k)
      / (latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (backMom k)
        - latticeED 2 (famMovMu k) (backMom k)) := by
    rw [le_div_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_left hA99 hΔ0.le
    nlinarith
  have hAu : -2 * -(16 / (10 * (Q : ℝ)))
      * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (famMovMu k)
        (famMovMu k + 16 / (Q : ℝ)) chartSpinor (backLo Q) (fun _ : Fin 3 => famDevN k)
      / (latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (backMom k)
        - latticeED 2 (famMovMu k) (backMom k)) ≤ 1 / 4 := by
    rw [div_le_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_left hAhi hΔ0.le
    nlinarith
  obtain ⟨N, hN, hb⟩ := torus_moving_clock_reading e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := famMu k) (famMu_pos hk) (Jd := 2)
    (μ₀ := famMovMu k) (μ₁ := famMovMu k + 16 / (Q : ℝ)) hμ (by linarith) (G₁ := 0)
    Matrix.isHermitian_zero
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (fastLo Q j) (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL)
    (famMom k j) (wk := fun _ => ((famN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (famPacket_ne_zero hk hQ hL j)
    (backLo Q) (Nd := fun _ => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
    (backMom k) (wd := fun _ => ((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwd
    (wsum := 3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
    (fun m hm => by
      rw [Fin.sum_univ_three]
      linarith [hwd m hm 0, hwd m hm 1, hwd m hm 2])
    (famMovSite L Q k cv) hR
    (θ := arrivalFibre) (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (w := fun _ => Real.pi / (20000 * k)) (δ' := fun _ => Real.pi / (60000 * k))
    (δd := fun _ => Real.pi / (120000 * k))
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) (backMom k) i * s)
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
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0, add_sub_cancel_left]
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
        (by linarith : famMovMu k ≤ famMovMu k + 16 / (Q : ℝ)) 2 (backMom k) i
      rw [abs_two, add_sub_cancel_left] at hd
      have hd' : |groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (backMom k) i
          - groupVelD 2 (famMovMu k) (backMom k) i| ≤ 4 / (10 ^ 9 * k) := by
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
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (backMom k) i * s
          - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (backMom k) i * s)
      rw [← Real.cos_abs (2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ))
          (backMom k) i * s - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (backMom k) i * s)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by
        have : 0 ≤ Real.pi / (120000 * k) := by positivity
        have : Real.pi / (60000 * k) ≤ Real.pi / 60000 :=
          div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
        linarith) ?_
      rw [show 2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (backMom k) i * s
            - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (backMom k) i * s
          = 2 * Real.pi / L * s * (groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (backMom k) i
            - groupVelD 2 (famMovMu k) (backMom k) i) by ring, abs_mul, abs_of_nonneg hxs0]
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
      obtain ⟨h1, h2⟩ := fam_apart_bound hk1 (back_rel_le hk j i₀) (hcv i₀) hτ0r hτr
        hci hD1r hap hy0 hy
      show Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i₀ * s
          - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (backMom k) i₀ * s
            + 2 * Real.pi * ((famMovSite L Q k cv i₀).val : ℝ) / L))
        < Real.cos (Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)))
      rw [hsplit, hcosval, hrel s i₀, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (famMom k j) i₀ - groupVelD 2 (famMovMu k) (backMom k) i₀
            - backRelV j i₀) * (Real.pi / 32768 * (s / (Q * k)))
          + backRelV j i₀ * (Real.pi / 32768 * (s / (Q * k) - τ)))]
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
      have h1 := fam_near_bound hk1 (back_rel_le hk j i) (hcv i) hτ0r hWr (hsn i) hy
      show Real.cos (Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k)))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
          - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (backMom k) i * s
            + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L))
      rw [hsplit, hcosval, hrel s i, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (famMovMu k) (backMom k) i
            - backRelV j i) * (Real.pi / 32768 * (s / (Q * k)))
          + backRelV j i * (Real.pi / 32768 * (s / (Q * k) - τ)))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hwπ' h1)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k))
            * (T + T / (W * k) - (T - T / (W * k)))
          = 128 / 10 ^ 7 * τ / (W * (k : ℝ)) := by
        rw [hT]
        field_simp
        ring
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith)
    t ht1 ht2
  refine ⟨N, hN, ?_⟩
  rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0] at hb
  -- from the swing count to the reading
  set R := latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (backMom k)
    - latticeED 2 (famMovMu k) (backMom k) with hRdef
  set ta := T - T / (D * k) with hta
  have hTDe : T / (D * k) = τ * Q / D := by
    rw [hT]
    field_simp
  have hT6 : T / (10 ^ 6 * k) = τ * Q / 10 ^ 6 := by
    rw [hT]
    field_simp
  have hr1 : 4 / 5 ≤ R / (16 / (Q : ℝ)) := by rw [le_div_iff₀ hΔ0]; linarith
  have hr2 : R / (16 / (Q : ℝ)) ≤ 4 / 5 + 1 / (10 ^ 6 * k) := by
    rw [div_le_iff₀ hΔ0]; linarith
  have k1 : |((N : ℝ) * (2 * Real.pi) - R * ta) / (16 / (Q : ℝ))|
      ≤ 2 * Real.pi * (6 * (16 / (10 * (Q : ℝ))) * (T - T / (W * k) - ta) + 7 / 2)
        / (16 / (Q : ℝ)) := by
    rw [abs_div, abs_of_pos hΔ0]
    exact div_le_div_of_nonneg_right hb hΔ0.le
  have hB1 : 2 * Real.pi * (6 * (16 / (10 * (Q : ℝ))) * (T - T / (W * k) - ta) + 7 / 2)
        / (16 / (Q : ℝ))
      = Q * (2 * Real.pi * (6 * (16 / 10) * τ * (1 / D - 1 / W) + 7 / 2) / 16) := by
    rw [hta, hT]
    field_simp
    ring
  have p1 := mul_le_mul_of_nonneg_right hr1 hta0
  have p2 := mul_le_mul_of_nonneg_right hr2 hta0
  rw [add_mul] at p2
  have p3 : 1 / (10 ^ 6 * (k : ℝ)) * ta ≤ 1 / (10 ^ 6 * k) * T :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have p4 : 1 / (10 ^ 6 * (k : ℝ)) * T = τ * Q / 10 ^ 6 := by
    rw [← hT6]
    ring
  have k2 : |R / (16 / (Q : ℝ)) * ta - 4 / 5 * T| ≤ 4 / 5 * (τ * Q / D) + τ * Q / 10 ^ 6 := by
    have e : T - ta = τ * Q / D := by rw [hta, hTDe]; ring
    rw [abs_le]
    constructor <;> linarith
  have eX : (N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * T
      = ((N : ℝ) * (2 * Real.pi) - R * ta) / (16 / (Q : ℝ))
        + (R / (16 / (Q : ℝ)) * ta - 4 / 5 * T) := by
    field_simp
    ring
  rw [eX]
  refine (abs_add_le _ _).trans ?_
  have eB : (Q : ℝ) * famMovB τ D W
      = Q * (2 * Real.pi * (6 * (16 / 10) * τ * (1 / D - 1 / W) + 7 / 2) / 16)
        + (4 / 5 * (τ * Q / D) + τ * Q / 10 ^ 6) := by
    unfold famMovB
    field_simp
    ring
  rw [eB, ← hB1]
  linarith

end Count

end CSD.RecordLayer
