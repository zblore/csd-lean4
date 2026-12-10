/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.CV.SchrodingerPacketD
public import CsdLean4.CV.DiracPacketLimitD

/-!
# A Schrödinger packet in its moving box: the bound as a number

**Category:** 3-Local (CV). BACKLOG #444, forty-first brick: the weight of a packet of the
comparison carrier (UD-350, UD-351) outside the box that moves with it, the counterpart of
`DiracPacketBoxD.lean`, `DiracPacketArcD.lean` and `DiracPacketLimitD.lean`. No new
assumption.

The box bound of `DiracPacketBoxD.lean` (`regionWeightD_compl_box_le`) holds for any vector;
here it is fed the Schrödinger packet's drift (`transPhaseD_schrDrift`). The internal spinor is
the same for every mode, so the overlaps are exact: for normalised amplitudes the starting
phase is the sum `P_i` of neighbouring products, with no alignment defect. For a flat packet
on a box of `N_i` momenta per axis whose angles are within `w_i` of `k₀_i`:

  `Σ_i (1/N_i + |t| (2π/L) 2|J| (w_i + 2π/L)) / (1 − γ_i)`.

* `schrMovedDir`, `norm_schrMovedDir`, ★ `re_schrMovedDir_transPhaseD_ge`;
* ★★ `regionWeightD_schrPacket_compl_box_le` — the weight outside a box moving at `2J sin k₀_i`;
* `schrMovedBox`, ★★ `regionWeightD_schrPacket_compl_movedBox_le`;
* `schrUnitAmp`, `schrTransWeight_unitAmp`, ★ `chainInnerD_schrPacketD_unitAmp` (the norm is
  `Σ b²`), ★ `re_transPhaseD_schrUnitAmp` (the starting phase is exactly `P_i`),
  `schrDriftError_unitAmp_le`;
* ★★ `regionWeightD_schrUnitPacket_compl_movedBox_le` —
  `Σ_i (1 − P_i + |t| P_i (2π/L) Sm_i) / (1 − γ_i)`;
* `schrStepErr_le_of_window`, `schrFlatTail`;
* ★★★ `regionWeightD_schrFlatPacket_compl_movedBox_le` — **a flat Schrödinger packet stays in
  the box that moves with it at `2J sin k₀_i`**, within `schrFlatTail`, for every internal
  energy.

## Exact scope

* **No alignment defect, no `μ > 0`.** The Dirac bound carries `(2π |J|/(L μ))²` and needs
  `μ > 0`; this one has neither, because the internal spinor does not change with momentum.
* **The box is centred at the direction `1`**, as in `DiracPacketLimitD.lean`.
* **No gate, count or record**; nothing is on the arena of UA-18. The clock's packet and its
  tick count, and a run of the route on this carrier, are owed.

References: `specs/BACKLOG.md` #444; `specs/unified-record-spacetime-plan.md` (UO-18, UD-350,
UD-351); `CV/SchrodingerPacketD.lean` (`transPhaseD_schrDrift`, `chainInnerD_schrPacketD_self`);
`CV/DiracPacketBoxD.lean` (`regionWeightD_compl_box_le`, `re_star_mul_ge_of_norm_sub_le`);
`CV/DiracPacketArcD.lean` (`arcBoxD`, `re_le_of_notMem_arcSideD`);
`CV/DiracPacketLimitD.lean` (`boxWindowD`, `flatAmpD`, `pairSumD`, `pairSumD_flatAmpD`).
-/

@[expose] public section

noncomputable section

open Complex Matrix

namespace CSD.CV

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
variable {L : ℕ} [NeZero L]

/-! ### The box that moves at `2J sin k₀_i` -/

/-- **The direction a Schrödinger packet's phase along `i` is carried to**: `u` turned by
`(2π/L) 2J sin k₀_i t`. -/
def schrMovedDir (L : ℕ) (J : ℝ) (k₀ : ι → ℝ) (i : ι) (u : ℂ) (t : ℝ) : ℂ :=
  exp (I * (((2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) : ℝ) : ℂ) * t)) * u

omit [Fintype ι] [DecidableEq ι] [NeZero L] in
theorem norm_schrMovedDir (J : ℝ) (k₀ : ι → ℝ) (i : ι) {u : ℂ} (hu : ‖u‖ = 1) (t : ℝ) :
    ‖schrMovedDir L J k₀ i u t‖ = 1 := by
  rw [schrMovedDir, norm_mul, hu, mul_one,
    show I * (((2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) : ℝ) : ℂ) * t)
      = ((2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) * t : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- ★ **The component of the phase along the moved direction drops by at most the drift.** -/
theorem re_schrMovedDir_transPhaseD_ge (J μ : ℝ) (v : S → ℂ) {W : Finset (ι → ℤ)} {i : ι}
    (hW : NoWrapD L W i) (c : (ι → ℤ) → ℂ) (k₀ : ι → ℝ) {u : ℂ} (hu : ‖u‖ = 1) (t : ℝ) :
    (star u * transPhaseD i (schrPacketD (L := L) J μ v W c 0)).re
        - |t| * schrDriftError (L := L) J v W c i k₀
      ≤ (star (schrMovedDir L J k₀ i u t)
          * transPhaseD i (schrPacketD (L := L) J μ v W c t)).re := by
  have he : ‖exp (I * (((2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) : ℝ) : ℂ) * t))‖ = 1 := by
    have := norm_schrMovedDir (L := L) J k₀ i (u := 1) (by simp) t
    rwa [schrMovedDir, mul_one] at this
  exact re_star_mul_ge_of_norm_sub_le he hu (transPhaseD_schrDrift (L := L) J μ v hW c k₀ t)

/-- ★★ **A Schrödinger packet's weight outside a box moving at `2J sin k₀_i`**: for sides `A i`
outside which the moved direction has `Re ≤ γ_i < 1`, at most
`Σ_i (⟨ψ₀, ψ₀⟩ − Re(ū_i T_i(0)) + |t| · schrDriftError_i) / (1 − γ_i)`. -/
theorem regionWeightD_schrPacket_compl_box_le (J μ : ℝ) (v : S → ℂ) {W : Finset (ι → ℤ)}
    (hW : ∀ i, NoWrapD L W i) (hD : DistinctD L W) (c : (ι → ℤ) → ℂ) (k₀ : ι → ℝ) (t : ℝ)
    {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) {A : ι → Finset (ZMod L)} {γ : ι → ℝ}
    (hγ : ∀ i, γ i < 1)
    (hA : ∀ i, ∀ k ∉ A i,
      (star (schrMovedDir L J k₀ i (u i) t) * (ZMod.toCircle k : ℂ)).re ≤ γ i) :
    regionWeightD (schrPacketD (L := L) J μ v W c t) (Fintype.piFinset A)ᶜ
      ≤ ∑ i, ((chainInnerD (schrPacketD (L := L) J μ v W c 0)
                  (schrPacketD (L := L) J μ v W c 0)).re
              - (star (u i) * transPhaseD i (schrPacketD (L := L) J μ v W c 0)).re
              + |t| * schrDriftError (L := L) J v W c i k₀) / (1 - γ i) := by
  have hN : chainInnerD (schrPacketD (L := L) J μ v W c t) (schrPacketD (L := L) J μ v W c t)
      = chainInnerD (schrPacketD (L := L) J μ v W c 0) (schrPacketD (L := L) J μ v W c 0) := by
    rw [chainInnerD_schrPacketD_self J μ v hD c t, chainInnerD_schrPacketD_self J μ v hD c 0]
  refine (regionWeightD_compl_box_le _ (fun i => norm_schrMovedDir J k₀ i (hu i) t) hγ
    hA).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [hN]
  have h := re_schrMovedDir_transPhaseD_ge (L := L) J μ v (hW i) c k₀ (hu i) t
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 (hγ i)).le

/-- **The box of arcs about the moved directions** of a Schrödinger packet. -/
def schrMovedBox (L : ℕ) [NeZero L] (J : ℝ) (k₀ : ι → ℝ) (u : ι → ℂ) (γ : ι → ℝ) (t : ℝ) :
    Finset (ι → ZMod L) :=
  arcBoxD (fun i => schrMovedDir L J k₀ i (u i) t) γ

/-- ★★ **A Schrödinger packet's weight outside the box that moves with it**, with no hypothesis
on the sides. -/
theorem regionWeightD_schrPacket_compl_movedBox_le (J μ : ℝ) (v : S → ℂ) {W : Finset (ι → ℤ)}
    (hW : ∀ i, NoWrapD L W i) (hD : DistinctD L W) (c : (ι → ℤ) → ℂ) (k₀ : ι → ℝ) (t : ℝ)
    {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) {γ : ι → ℝ} (hγ : ∀ i, γ i < 1) :
    regionWeightD (schrPacketD (L := L) J μ v W c t) (schrMovedBox L J k₀ u γ t)ᶜ
      ≤ ∑ i, ((chainInnerD (schrPacketD (L := L) J μ v W c 0)
                  (schrPacketD (L := L) J μ v W c 0)).re
              - (star (u i) * transPhaseD i (schrPacketD (L := L) J μ v W c 0)).re
              + |t| * schrDriftError (L := L) J v W c i k₀) / (1 - γ i) :=
  regionWeightD_schrPacket_compl_box_le J μ v hW hD c k₀ t hu hγ
    fun _ _ hk => re_le_of_notMem_arcSideD hk

/-! ### Normalised amplitudes -/

/-- **Normalised real amplitudes**: `b m / √(L^d)`. -/
def schrUnitAmp (L : ℕ) (b : (ι → ℤ) → ℝ) (m : ι → ℤ) : ℂ :=
  ((b m * (Real.sqrt ((L : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ)

/-- For a unit internal spinor, the pair weight of normalised amplitudes is `b(m + e_i) b(m)`. -/
theorem schrTransWeight_unitAmp {v : S → ℂ} (hn : ∑ a, star (v a) * v a = 1)
    (b : (ι → ℤ) → ℝ) (i : ι) (m : ι → ℤ) :
    schrTransWeight (L := L) v (schrUnitAmp L b) i m
      = ((b (m + Pi.single i 1) * b m : ℝ) : ℂ) := by
  have hP := ofReal_mul_inv_sqrt_mul_inv_sqrt (pow_card_pos (ι := ι) (L := L))
  push_cast at hP
  rw [schrTransWeight, hn, schrUnitAmp, schrUnitAmp, Complex.star_def, Complex.conj_ofReal]
  push_cast
  linear_combination ((b (m + Pi.single i 1) : ℂ) * (b m : ℂ)) * hP

/-- ★ **The norm of a packet with normalised amplitudes is `Σ_m b_m²`.** -/
theorem chainInnerD_schrPacketD_unitAmp (J μ : ℝ) {v : S → ℂ}
    (hn : ∑ a, star (v a) * v a = 1) {W : Finset (ι → ℤ)} (hD : DistinctD L W)
    (b : (ι → ℤ) → ℝ) (t : ℝ) :
    chainInnerD (schrPacketD (L := L) J μ v W (schrUnitAmp L b) t)
        (schrPacketD (L := L) J μ v W (schrUnitAmp L b) t)
      = ((∑ m ∈ W, b m ^ 2 : ℝ) : ℂ) := by
  have hP := ofReal_mul_inv_sqrt_mul_inv_sqrt (pow_card_pos (ι := ι) (L := L))
  push_cast at hP
  rw [chainInnerD_schrPacketD_self J μ v hD, hn, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [schrUnitAmp, Complex.star_def, Complex.conj_ofReal]
  push_cast
  linear_combination ((b m : ℂ) ^ 2) * hP

/-- ★ **The starting phase of a normalised packet is exactly `P_i`**, the sum of neighbouring
products along `i`. -/
theorem re_transPhaseD_schrUnitAmp (J μ : ℝ) {v : S → ℂ} (hn : ∑ a, star (v a) * v a = 1)
    {W : Finset (ι → ℤ)} {i : ι} (hW : NoWrapD L W i) (b : (ι → ℤ) → ℝ) :
    (transPhaseD i (schrPacketD (L := L) J μ v W (schrUnitAmp L b) 0)).re = pairSumD W b i := by
  rw [transPhaseD_schrPacketD J μ v hW]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    schrTransWeight_unitAmp hn, Complex.re_sum, Complex.ofReal_re]
  rfl

/-- **The drift error of a normalised packet**, for a window whose kinetic steps along `i` have
error at most `Sm`. -/
theorem schrDriftError_unitAmp_le (J : ℝ) {v : S → ℂ} (hn : ∑ a, star (v a) * v a = 1)
    {W : Finset (ι → ℤ)} {i : ι} {b : (ι → ℤ) → ℝ} (hb : ∀ m, 0 ≤ b m) (k₀ : ι → ℝ)
    {Sm : ℝ} (hS : ∀ m ∈ W, schrStepErr J (angleZD L m) k₀ i (2 * Real.pi / L) ≤ Sm) :
    schrDriftError (L := L) J v W (schrUnitAmp L b) i k₀
      ≤ pairSumD W b i * (2 * Real.pi / L * Sm) := by
  rw [schrDriftError, pairSumD, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  have hmW : m ∈ W := (Finset.mem_filter.1 hm).1
  rw [schrTransWeight_unitAmp hn, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hb _) (hb _))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hS m hmW) ?_)
    (mul_nonneg (hb _) (hb _))
  have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  positivity

/-- ★★ **A normalised Schrödinger packet in its moving box: the bound as a number.** For a unit
internal spinor, a window without wrap-around and with distinct momenta, amplitudes `b ≥ 0`
with `Σ b² = 1`, kinetic-step errors at most `Sm i` on the window and `γ i < 1`: at the time
`t` the weight outside the moving box is at most `Σ_i (1 − P_i + |t| P_i (2π/L) Sm_i)/(1 − γ_i)`. -/
theorem regionWeightD_schrUnitPacket_compl_movedBox_le (J μ : ℝ) {v : S → ℂ}
    (hn : ∑ a, star (v a) * v a = 1) {W : Finset (ι → ℤ)} (hW : ∀ i, NoWrapD L W i)
    (hD : DistinctD L W) {b : (ι → ℤ) → ℝ} (hb : ∀ m, 0 ≤ b m) (hb1 : ∑ m ∈ W, b m ^ 2 = 1)
    (k₀ : ι → ℝ) {Sm : ι → ℝ}
    (hS : ∀ i, ∀ m ∈ W, schrStepErr J (angleZD L m) k₀ i (2 * Real.pi / L) ≤ Sm i) (t : ℝ)
    {γ : ι → ℝ} (hγ : ∀ i, γ i < 1) :
    regionWeightD (schrPacketD (L := L) J μ v W (schrUnitAmp L b) t)
        (schrMovedBox L J k₀ (fun _ => 1) γ t)ᶜ
      ≤ ∑ i, (1 - pairSumD W b i + |t| * (pairSumD W b i * (2 * Real.pi / L * Sm i)))
          / (1 - γ i) := by
  refine (regionWeightD_schrPacket_compl_movedBox_le (L := L) J μ v hW hD (schrUnitAmp L b) k₀ t
    (u := fun _ => 1) (fun _ => norm_one) hγ).trans
    (Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (sub_pos.2 (hγ i)).le)
  have h1 := re_transPhaseD_schrUnitAmp (L := L) J μ hn (hW i) b
  have h2 := mul_le_mul_of_nonneg_left
    (schrDriftError_unitAmp_le (L := L) J hn hb k₀ (hS i) (W := W)) (abs_nonneg t)
  rw [chainInnerD_schrPacketD_unitAmp J μ hn hD, Complex.ofReal_re, hb1, star_one, one_mul, h1]
  linarith only [h2]

/-! ### A flat window -/

omit [Fintype ι] [DecidableEq ι] in
/-- The kinetic-step error on a window whose angles are within `w` of `k₀`. -/
theorem schrStepErr_le_of_window {J w h : ℝ} {k k₀ : ι → ℝ} {i : ι}
    (hk : |k i - k₀ i| ≤ w) : schrStepErr J k k₀ i h ≤ 2 * |J| * (w + h) := by
  unfold schrStepErr
  gcongr

/-- **The bound on a flat Schrödinger packet's weight outside its moving box**:
`Σ_i (1/N_i + |t| (2π/L) 2|J| (w_i + 2π/L)) / (1 − γ_i)`. -/
def schrFlatTail (L : ℕ) (J : ℝ) (N : ι → ℕ) (w γ : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (1 / (N i : ℝ) + |t| * (2 * Real.pi / L * (2 * |J| * (w i + 2 * Real.pi / L))))
    / (1 - γ i)

/-- ★★★ **A flat Schrödinger packet stays in the box that moves with it.** For a unit internal
spinor of any energy `μ`, the flat normalised packet on `N j` consecutive momenta per axis,
`0 < N j < L`, whose angles are within `w i ≥ 0` of `k₀ i` on each axis, and `γ i < 1`: at the
time `t` the weight outside the box of arcs about the directions `1` turned at `2J sin k₀_i` is
at most `schrFlatTail`. -/
theorem regionWeightD_schrFlatPacket_compl_movedBox_le (J μ : ℝ) {v : S → ℂ}
    (hn : ∑ a, star (v a) * v a = 1) (lo : ι → ℤ) {N : ι → ℕ} (hN : ∀ j, 0 < N j)
    (hNL : ∀ j, N j < L) (k₀ : ι → ℝ) {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw : ∀ i, ∀ m ∈ boxWindowD lo N, |angleZD L m i - k₀ i| ≤ w i) (t : ℝ)
    {γ : ι → ℝ} (hγ : ∀ i, γ i < 1) :
    regionWeightD (schrPacketD (L := L) J μ v (boxWindowD lo N)
        (schrUnitAmp L (flatAmpD lo N)) t) (schrMovedBox L J k₀ (fun _ => 1) γ t)ᶜ
      ≤ schrFlatTail L J N w γ t := by
  obtain ⟨hW, hD⟩ := noWrapD_distinctD_of_box (L := L) (W := boxWindowD lo N) (lo := lo)
    (fun m hm j => by
      have a := (Fintype.mem_piFinset.1 hm) j
      have b := hNL j
      simp only [Finset.mem_Ico] at a
      omega)
  refine (regionWeightD_schrUnitPacket_compl_movedBox_le (L := L) J μ hn hW hD
    (flatAmpD_nonneg lo N) (sum_flatAmpD_sq lo hN) k₀
    (fun i m hm => schrStepErr_le_of_window (hw i m hm)) t hγ).trans
    (Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (sub_pos.2 (hγ i)).le)
  have hNi : (0 : ℝ) < N i := by exact_mod_cast hN i
  have hx0 : 0 ≤ 1 / (N i : ℝ) := by positivity
  have hx1 : 1 / (N i : ℝ) ≤ 1 := by
    rw [div_le_one hNi]
    exact_mod_cast hN i
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hd : 0 ≤ |t| * (2 * Real.pi / L * (2 * |J| * (w i + 2 * Real.pi / L))) := by
    have := hw0 i
    positivity
  rw [pairSumD_flatAmpD lo hN]
  nlinarith only [hx0, hx1, hd, mul_nonneg hx0 hd]

end CSD.CV

end
