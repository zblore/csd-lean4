/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.CV.SchrodingerLatticeD
public import CsdLean4.CV.DiracPacketD

/-!
# Packets of the lattice Schrödinger carrier

**Category:** 3-Local (CV). BACKLOG #444, fortieth brick: packets on the comparison carrier of
UO-18's dispersion comparison (UD-350), the counterpart of `CV/DiracPacketD.lean` for the Dirac
field. No new assumption.

A packet carries one internal eigenvector `u` (`M u = μ u`) on a finite window of integer
momenta, each mode advancing by its phase `e^{−i(ε(m) + μ) t}`. Its place along an axis is read
by the translation phase of `DiracPacketD.lean`, `T_i = ⟨ψ, e^{2πi x̂_i/L} ψ⟩`.

* `latticeAngle_intCast_cos`, `schrEk`, `schrE_castZ` — the kinetic energy at integer momenta,
  `ε(m) = Σ_i 2J (1 − cos(2π m_i/L))`;
* `schrPacketD`, ★★ `hasDerivAt_schrPacketD` — **the packet solves Schrödinger's equation**;
* `schrTransWeight`, ★★ `transPhaseD_schrPacketD` — **the translation phase along an axis,
  exactly**: a sum over neighbouring pairs of the window, each turning at the kinetic step
  `ε(m + e_i) − ε(m)`; **the internal energy `μ` cancels**;
* ★ `chainInnerD_schrPacketD_self` — the packet's norm does not change;
* `schrStepErr`, ★★ `abs_schrEk_step_sub_le` — the kinetic step along an axis is the step times
  `2J sin k₀_i`, within the step times `2|J| (|k_i − k₀_i| + h)`;
* `schrDriftError`, ★★★ `transPhaseD_schrDrift` — **the packet moves at `2J sin k₀_i` along each
  axis**, within `|t|` times the drift error, **for every internal energy, with no condition on
  it**; ★★ `norm_transPhaseD_schr_ge` — it stays localised.

## Exact scope

* **Translation phases, as `DiracPacketD.lean`.** The weight outside a box, flat windows, tails
  and the clock's packet are not here.
* **The velocity does not depend on the internal level.** Both levels of a clock built on this
  carrier drift at the same `2J sin k₀_i` (the Dirac packet's velocity depends on its rest
  energy). The drift needs no `μ > 0`, unlike `transPhaseD_drift`.
* **No record is read**, and nothing is on the arena of UA-18.

References: `specs/BACKLOG.md` #444; `specs/unified-record-spacetime-plan.md` (UO-18, UD-350);
`CV/SchrodingerLatticeD.lean` (`latticeSchrHam`, `latticeSchrHam_mulVec_spinorWave_of_eigen`);
`CV/DiracPacketD.lean` (`transPhaseD`, `transMulD_spinorWave`, `chainInnerD_spinorWave`,
`NoWrapD`, `DistinctD`, `transPhaseD_drift`); `CV/DiracPacket.lean` (`norm_sum_phase_sub_le`,
`latticeAngle_intCast_sin`).
-/

@[expose] public section

noncomputable section

open Complex Matrix

namespace CSD.CV

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
variable {L : ℕ} [NeZero L]

/-! ### The kinetic energy at integer momenta -/

theorem latticeAngle_intCast_cos (m : ℤ) :
    Real.cos (latticeAngle (m : ZMod L)) = Real.cos (angleZ L m) := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hv : (((m : ZMod L).val : ℤ) : ℝ) = (m : ℝ) - ((m / L : ℤ) : ℝ) * L := by
    rw [ZMod.val_intCast]
    have := Int.emod_def m L
    rw [this]
    push_cast
    ring
  rw [latticeAngle, angleZ, show (2 * Real.pi * ((m : ZMod L).val : ℝ) / L)
      = 2 * Real.pi * m / L - ((m / L : ℤ) : ℝ) * (2 * Real.pi) by
    rw [show (((m : ZMod L).val : ℕ) : ℝ) = (((m : ZMod L).val : ℤ) : ℝ) by push_cast; rfl, hv]
    field_simp, Real.cos_sub_int_mul_two_pi]

/-- **The kinetic energy at the angles `k`**: `Σ_i 2J (1 − cos k_i)`. -/
def schrEk (J : ℝ) (k : ι → ℝ) : ℝ := ∑ i, 2 * J * (1 - Real.cos (k i))

omit [DecidableEq ι] in
theorem schrE_castZ (J : ℝ) (m : ι → ℤ) :
    schrE J (castZ L m) = schrEk J (angleZD L m) := by
  simp only [schrE, schrEk, castZ, angleZD, latticeAngle_intCast_cos]

/-! ### The packet -/

/-- **A packet of the lattice Schrödinger carrier**: the internal spinor `u` of energy `μ` on a
finite window `W` of integer momenta, amplitudes `c m`, each mode advancing by its phase. -/
def schrPacketD (J μ : ℝ) (u : S → ℂ) (W : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (t : ℝ) :
    (ι → ZMod L) × S → ℂ :=
  ∑ m ∈ W, (c m * exp (-(I * (schrEk J (angleZD L m) + μ : ℝ)) * t))
    • spinorWave (castZ L m) u

/-- ★★ **The packet solves Schrödinger's equation** `i ψ' = H ψ`, for an internal eigenvector
`M u = μ u`. -/
theorem hasDerivAt_schrPacketD (J : ℝ) {M : Matrix S S ℂ} {u : S → ℂ} {μ : ℝ}
    (hu : M *ᵥ u = (μ : ℂ) • u) (W : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (t : ℝ) :
    HasDerivAt (schrPacketD (L := L) J μ u W c)
      ((-I) • (latticeSchrHam J M *ᵥ schrPacketD (L := L) J μ u W c t)) t := by
  unfold schrPacketD
  rw [Matrix.mulVec_sum, Finset.smul_sum]
  refine HasDerivAt.fun_sum fun m _ => ?_
  set E : ℂ := ((schrEk J (angleZD L m) + μ : ℝ) : ℂ) with hE
  have h1 : HasDerivAt (fun t : ℝ => -(I * E) * (t : ℂ)) (-(I * E)) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(I * E))
  have h2 := ((h1.cexp).const_mul (c m)).smul_const (spinorWave (castZ L m) u)
  convert h2 using 1
  rw [Matrix.mulVec_smul, latticeSchrHam_mulVec_spinorWave_of_eigen J hu, schrE_castZ,
    smul_smul, smul_smul]
  congr 1
  rw [← hE]
  ring

/-- The weight of the pair `(m, m + e_i)` in the translation phase of the axis `i`. -/
def schrTransWeight (u : S → ℂ) (c : (ι → ℤ) → ℂ) (i : ι) (m : ι → ℤ) : ℂ :=
  (L : ℂ) ^ Fintype.card ι * star (c (m + Pi.single i 1)) * c m * ∑ b, star (u b) * u b

omit [DecidableEq S] in
/-- ★★ **The translation phase of a packet along the axis `i`, exactly**: a sum over the pairs
of the window that are neighbours along `i`, each turning at the kinetic step
`ε(m + e_i) − ε(m)`. The internal energy `μ` does not appear. -/
theorem transPhaseD_schrPacketD (J μ : ℝ) (u : S → ℂ) {W : Finset (ι → ℤ)} {i : ι}
    (hW : NoWrapD L W i) (c : (ι → ℤ) → ℂ) (t : ℝ) :
    transPhaseD i (schrPacketD (L := L) J μ u W c t)
      = ∑ m ∈ W.filter (fun m => m + Pi.single i 1 ∈ W), schrTransWeight (L := L) u c i m
          * exp (I * (((schrEk J (angleZD L (m + Pi.single i 1))
              - schrEk J (angleZD L m) : ℝ) : ℂ) * t)) := by
  unfold transPhaseD schrPacketD
  rw [transMulD_sum, chainInnerD_sum_left]
  simp only [chainInnerD_sum_right, transMulD_spinorWave, chainInnerD_spinorWave]
  set d : (ι → ℤ) → ℂ := fun m => c m * exp (-(I * (schrEk J (angleZD L m) + μ : ℝ)) * t)
    with hd
  calc ∑ m' ∈ W, star (d m') * ∑ m ∈ W, d m
          * ((if castZ L m' = castZ L m + Pi.single i 1 then (L : ℂ) ^ Fintype.card ι else 0)
            * ∑ b, star (u b) * u b)
      = ∑ m' ∈ W, ∑ m ∈ W, if m' = m + Pi.single i 1 then star (d m') * (d m
            * ((L : ℂ) ^ Fintype.card ι * ∑ b, star (u b) * u b)) else 0 := by
        refine Finset.sum_congr rfl fun m' hm' => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        by_cases h : m' = m + Pi.single i 1
        · rw [ite_eq_left ((hW m hm m' hm').2 h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h ((hW m hm m' hm').1 h')), ite_eq_right h, zero_mul,
            mul_zero, mul_zero]
    _ = ∑ m ∈ W, if m + Pi.single i 1 ∈ W then star (d (m + Pi.single i 1)) * (d m
            * ((L : ℂ) ^ Fintype.card ι * ∑ b, star (u b) * u b)) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_ite_eq']
    _ = _ := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [hd]
        rw [star_mul', star_exp_neg_I_mul, schrTransWeight]
        have hexp : exp (I * ((schrEk J (angleZD L (m + Pi.single i 1)) + μ : ℝ) * t))
            * exp (-(I * (schrEk J (angleZD L m) + μ : ℝ)) * t)
            = exp (I * (((schrEk J (angleZD L (m + Pi.single i 1))
                - schrEk J (angleZD L m) : ℝ) : ℂ) * t)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [← hexp]
        ring

omit [DecidableEq S] in
/-- ★ **The packet's norm does not change**: for distinct momenta, `⟨ψ_t, ψ_t⟩` is
`L^d Σ_m |c_m|² ‖u‖²`. -/
theorem chainInnerD_schrPacketD_self (J μ : ℝ) (u : S → ℂ) {W : Finset (ι → ℤ)}
    (hD : DistinctD L W) (c : (ι → ℤ) → ℂ) (t : ℝ) :
    chainInnerD (schrPacketD (L := L) J μ u W c t) (schrPacketD (L := L) J μ u W c t)
      = (L : ℂ) ^ Fintype.card ι * ∑ m ∈ W, star (c m) * c m * ∑ b, star (u b) * u b := by
  unfold schrPacketD
  rw [chainInnerD_sum_left]
  simp only [chainInnerD_sum_right, chainInnerD_spinorWave]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' hm' => ?_
  have hin : ∑ m ∈ W, (c m * exp (-(I * (schrEk J (angleZD L m) + μ : ℝ)) * t))
        * ((if castZ L m' = castZ L m then (L : ℂ) ^ Fintype.card ι else 0)
          * ∑ b, star (u b) * u b)
      = (c m' * exp (-(I * (schrEk J (angleZD L m') + μ : ℝ)) * t))
        * ((L : ℂ) ^ Fintype.card ι * ∑ b, star (u b) * u b) := by
    rw [Finset.sum_eq_single m']
    · simp only [↓reduceIte]
    · intro m hm hne
      rw [ite_eq_right (fun h => hne ((hD m' hm' m hm).1 h.symm)), zero_mul, mul_zero]
    · intro h
      exact absurd hm' h
  have he : star (exp (-(I * (schrEk J (angleZD L m') + μ : ℝ)) * t))
      * exp (-(I * (schrEk J (angleZD L m') + μ : ℝ)) * t) = 1 := by
    rw [star_exp_neg_I_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  rw [hin, star_mul']
  linear_combination (star (c m') * c m' * (L : ℂ) ^ Fintype.card ι
    * ∑ b, star (u b) * u b) * he

/-! ### The kinetic step and the drift -/

/-- **The error of one kinetic step**: `2|J| (|k_i − k₀_i| + h)`. -/
def schrStepErr (J : ℝ) (k k₀ : ι → ℝ) (i : ι) (h : ℝ) : ℝ := 2 * |J| * (|k i - k₀ i| + h)

theorem schrEk_update (J : ℝ) (k : ι → ℝ) (i : ι) (x : ℝ) :
    schrEk J (Function.update k i x) - schrEk J k = schrBand J x - schrBand J (k i) := by
  unfold schrEk schrBand
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

/-- ★★ **The kinetic step along an axis is `2J sin k₀_i` times the step**, within the step times
`schrStepErr`: for `h > 0`, `|ε(k + h e_i) − ε(k) − h · 2J sin k₀_i| ≤ h · 2|J| (|k_i − k₀_i| + h)`.
No condition on the internal energy. -/
theorem abs_schrEk_step_sub_le (J : ℝ) {h : ℝ} (hh : 0 < h) (k k₀ : ι → ℝ) (i : ι) :
    |schrEk J (Function.update k i (k i + h)) - schrEk J k - h * (2 * J * Real.sin (k₀ i))|
      ≤ h * schrStepErr J k k₀ i h := by
  rw [schrEk_update]
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (schrBand J)
    (fun x => 2 * J * Real.sin x) (lt_add_of_pos_right (k i) hh)
    (continuous_iff_continuousAt.2 fun x => (hasDerivAt_schrBand J x).continuousAt).continuousOn
    (fun x _ => hasDerivAt_schrBand J x)
  have hΔ : schrBand J (k i + h) - schrBand J (k i) = h * (2 * J * Real.sin ξ) := by
    rw [hslope, add_sub_cancel_left]
    field_simp
  rw [hΔ, ← mul_sub, abs_mul, abs_of_pos hh]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  rw [← mul_sub, abs_mul, abs_mul, abs_two, schrStepErr]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs := Real.lipschitzWith_sin.dist_le_mul ξ (k₀ i)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hs
  refine hs.trans ?_
  have e : ξ - k₀ i = (k i - k₀ i) + (ξ - k i) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have : |ξ - k i| ≤ h := by
    rw [abs_of_pos (sub_pos.2 hξ.1)]
    linarith [hξ.2]
  linarith

/-- **The drift error along the axis `i`**: the weighted spread of the window's kinetic steps
about `(2π/L) 2J sin k₀_i`. -/
def schrDriftError (J : ℝ) (u : S → ℂ) (W : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (i : ι)
    (k₀ : ι → ℝ) : ℝ :=
  ∑ m ∈ W.filter (fun m => m + Pi.single i 1 ∈ W), ‖schrTransWeight (L := L) u c i m‖
    * (2 * Real.pi / L * schrStepErr J (angleZD L m) k₀ i (2 * Real.pi / L))

omit [DecidableEq S] in
/-- ★★★ **The Schrödinger packet moves at `2J sin k₀_i` along each axis**: its translation phase
along `i` rotates at `(2π/L) 2J sin k₀_i`, within `|t|` times the drift error, for every internal
energy `μ`. -/
theorem transPhaseD_schrDrift (J μ : ℝ) (u : S → ℂ) {W : Finset (ι → ℤ)} {i : ι}
    (hW : NoWrapD L W i) (c : (ι → ℤ) → ℂ) (k₀ : ι → ℝ) (t : ℝ) :
    ‖transPhaseD i (schrPacketD (L := L) J μ u W c t)
        - exp (I * (((2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) : ℝ) : ℂ) * t))
          * transPhaseD i (schrPacketD (L := L) J μ u W c 0)‖
      ≤ |t| * schrDriftError (L := L) J u W c i k₀ := by
  have hL : (0 : ℝ) < 2 * Real.pi / L := by
    have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  rw [transPhaseD_schrPacketD J μ u hW c t, transPhaseD_schrPacketD J μ u hW c 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  refine (norm_sum_phase_sub_le _ _ _ _ t).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (abs_nonneg t)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [angleZD_add_single]
  exact abs_schrEk_step_sub_le J hL (angleZD L m) k₀ i

omit [DecidableEq S] in
/-- ★★ **The packet stays localised along each axis**: the modulus of its translation phase
along `i` drops by at most `|t|` times that axis's drift error. -/
theorem norm_transPhaseD_schr_ge (J μ : ℝ) (u : S → ℂ) {W : Finset (ι → ℤ)} {i : ι}
    (hW : NoWrapD L W i) (c : (ι → ℤ) → ℂ) (k₀ : ι → ℝ) (t : ℝ) :
    ‖transPhaseD i (schrPacketD (L := L) J μ u W c 0)‖
        - |t| * schrDriftError (L := L) J u W c i k₀
      ≤ ‖transPhaseD i (schrPacketD (L := L) J μ u W c t)‖ := by
  have h := transPhaseD_schrDrift (L := L) J μ u hW c k₀ t
  have hn : ‖exp (I * (((2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) : ℝ) : ℂ) * t))‖ = 1 := by
    rw [show I * (((2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) : ℝ) : ℂ) * t)
        = ((2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) * t : ℝ) : ℂ) * I by push_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I]
  have h2 := norm_sub_norm_le
    (exp (I * (((2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) : ℝ) : ℂ) * t))
      * transPhaseD i (schrPacketD (L := L) J μ u W c 0))
    (transPhaseD i (schrPacketD (L := L) J μ u W c t))
  rw [norm_mul, hn, one_mul, norm_sub_rev] at h2
  linarith

end CSD.CV

end
