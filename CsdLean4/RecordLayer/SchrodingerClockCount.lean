/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.CV.SchrodingerPacketBoxD
public import CsdLean4.RecordLayer.UnifiedDiracClockTicks
public import CsdLean4.RecordLayer.DiracArrival

/-!
# A Schrödinger clock's count is not dilated

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, forty-second brick: the clock of
the comparison carrier of UO-18's dispersion comparison (UD-350 to UD-352) under a pointer.
No new assumption: the coupling of the pointer to the level swap is UA-12's, on the indexed
arena of `UnifiedDiracClock.lean`.

The **Schrödinger device** is a packet of the lattice Schrödinger carrier with two internal
levels of rest energies `μ₀ < μ₁` (`latticeSchrHam J (levelDiag μ₀ μ₁)`): level `0` a packet on
a window `W` with amplitudes `c`, level `1` the same packet times `i`. Both levels have the same
kinetic phases, so at every site and every flow time level `1` is `i e^{−i(μ₁ − μ₀) t}` times
level `0`, **whatever the window**, so whatever the packet's momentum and velocity.

* `exp_mulVec_schrPacketD`, `schrDevice`, ★★ `exp_mulVec_schrDevice` — the propagator carries
  the device;
* ★★ `schrDevice_one` — **level `1` is `i e^{−iRt}` times level `0`, at every site**,
  `R = μ₁ − μ₀`;
* `norm_sq_toLp_of_level`, ★★★ `arenaObs_levelSwap_free_schrDevice` — **the reading of the level
  swap along the free orbit is exactly `sin(R s)`**, for every window and amplitudes;
* `integral_sin_mul`, ★★ `idxPointerShift_schrDevice` — **on a fibre where the profile vanishes
  the pointer's displacement is exactly `A (1 − cos R t)`**, `A = −2 f'(θ₂)/R`;
* `isSwing_of_shift_eq` — the swing of a pointer that follows `A (1 − cos R t)`, on any arena;
* ★★★ `schr_clock_count` — **the Schrödinger clock's count is the rest phase within one tick**:
  at every `T ≥ 0` the pointer has a tick count `N` with `|2π N − (μ₁ − μ₀) T| ≤ 2π`, for every
  window of momenta, so for the clock at rest and moving alike.

## Exact scope

* **Not dilated, and exactly so.** The rate is `μ₁ − μ₀` for every window: a moving clock of this
  carrier counts as a resting one, with no error term beyond the count's one tick. The Dirac
  device's swing is at the splitting at the window's centre, dilated, within an error growing
  as `t²` (`flatDevice_swing`).
* **One clock, one pointer, no messenger.** No gate and no reading of an event; the fibres where
  the profile vanishes (the pointer does not act back); a product of a device ray and a pointer
  start; flow times (UA-7).
* **The run of the route on this carrier**, messenger counts at the clocks, and the comparison
  with the ether world's readings of UD-348, are owed. UO-18 is not met.

References: `specs/BACKLOG.md` #444; `specs/unified-record-spacetime-plan.md` (UA-7, UA-12,
UO-18, UD-348, UD-350, UD-351, UD-352); `CV/SchrodingerLatticeD.lean` (`latticeSchrHam`,
`levelDiag`, `lattice_schr_clock`); `CV/SchrodingerPacketD.lean` (`schrPacketD`);
`RecordLayer/UnifiedDiracClock.lean` (`idxPointerShift_of_lift_eq_zero`,
`hamiltonianFlow_coupledEnergy_reindex`, `levelSwap`, `arenaObs_levelSwap_kick_mk`);
`RecordLayer/UnifiedDiracClockTicks.lean` (`IsSwing`, `isSwing_of_abs_shift_sub_le`,
`IsSwing.exists_tickCount`, `IsSwing.abs_tickCount_sub_le`);
`RecordLayer/UnifiedTorusDeviceSwing.lean` (`flatDevice_swing`, the Dirac counterpart).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology

namespace CSD.RecordLayer

section Device

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
variable {L : ℕ} [NeZero L]

/-- **The propagator carries a Schrödinger packet** of an internal eigenvector. -/
theorem exp_mulVec_schrPacketD (J : ℝ) {M : Matrix S S ℂ} {u : S → ℂ} {μ : ℝ}
    (hu : M *ᵥ u = (μ : ℂ) • u) (W : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (t : ℝ) :
    exp (t • ((-Complex.I) • latticeSchrHam (L := L) J M)) *ᵥ schrPacketD (L := L) J μ u W c 0
      = schrPacketD (L := L) J μ u W c t := by
  unfold schrPacketD
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : (t • ((-Complex.I) • latticeSchrHam (L := L) J M)) *ᵥ spinorWave (castZ L m) u
      = (-(Complex.I * ((schrEk J (angleZD L m) + μ : ℝ) : ℂ)) * t)
        • spinorWave (castZ L m) u := by
    rw [← smul_assoc, Complex.real_smul, Matrix.smul_mulVec,
      latticeSchrHam_mulVec_spinorWave_of_eigen J hu, schrE_castZ, smul_smul]
    congr 1
    ring
  rw [Matrix.mulVec_smul, exp_mulVec_of_mulVec_eq_smul hm, smul_smul, ← Complex.exp_eq_exp_ℂ]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]

/-- **The Schrödinger device**: level `0` a packet at the rest energy `μ₀`, level `1` the same
packet at `μ₁` times `i`. -/
def schrDevice (J μ₀ μ₁ : ℝ) (W : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (t : ℝ) :
    (ι → ZMod L) × Fin 2 → ℂ :=
  schrPacketD (L := L) J μ₀ (Pi.single 0 1) W c t
    + Complex.I • schrPacketD (L := L) J μ₁ (Pi.single 1 1) W c t

/-- ★★ **The propagator carries the device.** -/
theorem exp_mulVec_schrDevice (J μ₀ μ₁ : ℝ) (W : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (t : ℝ) :
    exp (t • ((-Complex.I) • latticeSchrHam (L := L) (ι := ι) J (levelDiag μ₀ μ₁)))
        *ᵥ schrDevice (L := L) J μ₀ μ₁ W c 0
      = schrDevice (L := L) J μ₀ μ₁ W c t := by
  rw [schrDevice, schrDevice, Matrix.mulVec_add, Matrix.mulVec_smul,
    exp_mulVec_schrPacketD J (levelDiag_mulVec_zero μ₀ μ₁),
    exp_mulVec_schrPacketD J (levelDiag_mulVec_one μ₀ μ₁)]

omit [DecidableEq ι] in
/-- ★★ **Level `1` is `i e^{−i(μ₁ − μ₀)t}` times level `0`, at every site**: the two levels
have the same kinetic phases. -/
theorem schrDevice_one (J μ₀ μ₁ : ℝ) (W : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (t : ℝ)
    (x : ι → ZMod L) :
    schrDevice (L := L) J μ₀ μ₁ W c t (x, 1)
      = Complex.I * Complex.exp (-(Complex.I * ((μ₁ - μ₀ : ℝ) : ℂ)) * t)
        * schrDevice (L := L) J μ₀ μ₁ W c t (x, 0) := by
  simp only [schrDevice, schrPacketD, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, spinorWave]
  simp only [Pi.single_eq_same, Pi.single_apply,
    ite_false, mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_one,
    show ((0 : Fin 2) = 1) = False from propext ⟨fun h => absurd h (by decide), False.elim⟩,
    show ((1 : Fin 2) = 0) = False from propext ⟨fun h => absurd h (by decide), False.elim⟩]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : Complex.exp (-(Complex.I * ((schrEk J (angleZD L m) + μ₁ : ℝ) : ℂ)) * t)
      = Complex.exp (-(Complex.I * ((μ₁ - μ₀ : ℝ) : ℂ)) * t)
        * Complex.exp (-(Complex.I * ((schrEk J (angleZD L m) + μ₀ : ℝ) : ℂ)) * t) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h]
  ring

end Device

section Reading

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L]

/-- The squared norm of a two-level vector whose level `1` is a unit multiple of level `0`. -/
theorem norm_sq_toLp_of_level {w : (ι → ZMod L) × Fin 2 → ℂ} {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hw : ∀ x, w (x, 1) = ζ * w (x, 0)) :
    ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ((ι → ZMod L) × Fin 2))‖ ^ 2
      = 2 * ∑ x, ‖w (x, 0)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_two]
  simp only [hw, norm_mul, hζ, one_mul]
  ring

/-- ★★★ **The Schrödinger clock reads `sin(R s)` exactly.** Along the free orbit of the device's
ray, the reading of the level swap is `sin((μ₁ − μ₀) s)`, for every window and amplitudes. -/
theorem arenaObs_levelSwap_free_schrDevice (J μ₀ μ₁ : ℝ) (W : Finset (ι → ℤ))
    (c : (ι → ℤ) → ℂ)
    (hv : (WithLp.toLp 2 (schrDevice (L := L) J μ₀ μ₁ W c 0)
      : EuclideanSpace ℂ ((ι → ZMod L) × Fin 2)) ≠ 0) (s : ℝ) :
    arenaObs (levelSwap (ι → ZMod L))
        (arenaKick (idxFreeU (latticeSchrHam_isHermitian J (levelDiag_isHermitian μ₀ μ₁)) s)
          (Projectivization.mk ℂ _ hv))
      = Real.sin ((μ₁ - μ₀) * s) := by
  set U := idxFreeU (latticeSchrHam_isHermitian (L := L) (ι := ι) J (levelDiag_isHermitian μ₀ μ₁))
    s with hUdef
  have hU : (U.val)ᴴ * U.val = 1 := by
    have hmem := U.property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
  have hUv : (U.val *ᵥ fun j => (WithLp.toLp 2 (schrDevice (L := L) J μ₀ μ₁ W c 0)
      : EuclideanSpace ℂ ((ι → ZMod L) × Fin 2)) j) = schrDevice (L := L) J μ₀ μ₁ W c s :=
    exp_mulVec_schrDevice J μ₀ μ₁ W c s
  have hnorm : ‖(WithLp.toLp 2 (schrDevice (L := L) J μ₀ μ₁ W c s)
        : EuclideanSpace ℂ ((ι → ZMod L) × Fin 2))‖
      = ‖(WithLp.toLp 2 (schrDevice (L := L) J μ₀ μ₁ W c 0)
        : EuclideanSpace ℂ ((ι → ZMod L) × Fin 2))‖ := by
    have := Matrix.norm_toEuclideanLin_of_isom hU
      (WithLp.toLp 2 (schrDevice (L := L) J μ₀ μ₁ W c 0))
    rw [← this, ← hUv]
    rfl
  set ζ : ℂ := Complex.I * Complex.exp (-(Complex.I * ((μ₁ - μ₀ : ℝ) : ℂ)) * s) with hζdef
  have hζ : ‖ζ‖ = 1 := by
    rw [hζdef, norm_mul, Complex.norm_I, one_mul,
      show -(Complex.I * ((μ₁ - μ₀ : ℝ) : ℂ)) * s = ((-((μ₁ - μ₀) * s) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hlev := schrDevice_one (L := L) J μ₀ μ₁ W c s
  have hN := norm_sq_toLp_of_level hζ hlev
  rw [hnorm] at hN
  set Sw := ∑ x, ‖schrDevice (L := L) J μ₀ μ₁ W c s (x, 0)‖ ^ 2 with hSw
  have hpos : 0 < Sw := by
    have : 0 < ‖(WithLp.toLp 2 (schrDevice (L := L) J μ₀ μ₁ W c 0)
        : EuclideanSpace ℂ ((ι → ZMod L) × Fin 2))‖ ^ 2 := by
      have := norm_pos_iff.2 hv
      positivity
    linarith
  rw [arenaObs_levelSwap_kick_mk, hUv, hN]
  have hsum : ∑ p, star (schrDevice (L := L) J μ₀ μ₁ W c s (p, 0))
        * schrDevice (L := L) J μ₀ μ₁ W c s (p, 1) = ζ * (Sw : ℂ) := by
    rw [hSw]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hlev x, Complex.star_def, ← Complex.conj_mul']
    ring
  rw [hsum, Complex.re_mul_ofReal]
  have hre : ζ.re = Real.sin ((μ₁ - μ₀) * s) := by
    rw [hζdef, show -(Complex.I * ((μ₁ - μ₀ : ℝ) : ℂ)) * s
        = ((-((μ₁ - μ₀) * s) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
      Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re,
      Complex.ofReal_im, Real.sin_neg]
    ring
  rw [hre]
  field_simp

/-- `∫₀ᵗ sin(R s) ds = (1 − cos R t)/R`. -/
theorem integral_sin_mul {R : ℝ} (hR : R ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.sin (R * s) = (1 - Real.cos (R * t)) / R := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hR, integral_sin, mul_zero,
    Real.cos_zero, smul_eq_mul]
  field_simp

/-- ★★ **The pointer follows `A (1 − cos R t)` exactly** on a fibre where its profile vanishes,
`A = −2 f'(θ₂)/R`, `R = μ₁ − μ₀`. -/
theorem idxPointerShift_schrDevice {f : ℝ → ℝ} (hf : Function.Periodic f 1) (J : ℝ)
    {μ₀ μ₁ : ℝ} (hR : μ₀ < μ₁) (W : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ)
    (hv : (WithLp.toLp 2 (schrDevice (L := L) J μ₀ μ₁ W c 0)
      : EuclideanSpace ℂ ((ι → ZMod L) × Fin 2)) ≠ 0) {φ : AddCircle (1 : ℝ)}
    (hφ : hf.lift φ = 0) (t : ℝ) :
    idxPointerShift (latticeSchrHam_isHermitian J (levelDiag_isHermitian μ₀ μ₁))
        (levelSwap_isHermitian (ι → ZMod L)) hf φ (Projectivization.mk ℂ _ hv) t
      = -2 * hf.deriv_periodic.lift φ / (μ₁ - μ₀) * (1 - Real.cos ((μ₁ - μ₀) * t)) := by
  rw [idxPointerShift_of_lift_eq_zero _ _ hf hφ]
  simp only [arenaObs_levelSwap_free_schrDevice]
  rw [integral_sin_mul (sub_pos.2 hR).ne']
  ring

end Reading

section Count

/-- **A pointer that follows `A (1 − cos R t)` within `δ` is a swing**, on any arena whose
second factor is the pointer's torus: the counterpart of `isSwing_of_abs_shift_sub_le`. -/
theorem isSwing_of_shift_eq {P : Type*} {γ : ℝ → P × KTorus} {q : KTorus} {σ : ℝ → ℝ}
    {R A δ T : ℝ} (hR : 0 < R) (hA : 0 < A) (hδ : 0 ≤ δ)
    (hγ : ∀ t, 0 ≤ t → t ≤ T → (γ t).2 = pshift (σ t) q)
    (hσ : ∀ t, 0 ≤ t → t ≤ T → |σ t - A * (1 - Real.cos (R * t))| ≤ δ)
    (h₁ : δ < rep q.1) (h₂ : rep q.1 + δ ≤ 1 / 6) (h₃ : 1 / 3 < rep q.1 + 2 * A - δ)
    (h₄ : rep q.1 + 2 * A + δ ≤ 5 / 6) :
    IsSwing {x : P × KTorus | x.2 ∈ readyArc 2} {x : P × KTorus | x.2 ∈ displayArc} γ R
      (1 - (1 / 3 - rep q.1 - δ) / A) (1 - (1 / 3 - rep q.1 + δ) / A) T := by
  have key : ∀ t, 0 ≤ t → t ≤ T → (0 < rep q.1 + σ t ∧ rep q.1 + σ t ≤ 5 / 6)
      ∧ (σ t - A * (1 - Real.cos (R * t)) ≤ δ ∧ -δ ≤ σ t - A * (1 - Real.cos (R * t))) := by
    intro t ht0 htT
    have hs := abs_le.1 (hσ t ht0 htT)
    have hc1 := Real.cos_le_one (R * t)
    have hc2 := Real.neg_one_le_cos (R * t)
    have hlo : 0 ≤ A * (1 - Real.cos (R * t)) := mul_nonneg hA.le (by linarith)
    have hhi : A * (1 - Real.cos (R * t)) ≤ A * 2 := mul_le_mul_of_nonneg_left (by linarith) hA.le
    exact ⟨⟨by linarith, by linarith⟩, hs.2, hs.1⟩
  refine ⟨hR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : (1 / 3 - rep q.1 + δ) / A < 2 := by
      rw [div_lt_iff₀ hA]
      linarith
    linarith
  · have h : (1 / 3 - rep q.1 - δ) / A ≤ (1 / 3 - rep q.1 + δ) / A :=
      div_le_div_of_nonneg_right (by linarith) hA.le
    linarith
  · intro t ht0 htT hcos
    obtain ⟨⟨hp0, hp1⟩, hs1, hs2⟩ := key t ht0 htT
    rw [hcos] at hs1
    show (γ t).2 ∈ readyArc 2
    rw [hγ t ht0 htT, pshift_mem_readyArc_iff hp0 (by linarith)]
    linarith
  · intro t ht0 htT hcos
    obtain ⟨⟨hp0, hp1⟩, hs1, hs2⟩ := key t ht0 htT
    rw [lt_sub_comm, div_lt_iff₀ hA] at hcos
    show (γ t).2 ∈ displayArc
    rw [hγ t ht0 htT, pshift_mem_displayArc_iff hp0 hp1]
    linarith
  · intro t ht0 htT hr
    obtain ⟨⟨hp0, hp1⟩, hs1, hs2⟩ := key t ht0 htT
    have hr' : (γ t).2 ∈ readyArc 2 := hr
    rw [hγ t ht0 htT, pshift_mem_readyArc_iff hp0 (by linarith)] at hr'
    rw [sub_le_comm, le_div_iff₀ hA]
    linarith
  · intro t ht0 htT hd
    obtain ⟨⟨hp0, hp1⟩, hs1, hs2⟩ := key t ht0 htT
    have hd' : (γ t).2 ∈ displayArc := hd
    rw [hγ t ht0 htT, pshift_mem_displayArc_iff hp0 hp1] at hd'
    rw [lt_sub_comm, div_lt_iff₀ hA]
    linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L] {n : ℕ}

/-- ★★★ **The Schrödinger clock's count is the rest phase within one tick.** For the device of
two levels `μ₀ < μ₁` on any window of momenta with any amplitudes, its pointer coupled to the level
swap through a profile `f`, on a fibre where `f(θ₂) = 0` with `A = −2 f'(θ₂)/(μ₁ − μ₀) > 0` and
a start in the ready arc from which the swing reaches the displayed arc: at every `T ≥ 0` the
pointer has a tick count `N` with `|2π N − (μ₁ − μ₀) T| ≤ 2π`. The rate does not depend on the
window, so a moving clock counts as a resting one. -/
theorem schr_clock_count (e : (ι → ZMod L) × Fin 2 ≃ Fin (n + 1)) (J : ℝ) {μ₀ μ₁ : ℝ}
    (hR : μ₀ < μ₁) (W : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ)
    (hv : (WithLp.toLp 2 (schrDevice (L := L) J μ₀ μ₁ W c 0)
      : EuclideanSpace ℂ ((ι → ZMod L) × Fin 2)) ≠ 0)
    {f : ℝ → ℝ} (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) {θ : KTorus}
    (hθ : hf.lift θ.2 = 0) (hA : 0 < -2 * hf.deriv_periodic.lift θ.2 / (μ₁ - μ₀))
    (h₁ : 0 < rep θ.1) (h₂ : rep θ.1 ≤ 1 / 6)
    (h₃ : 1 / 3 < rep θ.1 + 2 * (-2 * hf.deriv_periodic.lift θ.2 / (μ₁ - μ₀)))
    (h₄ : rep θ.1 + 2 * (-2 * hf.deriv_periodic.lift θ.2 / (μ₁ - μ₀)) ≤ 5 / 6)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ N : ℕ, IsTickCount {x | x.2 ∈ readyArc 2} {x | x.2 ∈ displayArc}
        (fun t => (arenaForm_isSymplectic n).hamiltonianFlow
          (contMDiff_coupledEnergy
            (Matrix.reindex e e (latticeSchrHam (L := L) (ι := ι) J (levelDiag μ₀ μ₁)))
            (Matrix.reindex e e (levelSwap (ι → ZMod L))) hf hc) t
          (idxArenaEquiv e (Projectivization.mk ℂ _ hv), θ)) T N
      ∧ |(N : ℝ) * (2 * Real.pi) - (μ₁ - μ₀) * T| ≤ 2 * Real.pi := by
  have hsw := isSwing_of_shift_eq (δ := 0) (T := T) (q := θ)
    (σ := fun t => idxPointerShift (latticeSchrHam_isHermitian J (levelDiag_isHermitian μ₀ μ₁))
      (levelSwap_isHermitian (ι → ZMod L)) hf θ.2 (Projectivization.mk ℂ _ hv) t)
    (γ := fun t => (arenaForm_isSymplectic n).hamiltonianFlow
          (contMDiff_coupledEnergy
            (Matrix.reindex e e (latticeSchrHam (L := L) (ι := ι) J (levelDiag μ₀ μ₁)))
            (Matrix.reindex e e (levelSwap (ι → ZMod L))) hf hc) t
          (idxArenaEquiv e (Projectivization.mk ℂ _ hv), θ))
    (sub_pos.2 hR) hA le_rfl
    (fun t _ _ => by
      rw [hamiltonianFlow_coupledEnergy_reindex e
        (latticeSchrHam_isHermitian J (levelDiag_isHermitian μ₀ μ₁))
        (levelSwap_isHermitian (ι → ZMod L)) hf hc]
      rfl)
    (fun t _ _ => by
      rw [idxPointerShift_schrDevice hf J hR W c hv hθ, sub_self, abs_zero])
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨N, hN⟩ := hsw.exists_tickCount hT
  exact ⟨N, hN, hsw.abs_tickCount_sub_le hT hN⟩

end Count

end CSD.RecordLayer

end
