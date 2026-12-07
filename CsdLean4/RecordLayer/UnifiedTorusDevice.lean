/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusMovingGate
public import CsdLean4.CV.DiracClockPacketD

/-!
# A clock packet on the torus stays in a moving box

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, fourteenth brick: statement S2 of
[`specs/unified-m7-feasibility.md`](../../specs/unified-m7-feasibility.md) §5, obligations UO-17
and UO-29. The first of the two hypotheses of `torus_moving_gate_reading` (UD-325) for an
exhibited carrier. No new assumption beyond UA-12 and UA-18.

The clock of a moving observer is UA-12's device: a packet of the lattice Dirac field with two
internal levels of rest energies `μ₀`, `μ₁`, both levels on one window of momenta
(`CV/DiracClockPacketD.lean`). On the ring this carrier is placed by
`one_sub_sum_arenaObs_ringArc_devicePacket_le`. Here it is placed on the torus of any number
of axes. The two levels have different group velocities at one momentum, so each has its own
moving box; one larger box about any centre holds both while the centre is near both.

* `cos_add_lt_cos_add`, `ringArc_subset`, `torusArcBox_subset` — an arc of half-angle `δ`
  about `x` is inside the arc of half-angle `δ'` about `y` when `x` is within `δ' − δ` of `y`;
* `deviceHamD_isHermitian`, ★★ `exp_mulVec_devicePacketD` — **the propagator of the device's
  Hamiltonian carries the two-level packet**;
* `deviceSiteD`, `arenaObs_siteSel_deviceD`, `norm_sq_toLp_deviceD`,
  `sum_arenaObs_siteSel_deviceD_mk`, ★★ `sum_arenaObs_siteSel_free_devicePacketD` — **along
  the free orbit of the device's ray the occupancy of a set of sites is the sum of the two
  levels' weights on it over the norm**;
* `packetD_const_mul`, `regionWeightD_I_smul`, `re_chainInnerD_I_smul`, `flatDeviceAmpD`,
  `norm_sq_flatDevicePacketD`, `flatDevicePacketD_ne_zero` — the flat device: each level the
  flat packet of UD-222 with its own normalisation, level `1` with the phase `i` (since
  UD-327, for the swing); its squared norm is `2`;
* ★★★ `one_sub_sum_arenaObs_torusArcBox_flatDevice_le` — **the flat device keeps all but the
  mean of the two levels' `flatTailD` of its weight in the box of half-angles `δ'` about `y`**,
  at a flow time `s ≥ 0` at which each level's predicted angle `(2π/L) v^l_i s` is within
  `δ' i − δ i` of `y i` on every axis.

## Exact scope

* **The place only.** The second hypothesis of `torus_moving_gate_reading`, the swing of the
  device's reading at the splitting of its levels, is not in this module, so no count of a
  moving clock follows yet.
* **The device starts at the origin**, as the messenger does; a device started elsewhere is
  not treated.
* **The two levels separate.** Their group velocities differ, and the box holds both only
  while the hypothesis on `y` holds; the bound does not say for how long that is.
* **`μ₀, μ₁ > 0`; no values; all times are flow times (UA-7).** UO-17 and UO-29 are not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-12, UA-18, UO-17, UO-29, UD-222, UD-235, UD-325);
`specs/unified-m7-feasibility.md` (§5 S2); `CV/DiracClockPacketD.lean` (`deviceHamD`,
`devicePacketD`); `RecordLayer/UnifiedGateRegions.lean` (`cos_add_le_cos_add`, `ringArc`,
`one_sub_sum_arenaObs_ringArc_devicePacket_le`); `RecordLayer/UnifiedTorusGate.lean`
(`torusArcBox`, `one_sub_sum_arenaObs_torusArcBox_flatPacket_le`);
`RecordLayer/TorusDetector.lean` (`exp_mulVec_packetD`); `RecordLayer/TorusArrival.lean`
(`flatTailD`); `CV/DiracPacketWindowD.lean`
(`regionWeightD_flatPacket_compl_movedBoxD_le_window`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### An arc inside a wider arc -/

/-- The triangle inequality of the circle in cosines, strict in the first angle. -/
theorem cos_add_lt_cos_add {θ φ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ Real.pi)
    (h1 : Real.cos a < Real.cos θ) (h2 : Real.cos b ≤ Real.cos φ) :
    Real.cos (a + b) < Real.cos (θ + φ) := by
  have haπ : a ≤ Real.pi := by linarith
  have hbπ : b ≤ Real.pi := by linarith
  have hα0 : 0 ≤ Real.arccos (Real.cos θ) := Real.arccos_nonneg _
  have hβ0 : 0 ≤ Real.arccos (Real.cos φ) := Real.arccos_nonneg _
  have hαa : Real.arccos (Real.cos θ) < a := by
    have h := Real.arccos_lt_arccos (Real.neg_one_le_cos a) h1 (Real.cos_le_one θ)
    rwa [Real.arccos_cos ha haπ] at h
  have hβb : Real.arccos (Real.cos φ) ≤ b := by
    have h := Real.arccos_le_arccos h2
    rwa [Real.arccos_cos hb hbπ] at h
  have hcα : Real.cos (Real.arccos (Real.cos θ)) = Real.cos θ :=
    Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ)
  have hcβ : Real.cos (Real.arccos (Real.cos φ)) = Real.cos φ :=
    Real.cos_arccos (Real.neg_one_le_cos φ) (Real.cos_le_one φ)
  have hsα : Real.sin (Real.arccos (Real.cos θ)) = |Real.sin θ| := by
    rw [Real.sin_arccos, Real.abs_sin_eq_sqrt_one_sub_cos_sq]
  have hsβ : Real.sin (Real.arccos (Real.cos φ)) = |Real.sin φ| := by
    rw [Real.sin_arccos, Real.abs_sin_eq_sqrt_one_sub_cos_sq]
  have hmono : Real.cos (a + b)
      < Real.cos (Real.arccos (Real.cos θ) + Real.arccos (Real.cos φ)) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hab (by linarith)
  have hprod : Real.sin θ * Real.sin φ ≤ |Real.sin θ| * |Real.sin φ| := by
    rw [← abs_mul]
    exact le_abs_self _
  have e := Real.cos_add θ φ
  rw [Real.cos_add (Real.arccos (Real.cos θ)), hcα, hcβ, hsα, hsβ] at hmono
  linarith

/-- An arc of half-angle `δ` about `x` is inside the arc of half-angle `δ'` about `y` when
`x` is within `δ' − δ` of `y`. -/
theorem ringArc_subset {L : ℕ} [NeZero L] {x y δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ δ')
    (hπ : δ' ≤ Real.pi) (h : Real.cos (δ' - δ) ≤ Real.cos (x - y)) {k : ZMod L}
    (hk : k ∈ ringArc L x δ) : k ∈ ringArc L y δ' := by
  rw [mem_ringArc] at hk ⊢
  have h3 := cos_add_lt_cos_add hδ (sub_nonneg.2 hδ') (by linarith) hk h
  rwa [show δ + (δ' - δ) = δ' by ring,
    show 2 * Real.pi * k.val / L - x + (x - y) = 2 * Real.pi * k.val / L - y by ring] at h3

/-- A box of arcs is inside a wider box about a centre near its own on every axis. -/
theorem torusArcBox_subset {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L]
    {x y δ δ' : ι → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ' : ∀ i, δ i ≤ δ' i)
    (hπ : ∀ i, δ' i ≤ Real.pi) (h : ∀ i, Real.cos (δ' i - δ i) ≤ Real.cos (x i - y i)) :
    torusArcBox L x δ ⊆ torusArcBox L y δ' := fun _ hk =>
  mem_torusArcBox.2 fun i =>
    ringArc_subset (hδ i) (hδ' i) (hπ i) (h i) (mem_torusArcBox.1 hk i)

/-! ### The device on the arena -/

section Device

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

omit [NeZero L] in
/-- The device's Hamiltonian is Hermitian. -/
theorem deviceHamD_isHermitian (h : IsCliffordFamily α β) (J μ₀ μ₁ : ℝ) :
    (deviceHamD (L := L) α β J μ₀ μ₁).IsHermitian := by
  rw [Matrix.IsHermitian, deviceHamD, Matrix.blockDiagonal_conjTranspose]
  congr 1
  funext i
  exact latticeDiracHam_isHermitian (L := L) h J _

/-- ★★ **The propagator of the device's Hamiltonian carries the two-level packet.** -/
theorem exp_mulVec_devicePacketD (h : IsCliffordFamily α β) (J μ₀ μ₁ : ℝ) (e₀ : S → ℂ)
    (W : Finset (ι → ℤ)) (a : Fin 2 → (ι → ℤ) → ℂ) (t : ℝ) :
    exp (t • ((-Complex.I) • deviceHamD (L := L) α β J μ₀ μ₁))
        *ᵥ devicePacketD (L := L) α β J μ₀ μ₁ e₀ W a 0
      = devicePacketD (L := L) α β J μ₀ μ₁ e₀ W a t := by
  have e : t • ((-Complex.I) • deviceHamD (L := L) α β J μ₀ μ₁)
      = Matrix.blockDiagonal fun i =>
          t • ((-Complex.I) • latticeDiracHam (L := L) α β J (levelMass μ₀ μ₁ i)) := by
    rw [deviceHamD, ← Matrix.blockDiagonal_smul, ← Matrix.blockDiagonal_smul]
    rfl
  rw [e, Matrix.exp_blockDiagonal]
  funext ⟨p, i⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  let _ : NormedAlgebra ℚ (Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hpi : exp (fun i : Fin 2 =>
        t • ((-Complex.I) • latticeDiracHam (L := L) α β J (levelMass μ₀ μ₁ i))) i
      = exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J (levelMass μ₀ μ₁ i))) :=
    map_exp (Pi.evalRingHom (fun _ : Fin 2 => Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ) i)
      (continuous_apply i) _
  rw [hpi]
  exact congrFun (exp_mulVec_packetD (L := L) h J (levelMass μ₀ μ₁ i) e₀ W (a i) t) p

/-- The site of an index of the device. -/
def deviceSiteD (x : ((ι → ZMod L) × S) × Fin 2) : ι → ZMod L := x.1.1

/-- The device's occupancy of a site: every component and both levels. -/
theorem arenaObs_siteSel_deviceD (k : ι → ZMod L)
    (p : GenArena (((ι → ZMod L) × S) × Fin 2)) :
    arenaObs (siteSel (deviceSiteD (ι := ι) (S := S) (L := L)) k) p
      = ∑ c : S, ∑ l : Fin 2, momentMap p ((k, c), l) := by
  rw [arenaObs_siteSel, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_eq_single k (fun j _ hj => by simp [deviceSiteD, hj])
      (fun h => absurd (Finset.mem_univ k) h)]
  simp [deviceSiteD]

omit [DecidableEq S] in
/-- The squared norm of a device vector is the sum of its two levels' norms. -/
theorem norm_sq_toLp_deviceD (Ψ : ((ι → ZMod L) × S) × Fin 2 → ℂ) :
    ‖(WithLp.toLp 2 Ψ : EuclideanSpace ℂ (((ι → ZMod L) × S) × Fin 2))‖ ^ 2
      = (chainInnerD (fun p => Ψ (p, 0)) (fun p => Ψ (p, 0))).re
        + (chainInnerD (fun p => Ψ (p, 1)) (fun p => Ψ (p, 1))).re := by
  rw [EuclideanSpace.norm_sq_eq, re_chainInnerD_self, re_chainInnerD_self,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fin.sum_univ_two]

/-- At the ray of `v` the device's occupancy of a set of sites is the sum of its two levels'
weights on the set over its squared norm. -/
theorem sum_arenaObs_siteSel_deviceD_mk (A : Finset (ι → ZMod L))
    {v : EuclideanSpace ℂ (((ι → ZMod L) × S) × Fin 2)} (hv : v ≠ 0) :
    ∑ k ∈ A, arenaObs (siteSel (deviceSiteD (ι := ι) (S := S) (L := L)) k)
        (Projectivization.mk ℂ v hv)
      = (regionWeightD (fun p => v (p, 0)) A + regionWeightD (fun p => v (p, 1)) A)
        / ‖v‖ ^ 2 := by
  rw [regionWeightD, regionWeightD, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [arenaObs_siteSel_deviceD]
  simp only [momentMap_mk, siteWeightD, Fin.sum_univ_two]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, add_div]

/-- ★★ **Along the free orbit of the device's ray the occupancy of a set of sites is the sum
of the two levels' weights on it over the norm.** -/
theorem sum_arenaObs_siteSel_free_devicePacketD (h : IsCliffordFamily α β) (J μ₀ μ₁ : ℝ)
    (e₀ : S → ℂ) (W : Finset (ι → ℤ)) (a : Fin 2 → (ι → ℤ) → ℂ)
    (hv : (WithLp.toLp 2 (devicePacketD (L := L) α β J μ₀ μ₁ e₀ W a 0) :
      EuclideanSpace ℂ (((ι → ZMod L) × S) × Fin 2)) ≠ 0)
    (A : Finset (ι → ZMod L)) (s : ℝ) :
    ∑ k ∈ A, arenaObs (siteSel (deviceSiteD (ι := ι) (S := S) (L := L)) k)
        (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) h J μ₀ μ₁) s)
          (Projectivization.mk ℂ _ hv))
      = (regionWeightD (packetD (L := L) α β J μ₀ e₀ W (a 0) s) A
          + regionWeightD (packetD (L := L) α β J μ₁ e₀ W (a 1) s) A)
        / ‖(WithLp.toLp 2 (devicePacketD (L := L) α β J μ₀ μ₁ e₀ W a 0) :
            EuclideanSpace ℂ (((ι → ZMod L) × S) × Fin 2))‖ ^ 2 := by
  have hU : ((idxFreeU (deviceHamD_isHermitian (L := L) h J μ₀ μ₁) s).val)ᴴ
      * (idxFreeU (deviceHamD_isHermitian (L := L) h J μ₀ μ₁) s).val = 1 := by
    have hmem := (idxFreeU (deviceHamD_isHermitian (L := L) h J μ₀ μ₁) s).property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
  have hm0 : levelMass μ₀ μ₁ 0 = μ₀ := by simp [levelMass]
  have hm1 : levelMass μ₀ μ₁ 1 = μ₁ := by simp [levelMass]
  have hcoord : ∀ x, Matrix.toEuclideanLin
      (idxFreeU (deviceHamD_isHermitian (L := L) h J μ₀ μ₁) s).val
        (WithLp.toLp 2 (devicePacketD (L := L) α β J μ₀ μ₁ e₀ W a 0)) x
      = devicePacketD (L := L) α β J μ₀ μ₁ e₀ W a s x := fun x => by
    rw [toEuclideanLin_coord, idxFreeU_val]
    exact congrFun (exp_mulVec_devicePacketD h J μ₀ μ₁ e₀ W a s) x
  rw [arenaKick_mk _ hv, sum_arenaObs_siteSel_deviceD_mk,
    Matrix.norm_toEuclideanLin_of_isom hU]
  congr 2
  · congr 1
    funext p
    rw [hcoord, devicePacketD, hm0]
  · congr 1
    funext p
    rw [hcoord, devicePacketD, hm1]

/-! ### The flat device stays in a moving box -/

/-- **The flat packet's weight outside a box about any centre** near its predicted angles:
at a flow time `s ≥ 0` at which the predicted angle `(2π/L) v_i s` is within `δ' i − δ i` of
`y i` on every axis, it is at most `flatTailD` with the half-angles `δ`. -/
theorem one_sub_regionWeightD_flatPacket_le (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) (lo : ι → ℤ)
    {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ) {wk : ι → ℝ}
    (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j) {δ δ' y : ι → ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hγ : ∀ i, Real.cos (δ i) < 1) (hδ' : ∀ i, δ i ≤ δ' i)
    (hπ : ∀ i, δ' i ≤ Real.pi) {s : ℝ} (hs : 0 ≤ s)
    (hy : ∀ i, Real.cos (δ' i - δ i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s - y i)) :
    1 - regionWeightD (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
        (unitAmpD L J μ (flatAmpD lo Nw)) s) (torusArcBox L y δ')
      ≤ flatTailD L J μ Nw wk (fun i => Real.cos (δ i)) s := by
  classical
  obtain ⟨-, hD⟩ := noWrapD_distinctD_of_box (L := L) (W := boxWindowD lo Nw) (lo := lo)
    (fun m hm j => by
      have a := (Fintype.mem_piFinset.1 hm) j
      have b := hNL j
      simp only [Finset.mem_Ico] at a
      omega)
  have hnorm : (chainInnerD
      (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw) (unitAmpD L J μ (flatAmpD lo Nw)) s)
      (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw) (unitAmpD L J μ (flatAmpD lo Nw)) s)).re
        = 1 := by
    rw [chainInnerD_packetD_unitAmpD h he hn hμ hD, sum_flatAmpD_sq lo hN, Complex.ofReal_re]
  have hh := regionWeightD_flatPacket_compl_movedBoxD_le_window (L := L) (J := J) h he hn hμ
    lo hN hNL k₀ hwk0 hwk s hγ
  rw [abs_of_nonneg hs, movedBoxD_one_eq] at hh
  have hsub := torusArcBox_subset (L := L) hδ hδ' hπ hy
  have hmono := regionWeightD_mono (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
    (unitAmpD L J μ (flatAmpD lo Nw)) s) (Finset.compl_subset_compl.2 hsub)
  have hsplit := regionWeightD_add_compl (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
    (unitAmpD L J μ (flatAmpD lo Nw)) s) (torusArcBox L y δ')
  rw [hnorm] at hsplit
  rw [flatTailD]
  linarith

omit [DecidableEq ι] in
/-- A constant factor of the amplitudes is a factor of the packet. -/
theorem packetD_const_mul (J μ : ℝ) (e₀ : S → ℂ) (W : Finset (ι → ℤ)) (c : ℂ)
    (a : (ι → ℤ) → ℂ) (t : ℝ) :
    packetD (L := L) α β J μ e₀ W (fun m => c * a m) t
      = c • packetD (L := L) α β J μ e₀ W a t := by
  unfold packetD
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_smul, mul_assoc]

omit [Fintype ι] [DecidableEq ι] [DecidableEq S] [NeZero L] in
/-- The phase `i` does not change the weight of a set of sites. -/
theorem regionWeightD_I_smul (ψ : (ι → ZMod L) × S → ℂ) (A : Finset (ι → ZMod L)) :
    regionWeightD (Complex.I • ψ) A = regionWeightD ψ A := by
  simp only [regionWeightD, siteWeightD, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I,
    one_mul]

omit [DecidableEq S] in
/-- The phase `i` does not change the norm. -/
theorem re_chainInnerD_I_smul (ψ : (ι → ZMod L) × S → ℂ) :
    (chainInnerD (Complex.I • ψ) (Complex.I • ψ)).re = (chainInnerD ψ ψ).re := by
  rw [re_chainInnerD_self, re_chainInnerD_self]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]

/-- **The flat device's amplitudes**: each level the flat packet of UD-222 on the box of
momenta, with its own level's normalisation, and level `1` with the phase `i`, so that the
coherence between the levels starts imaginary. -/
def flatDeviceAmpD (L : ℕ) (J μ₀ μ₁ : ℝ) (lo : ι → ℤ) (Nw : ι → ℕ) :
    Fin 2 → (ι → ℤ) → ℂ :=
  ![unitAmpD L J μ₀ (flatAmpD lo Nw), fun m => Complex.I * unitAmpD L J μ₁ (flatAmpD lo Nw) m]

omit [NeZero L] in
theorem flatDeviceAmpD_zero (J μ₀ μ₁ : ℝ) (lo : ι → ℤ) (Nw : ι → ℕ) :
    flatDeviceAmpD L J μ₀ μ₁ lo Nw 0 = unitAmpD L J μ₀ (flatAmpD lo Nw) := rfl

omit [NeZero L] in
theorem flatDeviceAmpD_one (J μ₀ μ₁ : ℝ) (lo : ι → ℤ) (Nw : ι → ℕ) :
    flatDeviceAmpD L J μ₀ μ₁ lo Nw 1
      = fun m => Complex.I * unitAmpD L J μ₁ (flatAmpD lo Nw) m := rfl

/-- The flat device has squared norm `2`: each level has norm `1`. -/
theorem norm_sq_flatDevicePacketD (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h1 : 0 < μ₁)
    (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) (t : ℝ) :
    ‖(WithLp.toLp 2 (devicePacketD (L := L) α β J μ₀ μ₁ e₀ (boxWindowD lo Nw)
        (flatDeviceAmpD L J μ₀ μ₁ lo Nw) t) :
        EuclideanSpace ℂ (((ι → ZMod L) × S) × Fin 2))‖ ^ 2 = 2 := by
  classical
  obtain ⟨-, hD⟩ := noWrapD_distinctD_of_box (L := L) (W := boxWindowD lo Nw) (lo := lo)
    (fun m hm j => by
      have a := (Fintype.mem_piFinset.1 hm) j
      have b := hNL j
      simp only [Finset.mem_Ico] at a
      omega)
  have hm0 : levelMass μ₀ μ₁ 0 = μ₀ := by simp [levelMass]
  have hm1 : levelMass μ₀ μ₁ 1 = μ₁ := by simp [levelMass]
  rw [norm_sq_toLp_deviceD]
  simp only [devicePacketD, flatDeviceAmpD_zero, flatDeviceAmpD_one, hm0, hm1]
  rw [packetD_const_mul, re_chainInnerD_I_smul, chainInnerD_packetD_unitAmpD h he hn h0 hD,
    chainInnerD_packetD_unitAmpD h he hn h1 hD, sum_flatAmpD_sq lo hN, Complex.ofReal_re]
  norm_num

/-- The flat device is not the zero vector. -/
theorem flatDevicePacketD_ne_zero (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h1 : 0 < μ₁)
    (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) (t : ℝ) :
    (WithLp.toLp 2 (devicePacketD (L := L) α β J μ₀ μ₁ e₀ (boxWindowD lo Nw)
        (flatDeviceAmpD L J μ₀ μ₁ lo Nw) t) :
        EuclideanSpace ℂ (((ι → ZMod L) × S) × Fin 2)) ≠ 0 := fun hz => by
  have h2 := norm_sq_flatDevicePacketD (L := L) (J := J) h he hn h0 h1 lo hN hNL t
  rw [hz, norm_zero] at h2
  norm_num at h2

/-- ★★★ **The flat device stays in a moving box.** Along the free orbit of the flat device's
ray, at a flow time `s ≥ 0` at which each level's predicted angle `(2π/L) v^l_i s` is within
`δ' i − δ i` of `y i` on every axis, the weight outside the box of half-angles `δ'` about `y`
is at most the mean of the two levels' `flatTailD` with the half-angles `δ`. -/
theorem one_sub_sum_arenaObs_torusArcBox_flatDevice_le (h : IsCliffordFamily α β)
    {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ₀ μ₁ : ℝ} (h0 : 0 < μ₀)
    (h1 : 0 < μ₁) (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L)
    (k₀ : ι → ℝ) {wk : ι → ℝ} (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j) {δ δ' y : ι → ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hγ : ∀ i, Real.cos (δ i) < 1) (hδ' : ∀ i, δ i ≤ δ' i)
    (hπ : ∀ i, δ' i ≤ Real.pi) {s : ℝ} (hs : 0 ≤ s)
    (hy0 : ∀ i, Real.cos (δ' i - δ i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD J μ₀ k₀ i * s - y i))
    (hy1 : ∀ i, Real.cos (δ' i - δ i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD J μ₁ k₀ i * s - y i)) :
    1 - ∑ k ∈ torusArcBox L y δ',
        arenaObs (siteSel (deviceSiteD (ι := ι) (S := S) (L := L)) k)
          (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) h J μ₀ μ₁) s)
            (Projectivization.mk ℂ _
              (flatDevicePacketD_ne_zero (L := L) (J := J) h he hn h0 h1 lo hN hNL 0)))
      ≤ (flatTailD L J μ₀ Nw wk (fun i => Real.cos (δ i)) s
          + flatTailD L J μ₁ Nw wk (fun i => Real.cos (δ i)) s) / 2 := by
  have hm0 : levelMass μ₀ μ₁ 0 = μ₀ := by simp [levelMass]
  have hm1 : levelMass μ₀ μ₁ 1 = μ₁ := by simp [levelMass]
  have k0 := one_sub_regionWeightD_flatPacket_le (L := L) h he hn h0 lo hN hNL k₀ hwk0 hwk
    hδ hγ hδ' hπ hs hy0
  have k1 := one_sub_regionWeightD_flatPacket_le (L := L) h he hn h1 lo hN hNL k₀ hwk0 hwk
    hδ hγ hδ' hπ hs hy1
  rw [sum_arenaObs_siteSel_free_devicePacketD h,
    norm_sq_flatDevicePacketD (L := L) (J := J) h he hn h0 h1 lo hN hNL 0]
  simp only [flatDeviceAmpD_zero, flatDeviceAmpD_one]
  rw [packetD_const_mul, regionWeightD_I_smul]
  linarith

end Device

end CSD.RecordLayer

end
