/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SchrodingerClockCount
public import CsdLean4.RecordLayer.UnifiedTorusMovingClock

/-!
# A Schrödinger messenger arrives at a Schrödinger clock

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, forty-third brick: the gate of the
radar arena (UA-18) for the comparison carrier of UO-18's dispersion comparison (UD-350 to
UD-353), the counterpart of `torus_moving_gate_reading` and `torus_moving_clock_reading`
(UD-325, UD-328) for the lattice Schrödinger field. No new assumption.

A flat Schrödinger messenger starts at the origin; the Schrödinger device of UD-353 starts at
`x₀`. The last pointer is coupled to the gate "messenger not within `w` of the device on every
axis" times the level swap, so it counts the device's swings until the messenger arrives.

* `schrMovedBox_one_eq`, ★★ `one_sub_regionWeightD_schrFlat_le` — a flat Schrödinger packet
  keeps all but `schrFlatTail` of its weight in the box of arcs moving at `2J sin k₀_i`;
* `arenaObs_siteSetProj_schrPacketD`, ★★ `one_sub_sum_arenaObs_torusArcBox_schrFlat_le` — the
  messenger's occupancy along its free orbit;
* `schrDevice_zero`, `schrPacketD_level_one`, `regionWeightD_schrDevice`,
  `re_chainInnerD_schrPacket_level`, ★★ `one_sub_sum_arenaObs_torusArcBox_schrDevice_le` — the
  device's occupancy is its level-`0` packet's: **both levels are in one box**;
* `siteSel_schrDeviceSite`, `sum_arenaObs_siteSel_schrDeviceSite` — the device placed at `x₀`;
* `schrFlatTail_mono`;
* ★★★ `torus_schr_gate_reading` — the reading with a Schrödinger messenger and any clock;
* ★★★ `torus_schr_clock_reading` — **a moving Schrödinger clock's count at a Schrödinger
  messenger's arrival**: at every flow time of `[t_b, t_c]` the pointer has a tick count `N`
  with `|2π N − (μ₁ − μ₀) t_a| ≤ 2π (6|z| (t_b − t_a) + 7/2)`, the rate the rest splitting
  `μ₁ − μ₀` exactly, whatever the device's momentum.

## Exact scope

* **No dilation, no swing error.** The clock's rate is `μ₁ − μ₀` for every window of the device,
  and the swing hypothesis of the gate holds with `δ₀ = 0` (UD-353). The Dirac counterpart has
  the dilated splitting at the window's centre and a swing error growing as `t_a²`.
* **No values.** The conditions on the predicted angles (`hapart`, `hnear`) and the smallness
  conditions are hypotheses; no lattice, momenta and times are exhibited that meet them.
* **The reading is of `t_a`**, the last flow time at which the boxes are apart. One messenger,
  one clock; the fibres where both profiles vanish; a product ray; flow times (UA-7).
* **No run of the route** on this carrier yet: the moving group's readings and their comparison
  with the ether world's (UD-348) are owed. UO-18 is not met.

References: `specs/BACKLOG.md` #444; `specs/unified-record-spacetime-plan.md` (UA-18, UO-18,
UD-325, UD-328, UD-348, UD-350 to UD-353); `RecordLayer/UnifiedTorusMovingGate.lean`
(`torus_moving_gate_reading`); `RecordLayer/UnifiedTorusMovingClock.lean`
(`torus_moving_clock_reading`, `image_sub_torusArcBox`); `RecordLayer/UnifiedGatedReading.lean`
(`coincFlow_gated_reading`, `abs_arenaObs_siteSel_mul_levelSwap_le`);
`RecordLayer/SchrodingerClockCount.lean` (`arenaObs_levelSwap_free_schrDevice`,
`integral_sin_mul`, `exp_mulVec_schrPacketD`); `CV/SchrodingerPacketBoxD.lean`
(`regionWeightD_schrFlatPacket_compl_movedBox_le`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### A flat Schrödinger packet in an arc box -/

section Flat

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L]

theorem schrMovedBox_one_eq (J : ℝ) (k₀ δ : ι → ℝ) (s : ℝ) :
    schrMovedBox L J k₀ (fun _ => 1) (fun i => Real.cos (δ i)) s
      = torusArcBox L (fun i => 2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) * s) δ := by
  rw [torusArcBox_eq_arcBoxD, schrMovedBox]
  congr 1
  funext i
  rw [schrMovedDir, mul_one]
  simp only [Complex.ofReal_mul]

omit [DecidableEq ι] [Fintype S] [DecidableEq S] in
/-- The bound grows with the flow time. -/
theorem schrFlatTail_mono (J : ℝ) (N : ι → ℕ) {w γ : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hγ : ∀ i, γ i < 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    schrFlatTail L J N w γ s ≤ schrFlatTail L J N w γ t := by
  unfold schrFlatTail
  refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (sub_pos.2 (hγ i)).le
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hc0 : 0 ≤ 2 * Real.pi / L * (2 * |J| * (w i + 2 * Real.pi / L)) := by
    have := hw0 i
    positivity
  rw [abs_of_nonneg hs, abs_of_nonneg (hs.trans hst)]
  have := mul_le_mul_of_nonneg_right hst hc0
  linarith

omit [DecidableEq S] in
/-- ★★ **A flat Schrödinger packet keeps all but `schrFlatTail` of its weight in the box of arcs
moving at `2J sin k₀_i`.** -/
theorem one_sub_regionWeightD_schrFlat_le (J μ : ℝ) {u : S → ℂ}
    (hn : ∑ a, star (u a) * u a = 1) (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j)
    (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ) {wk : ι → ℝ} (hwk0 : ∀ i, 0 ≤ wk i)
    (hwk : ∀ i, ∀ m ∈ boxWindowD lo Nw, |angleZD L m i - k₀ i| ≤ wk i) {δ : ι → ℝ}
    (hγ : ∀ i, Real.cos (δ i) < 1) (s : ℝ) :
    1 - regionWeightD (schrPacketD (L := L) J μ u (boxWindowD lo Nw)
          (schrUnitAmp L (flatAmpD lo Nw)) s)
        (torusArcBox L (fun i => 2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) * s) δ)
      ≤ schrFlatTail L J Nw wk (fun i => Real.cos (δ i)) s := by
  obtain ⟨-, hD⟩ := noWrapD_distinctD_of_box (L := L) (W := boxWindowD lo Nw) (lo := lo)
    (fun m hm j => by
      have a := (Fintype.mem_piFinset.1 hm) j
      have b := hNL j
      simp only [Finset.mem_Ico] at a
      omega)
  have hnorm := chainInnerD_schrPacketD_unitAmp (L := L) J μ hn hD (flatAmpD lo Nw) s
  rw [sum_flatAmpD_sq lo hN] at hnorm
  have hh := regionWeightD_schrFlatPacket_compl_movedBox_le (L := L) J μ hn lo hN hNL k₀ hwk0
    hwk s hγ
  rw [schrMovedBox_one_eq] at hh
  have hsplit := regionWeightD_add_compl (schrPacketD (L := L) J μ u (boxWindowD lo Nw)
    (schrUnitAmp L (flatAmpD lo Nw)) s)
    (torusArcBox L (fun i => 2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) * s) δ)
  rw [hnorm, Complex.ofReal_re] at hsplit
  linarith

end Flat

/-! ### Occupancies along the free orbits -/

section Occupancy

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L]

/-- The occupancy of a set of sites along the free orbit of a Schrödinger packet's ray. -/
theorem arenaObs_siteSetProj_schrPacketD (J : ℝ) {M : Matrix S S ℂ} (hM : M.IsHermitian)
    {u : S → ℂ} {μ : ℝ} (hu : M *ᵥ u = (μ : ℂ) • u) (W : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ)
    (hp : (WithLp.toLp 2 (schrPacketD (L := L) J μ u W c 0) :
      EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    (X : Finset (ι → ZMod L)) [DecidablePred (· ∈ (X : Set (ι → ZMod L)))] (s : ℝ) :
    arenaObs (siteSetProj Prod.fst (X : Set (ι → ZMod L)))
        (arenaKick (idxFreeU (latticeSchrHam_isHermitian J hM) s)
          (Projectivization.mk ℂ _ hp))
      = regionWeightD (schrPacketD (L := L) J μ u W c s) X
        / (chainInnerD (schrPacketD (L := L) J μ u W c 0)
            (schrPacketD (L := L) J μ u W c 0)).re := by
  have hU : ((idxFreeU (latticeSchrHam_isHermitian (L := L) (ι := ι) J hM) s).val)ᴴ
      * (idxFreeU (latticeSchrHam_isHermitian (L := L) (ι := ι) J hM) s).val = 1 := by
    have hmem := (idxFreeU (latticeSchrHam_isHermitian (L := L) (ι := ι) J hM) s).property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
  rw [arenaKick_mk _ hp, arenaObs_siteSetProj_mk, Matrix.norm_toEuclideanLin_of_isom hU,
    EuclideanSpace.norm_sq_eq, re_chainInnerD_self]
  congr 2
  funext p
  rw [toEuclideanLin_coord, idxFreeU_val]
  exact congrFun (exp_mulVec_schrPacketD J hu W c s) p

/-- ★★ **The messenger's occupancy of its moving box**: along the free orbit, a flat
Schrödinger messenger has all but `schrFlatTail` of its weight on the box of arcs moving at
`2J sin k₀_i`. -/
theorem one_sub_sum_arenaObs_torusArcBox_schrFlat_le (J : ℝ) {M : Matrix S S ℂ}
    (hM : M.IsHermitian) {u : S → ℂ} {μ : ℝ} (hu : M *ᵥ u = (μ : ℂ) • u)
    (hn : ∑ a, star (u a) * u a = 1) (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j)
    (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ) {wk : ι → ℝ} (hwk0 : ∀ i, 0 ≤ wk i)
    (hwk : ∀ i, ∀ m ∈ boxWindowD lo Nw, |angleZD L m i - k₀ i| ≤ wk i) {δ : ι → ℝ}
    (hγ : ∀ i, Real.cos (δ i) < 1)
    (hp : (WithLp.toLp 2 (schrPacketD (L := L) J μ u (boxWindowD lo Nw)
      (schrUnitAmp L (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    (s : ℝ) :
    1 - ∑ k ∈ torusArcBox L (fun i => 2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) * s) δ,
        arenaObs (siteSel (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) k)
          (arenaKick (idxFreeU (latticeSchrHam_isHermitian J hM) s)
            (Projectivization.mk ℂ _ hp))
      ≤ schrFlatTail L J Nw wk (fun i => Real.cos (δ i)) s := by
  classical
  obtain ⟨-, hD⟩ := noWrapD_distinctD_of_box (L := L) (W := boxWindowD lo Nw) (lo := lo)
    (fun m hm j => by
      have a := (Fintype.mem_piFinset.1 hm) j
      have b := hNL j
      simp only [Finset.mem_Ico] at a
      omega)
  have hnorm := chainInnerD_schrPacketD_unitAmp (L := L) J μ hn hD (flatAmpD lo Nw) 0
  rw [sum_flatAmpD_sq lo hN] at hnorm
  rw [sum_arenaObs_siteSel_eq_siteSetProj, arenaObs_siteSetProj_schrPacketD J hM hu _ _ hp _ s,
    hnorm, Complex.ofReal_re, div_one]
  exact one_sub_regionWeightD_schrFlat_le J μ hn lo hN hNL k₀ hwk0 hwk hγ s

end Occupancy

section Device

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L]

omit [DecidableEq ι] in
theorem schrDevice_zero (J μ₀ μ₁ : ℝ) (W : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (t : ℝ)
    (x : ι → ZMod L) :
    schrDevice (L := L) J μ₀ μ₁ W c t (x, 0)
      = schrPacketD (L := L) J μ₀ (Pi.single (0 : Fin 2) 1) W c t (x, 0) := by
  simp [schrDevice, schrPacketD, Finset.sum_apply, spinorWave]

omit [DecidableEq ι] in
theorem schrPacketD_level_one (J μ₀ : ℝ) (W : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (t : ℝ)
    (x : ι → ZMod L) :
    schrPacketD (L := L) J μ₀ (Pi.single (0 : Fin 2) 1) W c t (x, 1) = 0 := by
  simp [schrPacketD, Finset.sum_apply, spinorWave]

omit [DecidableEq ι] in
/-- The device's weight on a set of sites is twice its level-`0` packet's. -/
theorem regionWeightD_schrDevice (J μ₀ μ₁ : ℝ) (W : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (t : ℝ)
    (X : Finset (ι → ZMod L)) :
    regionWeightD (schrDevice (L := L) J μ₀ μ₁ W c t) X
      = 2 * regionWeightD (schrPacketD (L := L) J μ₀ (Pi.single (0 : Fin 2) 1) W c t) X := by
  have hζ : ‖Complex.I * Complex.exp (-(Complex.I * ((μ₁ - μ₀ : ℝ) : ℂ)) * t)‖ = 1 := by
    rw [norm_mul, Complex.norm_I, one_mul,
      show -(Complex.I * ((μ₁ - μ₀ : ℝ) : ℂ)) * t = ((-((μ₁ - μ₀) * t) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  unfold regionWeightD siteWeightD
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.sum_univ_two]
  rw [schrDevice_one, schrDevice_zero, schrPacketD_level_one, norm_mul, hζ, one_mul, norm_zero]
  ring

/-- The squared norm of the level-`0` packet is its weight on the level `0`. -/
theorem re_chainInnerD_schrPacket_level (J μ₀ μ₁ : ℝ) (W : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ)
    (t : ℝ) :
    ‖(WithLp.toLp 2 (schrDevice (L := L) J μ₀ μ₁ W c t)
        : EuclideanSpace ℂ ((ι → ZMod L) × Fin 2))‖ ^ 2
      = 2 * (chainInnerD (schrPacketD (L := L) J μ₀ (Pi.single (0 : Fin 2) 1) W c t)
          (schrPacketD (L := L) J μ₀ (Pi.single (0 : Fin 2) 1) W c t)).re := by
  have hζ : ‖Complex.I * Complex.exp (-(Complex.I * ((μ₁ - μ₀ : ℝ) : ℂ)) * t)‖ = 1 := by
    rw [norm_mul, Complex.norm_I, one_mul,
      show -(Complex.I * ((μ₁ - μ₀ : ℝ) : ℂ)) * t = ((-((μ₁ - μ₀) * t) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_sq_toLp_of_level hζ (schrDevice_one J μ₀ μ₁ W c t), re_chainInnerD_self,
    Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_two, schrDevice_zero, schrPacketD_level_one, norm_zero]
  ring

/-- ★★ **The device's occupancy of its moving box is its level-`0` packet's**: both levels move
together, so along the free orbit the flat device has all but `schrFlatTail` of its weight on
the box of arcs moving at `2J sin k_d,i`. -/
theorem one_sub_sum_arenaObs_torusArcBox_schrDevice_le (J μ₀ μ₁ : ℝ) (lo : ι → ℤ)
    {Nd : ι → ℕ} (hN : ∀ j, 0 < Nd j) (hNL : ∀ j, Nd j < L) (kd : ι → ℝ) {wd : ι → ℝ}
    (hwd0 : ∀ i, 0 ≤ wd i) (hwd : ∀ i, ∀ m ∈ boxWindowD lo Nd, |angleZD L m i - kd i| ≤ wd i)
    {δ : ι → ℝ} (hγ : ∀ i, Real.cos (δ i) < 1)
    (hv : (WithLp.toLp 2 (schrDevice (L := L) J μ₀ μ₁ (boxWindowD lo Nd)
      (schrUnitAmp L (flatAmpD lo Nd)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × Fin 2)) ≠ 0)
    (s : ℝ) :
    1 - ∑ k ∈ torusArcBox L (fun i => 2 * Real.pi / L * (2 * J * Real.sin (kd i)) * s) δ,
        arenaObs (siteSel (Prod.fst : (ι → ZMod L) × Fin 2 → ι → ZMod L) k)
          (arenaKick (idxFreeU (latticeSchrHam_isHermitian J (levelDiag_isHermitian μ₀ μ₁)) s)
            (Projectivization.mk ℂ _ hv))
      ≤ schrFlatTail L J Nd wd (fun i => Real.cos (δ i)) s := by
  classical
  have hU : ((idxFreeU (latticeSchrHam_isHermitian (L := L) (ι := ι) J
      (levelDiag_isHermitian μ₀ μ₁)) s).val)ᴴ
      * (idxFreeU (latticeSchrHam_isHermitian (L := L) (ι := ι) J
        (levelDiag_isHermitian μ₀ μ₁)) s).val = 1 := by
    have hmem := (idxFreeU (latticeSchrHam_isHermitian (L := L) (ι := ι) J
      (levelDiag_isHermitian μ₀ μ₁)) s).property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
  obtain ⟨-, hD⟩ := noWrapD_distinctD_of_box (L := L) (W := boxWindowD lo Nd) (lo := lo)
    (fun m hm j => by
      have a := (Fintype.mem_piFinset.1 hm) j
      have b := hNL j
      simp only [Finset.mem_Ico] at a
      omega)
  have hn0 : ∑ a, star ((Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) a)
      * (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) a = 1 := by
    simp [Fin.sum_univ_two]
  have hnorm := chainInnerD_schrPacketD_unitAmp (L := L) J μ₀ hn0 hD (flatAmpD lo Nd) 0
  rw [sum_flatAmpD_sq lo hN] at hnorm
  have hocc : arenaObs (siteSetProj Prod.fst
        ((torusArcBox L (fun i => 2 * Real.pi / L * (2 * J * Real.sin (kd i)) * s) δ :
          Finset (ι → ZMod L)) : Set (ι → ZMod L)))
        (arenaKick (idxFreeU (latticeSchrHam_isHermitian J (levelDiag_isHermitian μ₀ μ₁)) s)
          (Projectivization.mk ℂ _ hv))
      = regionWeightD (schrPacketD (L := L) J μ₀ (Pi.single (0 : Fin 2) 1) (boxWindowD lo Nd)
          (schrUnitAmp L (flatAmpD lo Nd)) s)
          (torusArcBox L (fun i => 2 * Real.pi / L * (2 * J * Real.sin (kd i)) * s) δ) := by
    rw [arenaKick_mk _ hv, arenaObs_siteSetProj_mk, Matrix.norm_toEuclideanLin_of_isom hU,
      re_chainInnerD_schrPacket_level, hnorm, Complex.ofReal_re]
    have he : (fun p => (Matrix.toEuclideanLin (idxFreeU (latticeSchrHam_isHermitian (L := L)
        (ι := ι) J (levelDiag_isHermitian μ₀ μ₁)) s).val
          (WithLp.toLp 2 (schrDevice (L := L) J μ₀ μ₁ (boxWindowD lo Nd)
            (schrUnitAmp L (flatAmpD lo Nd)) 0))) p)
        = schrDevice (L := L) J μ₀ μ₁ (boxWindowD lo Nd) (schrUnitAmp L (flatAmpD lo Nd)) s := by
      funext p
      rw [toEuclideanLin_coord, idxFreeU_val]
      exact congrFun (exp_mulVec_schrDevice J μ₀ μ₁ _ _ s) p
    rw [he, regionWeightD_schrDevice]
    ring
  rw [sum_arenaObs_siteSel_eq_siteSetProj, hocc]
  exact one_sub_regionWeightD_schrFlat_le J μ₀ hn0 lo hN hNL kd hwd0 hwd hγ s

/-- The site of an index of the Schrödinger device placed at `x₀`. -/
def schrDeviceSite (x₀ : ι → ZMod L) (x : (ι → ZMod L) × Fin 2) : ι → ZMod L := x.1 + x₀

omit [DecidableEq ι] [NeZero L] in
theorem siteSel_schrDeviceSite (x₀ k : ι → ZMod L) :
    siteSel (schrDeviceSite x₀) k
      = siteSel (Prod.fst : (ι → ZMod L) × Fin 2 → ι → ZMod L) (k - x₀) := by
  unfold siteSel
  congr 1
  funext x
  by_cases hx : x.1 + x₀ = k <;> simp [schrDeviceSite, eq_sub_iff_add_eq, hx]

/-- The placed device's occupancy of the box about `c + (2π/L) x₀` is the device's occupancy
of the box about `c`. -/
theorem sum_arenaObs_siteSel_schrDeviceSite (c δ : ι → ℝ) (x₀ : ι → ZMod L)
    (p : GenArena ((ι → ZMod L) × Fin 2)) :
    ∑ k ∈ torusArcBox L (fun i => c i + 2 * Real.pi * (x₀ i).val / L) δ,
        arenaObs (siteSel (schrDeviceSite x₀) k) p
      = ∑ k ∈ torusArcBox L c δ,
          arenaObs (siteSel (Prod.fst : (ι → ZMod L) × Fin 2 → ι → ZMod L) k) p := by
  rw [← image_sub_torusArcBox c δ x₀,
    Finset.sum_image fun a _ b _ hab => sub_left_injective hab]
  exact Finset.sum_congr rfl fun k _ => by rw [siteSel_schrDeviceSite]

end Device

/-! ### The reading -/

section Reading

variable {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L] {a b : ℕ}
  (e₁ : (ι → ZMod L) × S ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f g : ℝ → ℝ}
  (τ : κ → ι → ZMod L) {C₀ : Matrix κ κ ℂ}
  {G₁ : Matrix (((ι → ZMod L) × S) × κ) (((ι → ZMod L) × S) × κ) ℂ} {Y : Matrix κ κ ℂ}

/-- ★★★ **The reading with a Schrödinger messenger.** As `torus_moving_gate_reading`, with the
messenger a flat packet of the lattice Schrödinger carrier (an internal eigenvector `u` of the
Hermitian `M`) moving at `2J sin k₀_i`, and its tail `schrFlatTail`. -/
theorem torus_schr_gate_reading (J : ℝ) {M : Matrix S S ℂ} (hM : M.IsHermitian) {u : S → ℂ}
    {μ : ℝ} (hu : M *ᵥ u = (μ : ℂ) • u) (hn : ∑ a, star (u a) * u a = 1)
    (hC : C₀.IsHermitian) (hG₁ : G₁.IsHermitian) (hYh : Y.IsHermitian)
    (hYs : ∀ i j, τ i ≠ τ j → Y i j = 0)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j)
    (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ) {wk : ι → ℝ} (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ i, ∀ m ∈ boxWindowD lo Nw, |angleZD L m i - k₀ i| ≤ wk i)
    (hp : (WithLp.toLp 2 (schrPacketD (L := L) J μ u (boxWindowD lo Nw)
      (schrUnitAmp L (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    (q : GenArena κ) {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    {w δ : ι → ℝ} {y : ℝ → ι → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hγ : ∀ i, Real.cos (δ i) < 1)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi)
    {R A δ₀ ε εc ta tb tc : ℝ} (hR : 0 < R) (hA' : 0 < A) (hδ₀ : 0 ≤ δ₀) (hε0 : 0 ≤ ε)
    (hε : schrFlatTail L J Nw wk (fun i => Real.cos (δ i)) tc + εc ≤ ε) (hta : 0 ≤ ta)
    (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hclock : ∀ t, 0 ≤ t → t ≤ ta →
      |-2 * hg.deriv_periodic.lift ψ.2
            * (∫ s in (0 : ℝ)..t, arenaObs Y (arenaKick (idxFreeU hC s) q))
          - A * (1 - Real.cos (R * t))| ≤ δ₀)
    (hbox : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (y s) δ, arenaObs (siteSel τ k) (arenaKick (idxFreeU hC s) q) ≤ εc)
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) * s - y s i)
        < Real.cos (w i + 2 * δ i))
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i,
      Real.cos (w i - 2 * δ i) ≤ Real.cos (2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) * s - y s i))
    (hsmall : 2 * |hg.deriv_periodic.lift ψ.2| * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta < rep ψ.1)
    (h₂ : rep ψ.1 + (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta) ≤ 1 / 6)
    (h₃ : 1 / 3 < rep ψ.1 + 2 * A - (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta))
    (h₄ : rep ψ.1 + 2 * A + (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta) ≤ 5 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincFlow e₁ e₂ (latticeSchrHam (L := L) J M) C₀ G₁
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
              (fun k k' => ¬ torusNear L w k k') Y) hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ hp) q), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - R * ta|
            ≤ 2 * Real.pi * (6 * |hg.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hδ i, hw i]
  have hwπ' : ∀ i, w i ≤ Real.pi := fun i => by linarith [hδ i, hwπ i]
  have hγ1 : ∀ i, (fun i => Real.cos (δ i)) i < 1 := hγ
  have hmess : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (fun i => 2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) * s) δ,
          arenaObs (siteSel (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) k)
            (arenaKick (idxFreeU (latticeSchrHam_isHermitian (L := L) J hM) s)
              (Projectivization.mk ℂ _ hp))
        ≤ schrFlatTail L J Nw wk (fun i => Real.cos (δ i)) tc := fun s hs hstc =>
    (one_sub_sum_arenaObs_torusArcBox_schrFlat_le J hM hu hn lo hN hNL k₀ hwk0 hwk hγ hp
      s).trans (schrFlatTail_mono J Nw hwk0 hγ1 hs hstc)
  obtain ⟨-, Nb, -, -, -, -, -, hwin⟩ := coincFlow_gated_reading e₁ e₂
    (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ (fun k k' => ¬ torusNear L w k k')
    (latticeSchrHam_isHermitian (L := L) J hM) hC hG₁ hYh hYs hY hf hg hc hcg
    (Projectivization.mk ℂ _ hp) q hθ hψ (ε := ε) hR hA' hδ₀ hε0 hta hab hbc hclock
    (fun s hs0 hs => by
      obtain ⟨i, hi⟩ := hapart s hs0 hs
      have h1 := torusGate_le (S := S) τ
        (x := fun i => 2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) * s) (y := y s) (hδ i)
        (hw0 i) (hwπ i) hi
        (arenaKick (idxFreeU (latticeSchrHam_isHermitian (L := L) J hM) s)
          (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q)
      rw [← coincProj_not_not (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
        (torusNear L w)] at h1
      linarith [hmess s hs0 (hs.trans (hab.trans hbc)), hbox s hs0 (hs.trans (hab.trans hbc))])
    (fun s hbs hs => by
      have hs0 : 0 ≤ s := (hta.trans hab).trans hbs
      have h1 := torusGate_not_le (S := S) τ
        (x := fun i => 2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) * s) (y := y s) hδ hw hwπ'
        (hnear s hbs hs)
        (arenaKick (idxFreeU (latticeSchrHam_isHermitian (L := L) J hM) s)
          (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q)
      linarith [hmess s hs0 hs, hbox s hs0 hs])
    hsmall h₁ h₂ h₃ h₄
  intro t hbt htc
  obtain ⟨N, hN', -, -, hbound⟩ := hwin t hbt htc
  exact ⟨N, hN', hbound⟩

end Reading

section Clock

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {a b : ℕ}
  (e₁ : (ι → ZMod L) × S ≃ Fin (a + 1)) (e₂ : (ι → ZMod L) × Fin 2 ≃ Fin (b + 1))
  {f g : ℝ → ℝ}
  {G₁ : Matrix (((ι → ZMod L) × S) × ((ι → ZMod L) × Fin 2))
    (((ι → ZMod L) × S) × ((ι → ZMod L) × Fin 2)) ℂ}

/-- ★★★ **A moving Schrödinger clock's count at a Schrödinger messenger's arrival.** A flat
Schrödinger messenger from the origin and the flat Schrödinger device of rest energies
`μ₀ < μ₁` placed at `x₀`, on a fibre where both profiles vanish and the last pointer's profile
has the derivative `z < 0`, the last pointer coupled to the gate "not within `w i` on every
axis" times the level swap. If the messenger's predicted angle is more than `w i + 2δ i` from
the device's predicted angle plus `(2π/L) x₀` on some axis up to `t_a`, and within
`w i − 2δ i` on every axis on `[t_b, t_c]`, then at every flow time of `[t_b, t_c]` the pointer
has a tick count `N` with `|2π N − (μ₁ − μ₀) t_a| ≤ 2π (6|z| (t_b − t_a) + 7/2)`, whatever the
device's momentum. -/
theorem torus_schr_clock_reading (J : ℝ) {M : Matrix S S ℂ} (hM : M.IsHermitian) {u : S → ℂ}
    {μ : ℝ} (hu : M *ᵥ u = (μ : ℂ) • u) (hn : ∑ a, star (u a) * u a = 1)
    {Jd μ₀ μ₁ : ℝ} (h01 : μ₀ < μ₁) (hG₁ : G₁.IsHermitian)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g)
    -- the messenger
    (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ)
    {wk : ι → ℝ} (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ i, ∀ m ∈ boxWindowD lo Nw, |angleZD L m i - k₀ i| ≤ wk i)
    (hp : (WithLp.toLp 2 (schrPacketD (L := L) J μ u (boxWindowD lo Nw)
      (schrUnitAmp L (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    -- the device
    (lod : ι → ℤ) {Nd : ι → ℕ} (hNd : ∀ j, 0 < Nd j) (hNdL : ∀ j, Nd j < L) (kd : ι → ℝ)
    {wd : ι → ℝ} (hwd0 : ∀ j, 0 ≤ wd j)
    (hwd : ∀ i, ∀ m ∈ boxWindowD lod Nd, |angleZD L m i - kd i| ≤ wd i)
    (hv : (WithLp.toLp 2 (schrDevice (L := L) Jd μ₀ μ₁ (boxWindowD lod Nd)
      (schrUnitAmp L (flatAmpD lod Nd)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × Fin 2)) ≠ 0)
    (x₀ : ι → ZMod L)
    -- the fibre
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hz : hg.deriv_periodic.lift ψ.2 < 0)
    -- the boxes
    {w δ : ι → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hγ : ∀ i, Real.cos (δ i) < 1)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi)
    {ε ta tb tc : ℝ} (hε0 : 0 ≤ ε)
    (hε : schrFlatTail L J Nw wk (fun i => Real.cos (δ i)) tc
      + schrFlatTail L Jd Nd wd (fun i => Real.cos (δ i)) tc ≤ ε)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) * s
          - (2 * Real.pi / L * (2 * Jd * Real.sin (kd i)) * s + 2 * Real.pi * (x₀ i).val / L))
        < Real.cos (w i + 2 * δ i))
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i, Real.cos (w i - 2 * δ i)
      ≤ Real.cos (2 * Real.pi / L * (2 * J * Real.sin (k₀ i)) * s
          - (2 * Real.pi / L * (2 * Jd * Real.sin (kd i)) * s + 2 * Real.pi * (x₀ i).val / L)))
    (hsmall : 2 * |hg.deriv_periodic.lift ψ.2| * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta < rep ψ.1)
    (h₂ : rep ψ.1 + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta ≤ 1 / 6)
    (h₃ : 1 / 3 < rep ψ.1 + 2 * (-2 * hg.deriv_periodic.lift ψ.2 / (μ₁ - μ₀))
      - 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta)
    (h₄ : rep ψ.1 + 2 * (-2 * hg.deriv_periodic.lift ψ.2 / (μ₁ - μ₀))
      + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta ≤ 5 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincFlow e₁ e₂ (latticeSchrHam (L := L) J M)
            (latticeSchrHam (L := L) Jd (levelDiag μ₀ μ₁)) G₁
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) (schrDeviceSite x₀)
              (fun k k' => ¬ torusNear L w k k') (levelSwap (ι → ZMod L)))
            hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ hp) (Projectivization.mk ℂ _ hv)), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - (μ₁ - μ₀) * ta|
            ≤ 2 * Real.pi * (6 * |hg.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
  have hR : 0 < μ₁ - μ₀ := sub_pos.2 h01
  have hA' : 0 < -2 * hg.deriv_periodic.lift ψ.2 / (μ₁ - μ₀) := div_pos (by linarith) hR
  have hε' : schrFlatTail L J Nw wk (fun i => Real.cos (δ i)) tc
      + schrFlatTail L Jd Nd wd (fun i => Real.cos (δ i)) tc ≤ ε := hε
  have key := torus_schr_gate_reading e₁ e₂ (schrDeviceSite x₀) J hM hu hn
    (latticeSchrHam_isHermitian (L := L) Jd (levelDiag_isHermitian μ₀ μ₁)) hG₁
    (levelSwap_isHermitian _)
    (fun i j hij => by
      have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [schrDeviceSite, h])
      simp [levelSwap, h1])
    (fun s' q => abs_arenaObs_siteSel_mul_levelSwap_le (fun p : ι → ZMod L => p + x₀) s' q)
    hf hg hc hcg lo hN hNL k₀ hwk0 hwk hp (Projectivization.mk ℂ _ hv) hθ hψ hδ hγ hw hwπ
    (y := fun s i => 2 * Real.pi / L * (2 * Jd * Real.sin (kd i)) * s
      + 2 * Real.pi * (x₀ i).val / L) (δ₀ := 0) hR hA' le_rfl hε0 hε' hta hab hbc
    (fun t ht0 _ => ?_) (fun s hs0 hs => ?_) hapart hnear hsmall (by linarith) (by linarith)
    (by linarith) (by linarith)
  · exact key
  · -- the swing, exactly
    simp only [arenaObs_levelSwap_free_schrDevice]
    rw [integral_sin_mul hR.ne']
    have : -2 * hg.deriv_periodic.lift ψ.2 * ((1 - Real.cos ((μ₁ - μ₀) * t)) / (μ₁ - μ₀))
        - -2 * hg.deriv_periodic.lift ψ.2 / (μ₁ - μ₀) * (1 - Real.cos ((μ₁ - μ₀) * t)) = 0 := by
      ring
    rw [this, abs_zero]
  · -- the place
    rw [sum_arenaObs_siteSel_schrDeviceSite]
    have hb := one_sub_sum_arenaObs_torusArcBox_schrDevice_le Jd μ₀ μ₁ lod hNd hNdL kd hwd0
      hwd hγ hv s
    have m := schrFlatTail_mono (L := L) Jd Nd hwd0 (hγ := fun i => hγ i) hs0 hs
    exact hb.trans m

end Clock

end CSD.RecordLayer

end
