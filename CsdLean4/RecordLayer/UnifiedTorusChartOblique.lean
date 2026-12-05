/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusOneArena

/-!
# Four resting clocks, with messengers off the axes

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444 — the author's programme "From `Σ`
to physical spacetime", statement S1 of `specs/unified-m7-feasibility.md`, obligations UO-17
and UO-29; sixth brick: an instance of `torus_resting_chart` (UD-315) in which two of the
four messengers do not travel along an axis. No new assumption.

In UD-316 every messenger goes along an axis, so the four speeds are equal and the gate is
closed along one axis only. Here the momenta are `π/4` along each axis of a set `D` of axes:
one axis, two axes (a face diagonal) and three axes (the body diagonal). The lattice energy
is `√(1 + 8 |D|)`, the group velocity is `8/√(1 + 8 |D|)` along each axis of `D`, and the
speeds are `8/3`, `8√2/√17` and `8√3/5`. The three messengers do not have the same momentum:
its size is `π/4` times `1`, `√2` and `√3`. A carrier with a rest energy is faster at a
larger momentum in an isotropic medium too, so these three numbers are not a measure of the
lattice's anisotropy. Each observer converts its count with the speed of its own messenger.

* `diagK`, `diagE`, `diagE_sq`, `diagE_pos`, `diagE_of_card_one`, `diagE_of_card_three`,
  `latticeED_diag`, ★ `groupVelD_diag`, `groupVelVec_diag`, ★ `norm_groupVelVec_diag`,
  `diagPlace`, `smul_groupVelVec_diag` — the energy, the velocity, the speed and the place
  reached, for the momentum `π/4` along each axis of `D`;
* `abs_angleZD_window_le` — the momenta of a window, for any start;
* `obliqueDir`, `obliqueLo`, `obliqueSite`, `obliquePacket_ne_zero`;
* ★ `oblique_geometry_const` — the four places are in general position, with the constant
  `3/(2M)`;
* ★★ `torus_oblique_counts` — the four counts with the flow time each is near;
* ★★★ `torus_oblique_chart_instance` — **four resting clocks at the sites `(2M, 0, 0)`,
  `(2M, 2M, 0)`, `(2M, 2M, 2M)` and `(0, 2M, 0)`**: every point whose distance to each site
  is that observer's speed times its count times the tick length is within `M/12` of the
  origin;
* `obliqueGate`, `obliquePairRay`, `obliqueRun`, ★★★ `torus_oblique_chart_one_arena` — the
  same with the four counts those of the four pointers of one run (UD-317's
  `fourCarrier_run`).

## Exact scope

* **The gate at an angle is exercised, with values.** For the face and body diagonals the
  messenger's box moves along two and three axes at once and the gate "within `π/20000` on
  every axis" opens and closes on all of them together (UD-313).
* **Each observer uses the speed of its own messenger, and that speed is supplied.** The
  three speeds differ by up to 4%, because the three momenta differ in size; the direction
  term of UD-207 (the lattice's anisotropy at one size of momentum) is not isolated here.
  Nothing has the observers find the speeds from records alone, and nothing bounds the error
  of using one speed for all. There is no messenger here whose speed is the same in every
  direction.
* **Diagonal directions only.** The momenta are `π/4` along the chosen axes, so the
  directions are an axis, a face diagonal and the body diagonal. A general direction is not
  treated.
* **One run only in the sense of UD-317.** In `torus_oblique_chart_one_arena` the eight
  carriers are one composite carrier and the four pointers are those of one arena; each
  messenger is a carrier on its own copy of the lattice index, not an excitation of one
  field, nothing couples one observer's carriers to another's, and each count is read at its
  own flow time.
* **One accuracy, not a limit**: `M/12` against the nearest distance `2M`. The sizes
  `M ≥ 10³⁵` and `10¹⁶` momenta per axis are those of UD-316's crude tail bound.
* **The places, the rate and the geometry constant are supplied; a point with the read
  distances is supposed; fixed clocks; one fibre and one start for each pointer.** UO-17 and
  UO-29 are not met.

## References

`specs/future-work.md` (records to spacetime); `specs/unified-record-spacetime-plan.md` (UA-18,
UO-17, UO-29, UD-207, UD-313, UD-314, UD-315, UD-316); `specs/unified-m7-feasibility.md` (S1);
`RecordLayer/UnifiedTorusChart.lean` (`torus_resting_chart`, `groupVelVec`);
`RecordLayer/UnifiedTorusChartInstance.lean` (UD-316: `flatTailD_chart_le`, `chartSpinor`,
`sq_div_four_le_one_sub_cos`, `torus_resting_chart_instance`);
`RecordLayer/UnifiedTorusOneArena.lean` (UD-317: `fourCarrierFlow`, `fourCarrier_run`,
`coincFlow_snd`, `isTickCount_pointer_congr`, `ChartIdx`);
`RecordLayer/TorusArrivalInstance.lean` (`flatPacketD_ne_zero`);
`CV/DiracAnisotropy.lean` (`groupVelD`, `latticeED_sq`); `CV/DiracLatticeD.lean`
(`cliffordThree`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The momentum `π/4` along each axis of a set -/

section Diag

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The momentum `π/4` along each axis of `D` and `0` along the others. -/
def diagK (D : Finset ι) : ι → ℝ := fun l => if l ∈ D then Real.pi / 4 else 0

omit [Fintype ι] [DecidableEq ι] in
/-- The lattice energy at that momentum, for `J = 2`, `μ = 1`: `√(1 + 8 |D|)`. -/
def diagE (D : Finset ι) : ℝ := Real.sqrt (1 + 8 * (D.card : ℝ))

omit [Fintype ι] [DecidableEq ι] in
theorem diagE_sq (D : Finset ι) : diagE D ^ 2 = 1 + 8 * (D.card : ℝ) :=
  Real.sq_sqrt (by positivity)

omit [Fintype ι] [DecidableEq ι] in
theorem diagE_pos (D : Finset ι) : 0 < diagE D := Real.sqrt_pos.2 (by positivity)

omit [Fintype ι] [DecidableEq ι] in
/-- Along one axis the energy is `3`. -/
theorem diagE_of_card_one {D : Finset ι} (h : D.card = 1) : diagE D = 3 := by
  rw [diagE, h, show (1 : ℝ) + 8 * ((1 : ℕ) : ℝ) = 3 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

omit [Fintype ι] [DecidableEq ι] in
/-- Along three axes the energy is `5`. -/
theorem diagE_of_card_three {D : Finset ι} (h : D.card = 3) : diagE D = 5 := by
  rw [diagE, h, show (1 : ℝ) + 8 * ((3 : ℕ) : ℝ) = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The lattice energy at the momentum `π/4` along each axis of `D`. -/
theorem latticeED_diag (D : Finset ι) : latticeED 2 1 (diagK D) = diagE D := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hterm : ∀ i, (2 * 2 * Real.sin (diagK D i)) ^ 2 = if i ∈ D then (8 : ℝ) else 0 :=
    fun i => by
      by_cases hi : i ∈ D
      · simp only [diagK, hi, ↓reduceIte, Real.sin_pi_div_four]
        nlinarith [h2]
      · simp only [diagK, hi, ↓reduceIte, Real.sin_zero]
        ring
  have hsq : latticeED 2 1 (diagK D) ^ 2 = diagE D ^ 2 := by
    rw [latticeED_sq, diagE_sq]
    simp only [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  exact (sq_eq_sq₀ (latticeED_nonneg _ _ _) (diagE_pos D).le).1 hsq

/-- ★ **The group velocity at the momentum `π/4` along each axis of `D`**, for `J = 2`,
`μ = 1`: `8/√(1 + 8 |D|)` along each axis of `D` and `0` along the others. -/
theorem groupVelD_diag (D : Finset ι) (l : ι) :
    groupVelD 2 1 (diagK D) l = if l ∈ D then 8 / diagE D else 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [groupVelD, sinS, latticeED_diag]
  by_cases hl : l ∈ D
  · simp only [diagK, hl, ↓reduceIte, Real.sin_pi_div_four, Real.cos_pi_div_four]
    congr 1
    nlinarith [h2]
  · simp only [diagK, hl, ↓reduceIte, Real.sin_zero]
    ring

/-- The group velocity as a vector. -/
theorem groupVelVec_diag (D : Finset ι) :
    groupVelVec 2 1 (diagK D)
      = WithLp.toLp 2 (fun l : ι => if l ∈ D then 8 / diagE D else 0) := by
  rw [groupVelVec]
  congr 1
  funext l
  exact groupVelD_diag D l

/-- ★ **The speed in the direction of `D`**: `8 √|D| / √(1 + 8 |D|)`. -/
theorem norm_groupVelVec_diag (D : Finset ι) :
    ‖groupVelVec 2 1 (diagK D)‖ = 8 / diagE D * Real.sqrt (D.card : ℝ) := by
  have hE := diagE_pos D
  have hterm : ∀ l : ι,
      ‖(WithLp.toLp 2 (fun l : ι => if l ∈ D then 8 / diagE D else 0) :
          EuclideanSpace ℝ ι) l‖ ^ 2 = if l ∈ D then (8 / diagE D) ^ 2 else 0 := fun l => by
    show ‖(if l ∈ D then 8 / diagE D else 0 : ℝ)‖ ^ 2 = _
    by_cases hl : l ∈ D
    · simp only [hl, ↓reduceIte]
      rw [Real.norm_eq_abs, sq_abs]
    · simp only [hl, ↓reduceIte]
      rw [norm_zero]
      ring
  rw [groupVelVec_diag, EuclideanSpace.norm_eq]
  simp only [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    show (D.card : ℝ) * (8 / diagE D) ^ 2 = (8 / diagE D * Real.sqrt (D.card : ℝ)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring,
    Real.sqrt_sq (by positivity)]

/-- The point with the coordinate `d` along each axis of `D` and `0` along the others. -/
def diagPlace (D : Finset ι) (d : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun l : ι => if l ∈ D then d else 0)

/-- The place reached in the direction of `D` in the time `√(1 + 8 |D|) d / 8`. -/
theorem smul_groupVelVec_diag (D : Finset ι) (d : ℝ) :
    (diagE D * d / 8) • groupVelVec 2 1 (diagK D) = diagPlace D d := by
  have hE := (diagE_pos D).ne'
  rw [groupVelVec_diag]
  ext l
  show diagE D * d / 8 * (if l ∈ D then 8 / diagE D else 0) = if l ∈ D then d else 0
  by_cases hl : l ∈ D
  · simp only [hl, ↓reduceIte]
    field_simp
  · simp only [hl, ↓reduceIte, mul_zero]

end Diag

/-! ### The momenta of a window -/

section Window

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}

/-- The momenta of a window of `n` per axis that starts at the modes `lo` are within
`n · 2π/L` of the angles of `lo`. -/
theorem abs_angleZD_window_le (lo : ι → ℤ) (k : ι → ℝ)
    (hk : ∀ j, k j = 2 * Real.pi * ((lo j : ℤ) : ℝ) / L) (n : ℕ) :
    ∀ m ∈ boxWindowD lo (fun _ : ι => n), ∀ j,
      |angleZD L m j - k j| ≤ n * (2 * Real.pi / L) := by
  intro m hm j
  have hmj := Fintype.mem_piFinset.1 hm j
  simp only [Finset.mem_Ico] at hmj
  have hd0 : (0 : ℝ) ≤ (m j : ℝ) - ((lo j : ℤ) : ℝ) := sub_nonneg.2 (by exact_mod_cast hmj.1)
  have hd1 : (m j : ℝ) - ((lo j : ℤ) : ℝ) ≤ n := by
    have h' : (m j : ℝ) < ((lo j : ℤ) : ℝ) + n := by exact_mod_cast hmj.2
    linarith
  have hc0 : 0 ≤ 2 * Real.pi / (L : ℝ) := by positivity
  show |2 * Real.pi * (m j : ℝ) / L - k j| ≤ _
  rw [hk, ← sub_div, ← mul_sub,
    abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) hd0) (Nat.cast_nonneg L))]
  calc 2 * Real.pi * ((m j : ℝ) - ((lo j : ℤ) : ℝ)) / L
      = 2 * Real.pi / L * ((m j : ℝ) - ((lo j : ℤ) : ℝ)) := by ring
    _ ≤ 2 * Real.pi / L * n := mul_le_mul_of_nonneg_left hd1 hc0
    _ = n * (2 * Real.pi / L) := by ring

end Window

/-! ### The four directions and the geometry constant -/

/-- The axes of each of the four observers: the first axis, the first two (a face diagonal),
all three (the body diagonal), the second axis. -/
def obliqueDir : Fin 4 → Finset (Fin 3) := ![{0}, {0, 1}, {0, 1, 2}, {1}]

/-- The first mode of the observer `j`'s window: `M` along each of its axes. -/
def obliqueLo (M : ℕ) (j : Fin 4) : Fin 3 → ℤ := fun l => if l ∈ obliqueDir j then (M : ℤ) else 0

/-- The site of the observer `j`'s clock: `2M` along each of its axes. -/
def obliqueSite (L M : ℕ) (j : Fin 4) : Fin 3 → ZMod L :=
  fun l => if l ∈ obliqueDir j then ((2 * M : ℕ) : ZMod L) else 0

theorem obliqueDir_card (j : Fin 4) : 1 ≤ (obliqueDir j).card ∧ (obliqueDir j).card ≤ 3 := by
  fin_cases j <;> decide

/-- ★ **The four places are in general position, with the constant `3/(2M)`**: `(d, 0, 0)`,
`(d, d, 0)`, `(d, d, d)` and `(0, d, 0)` with `d = 2M`. -/
theorem oblique_geometry_const {M : ℝ} (hM : 0 < M) (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ ≤ 3 / (2 * M) * ∑ j, |⟪z, diagPlace (obliqueDir j) (2 * M)
      - diagPlace (obliqueDir 0) (2 * M)⟫| := by
  have hn : ‖z‖ ≤ |z 0| + |z 1| + |z 2| := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2), sq_abs (z 0),
      sq_abs (z 1), sq_abs (z 2), mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1)),
      mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 2)),
      mul_nonneg (abs_nonneg (z 1)) (abs_nonneg (z 2))]
  have p0 : diagPlace (obliqueDir 0) (2 * M) = EuclideanSpace.single (0 : Fin 3) (2 * M) := by
    ext l
    fin_cases l <;> simp [diagPlace, obliqueDir]
  have p1 : diagPlace (obliqueDir 1) (2 * M)
      = EuclideanSpace.single (0 : Fin 3) (2 * M) + EuclideanSpace.single 1 (2 * M) := by
    ext l
    fin_cases l <;> simp [diagPlace, obliqueDir]
  have p2 : diagPlace (obliqueDir 2) (2 * M)
      = EuclideanSpace.single (0 : Fin 3) (2 * M) + EuclideanSpace.single 1 (2 * M)
        + EuclideanSpace.single 2 (2 * M) := by
    ext l
    fin_cases l <;> simp [diagPlace, obliqueDir]
  have p3 : diagPlace (obliqueDir 3) (2 * M) = EuclideanSpace.single (1 : Fin 3) (2 * M) := by
    ext l
    fin_cases l <;> simp [diagPlace, obliqueDir]
  rw [Fin.sum_univ_four, p0, p1, p2, p3]
  simp only [inner_sub_right, inner_add_right, EuclideanSpace.inner_single_right,
    conj_trivial, sub_self, inner_zero_right, abs_zero, zero_add]
  have e1 : |2 * M * z 0 + 2 * M * z 1 - 2 * M * z 0| = 2 * M * |z 1| := by
    rw [show 2 * M * z 0 + 2 * M * z 1 - 2 * M * z 0 = 2 * M * z 1 by ring, abs_mul,
      abs_of_pos (by positivity)]
  have e2 : |2 * M * z 0 + 2 * M * z 1 + 2 * M * z 2 - 2 * M * z 0|
      = 2 * M * |z 1 + z 2| := by
    rw [show 2 * M * z 0 + 2 * M * z 1 + 2 * M * z 2 - 2 * M * z 0 = 2 * M * (z 1 + z 2) by
      ring, abs_mul, abs_of_pos (by positivity)]
  have e3 : |2 * M * z 1 - 2 * M * z 0| = 2 * M * |z 1 - z 0| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  rw [e1, e2, e3]
  have t0 : |z 0| ≤ |z 1 - z 0| + |z 1| := by
    have := abs_sub (z 1) (z 1 - z 0)
    rwa [sub_sub_cancel, add_comm] at this
  have t2 : |z 2| ≤ |z 1 + z 2| + |z 1| := by
    have := abs_sub (z 1 + z 2) (z 1)
    rwa [add_sub_cancel_left] at this
  have e4 : 3 / (2 * M) * (2 * M * |z 1| + 2 * M * |z 1 + z 2| + 2 * M * |z 1 - z 0|)
      = 3 * (|z 1| + |z 1 + z 2| + |z 1 - z 0|) := by
    field_simp
  rw [e4]
  linarith [abs_nonneg (z 1 + z 2), abs_nonneg (z 1 - z 0), abs_nonneg (z 1)]

/-! ### The instance -/

section Instance

variable {L : ℕ} [NeZero L] {a : ℕ}

/-- The messenger packet of the observer `j` is not zero. -/
theorem obliquePacket_ne_zero {M : ℕ} (hM : 10 ^ 35 ≤ M) (hL : L = 8 * M) (j : Fin 4) :
    (WithLp.toLp 2 (packetD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1 chartSpinor
      (boxWindowD (obliqueLo M j) (fun _ : Fin 3 => 10 ^ 16))
      (unitAmpD L 2 1 (flatAmpD (obliqueLo M j) (fun _ : Fin 3 => 10 ^ 16))) 0) :
        EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))) ≠ 0 :=
  flatPacketD_ne_zero cliffordThree chartSpinor_fixed star_chartSpinor_dotProduct one_pos _
    (fun _ => by positivity) (fun _ => by
      have : 10 ^ 16 < 10 ^ 35 := by norm_num
      omega)

/-- ★★ **The four counts of the oblique instance, with the flow time each is near.** The
runs of `torus_oblique_chart_instance`, before the geometry: `N j · 2π/(220000/M)` is within
`(3π/2) · √(1 + 8m) M/24000 + 7π M/220000` of the flow time `√(1 + 8m) M (1/4 − 1/20000)`. -/
theorem torus_oblique_counts {M : ℕ} (hL : L = 8 * M) (hM : 10 ^ 35 ≤ M)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 120000 ≤ t j)
    (ht2 : ∀ j, t j ≤ diagE (obliqueDir j) * (2 * M) / 8
      + diagE (obliqueDir j) * M / 120000) :
    ∃ N : Fin 4 → ℕ,
      ∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1)
            (tickClockH (220000 / (M : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => obliqueSite L M j)
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
            trainF_periodic (scaledTrainF_periodic (27500 / (M : ℝ))) contDiff_trainF
            (contDiff_scaledTrainF (27500 / (M : ℝ))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (obliquePacket_ne_zero hM hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (t j) (N j)
        ∧ |(N j : ℝ) * (2 * Real.pi / (220000 / (M : ℝ)))
            - (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 20000)|
          ≤ 3 * Real.pi / 2
              * (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 120000
                - (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 20000))
            + 7 * Real.pi / (220000 / (M : ℝ)) := by
  have hMr : (10 ^ 35 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith [show (0 : ℝ) < 10 ^ 35 by positivity]
  have hMn : 0 < M := by exact_mod_cast hM0
  have hLr : (L : ℝ) = 8 * M := by rw [hL, Nat.cast_mul]; norm_num
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hσ0 : ∀ j, 0 < diagE (obliqueDir j) := fun j => diagE_pos _
  have hσ3 : ∀ j, 3 ≤ diagE (obliqueDir j) := fun j => by
    have h1 : (1 : ℝ) ≤ (obliqueDir j).card := by exact_mod_cast (obliqueDir_card j).1
    nlinarith [diagE_sq (obliqueDir j), hσ0 j]
  have hσ5 : ∀ j, diagE (obliqueDir j) ≤ 5 := fun j => by
    have h1 : ((obliqueDir j).card : ℝ) ≤ 3 := by exact_mod_cast (obliqueDir_card j).2
    nlinarith [diagE_sq (obliqueDir j), hσ0 j]
  have hs3 : ∀ j, 3 * (M : ℝ) ≤ diagE (obliqueDir j) * M := fun j =>
    mul_le_mul_of_nonneg_right (hσ3 j) hM0.le
  have hs5 : ∀ j, diagE (obliqueDir j) * (M : ℝ) ≤ 5 * M := fun j =>
    mul_le_mul_of_nonneg_right (hσ5 j) hM0.le
  have h2ML : 2 * M < L := by omega
  have hγ : Real.cos (Real.pi / 60000) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / 60000)
      (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : 0 < (Real.pi / 60000) ^ 2 / 4 := by positivity
    linarith
  have hc : ∀ (j : Fin 4) (l : Fin 3), l ∈ obliqueDir j → 2 * Real.pi / L
      * groupVelD 2 1 (diagK (obliqueDir j)) l
        = 2 * Real.pi / (diagE (obliqueDir j) * M) := fun j l hl => by
    have := (hσ0 j).ne'
    rw [groupVelD_diag]
    simp only [hl, ↓reduceIte]
    rw [hLr]
    field_simp
  have hc0 : ∀ (j : Fin 4) (l : Fin 3), l ∉ obliqueDir j → 2 * Real.pi / L
      * groupVelD 2 1 (diagK (obliqueDir j)) l = 0 := fun j l hl => by
    rw [groupVelD_diag]
    simp only [hl, ↓reduceIte, mul_zero]
  have hcpos : ∀ j : Fin 4, (0 : ℝ) < 2 * Real.pi / (diagE (obliqueDir j) * M) := fun j => by
    have := hσ0 j
    positivity
  have hi₀ : ∀ j : Fin 4, (![0, 0, 0, 1] : Fin 4 → Fin 3) j ∈ obliqueDir j := by decide
  exact torus_resting_counts (O := Fin 4) e₁ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := 1) one_pos
    (G₁ := fun _ => 0) (fun _ => Matrix.isHermitian_zero) trainF_periodic
    (scaledTrainF_periodic (27500 / (M : ℝ))) contDiff_trainF
    (contDiff_scaledTrainF (27500 / (M : ℝ)))
    (fun j => obliqueLo M j)
    (Nw := fun _ _ => 10 ^ 16) (fun _ _ => by positivity)
    (fun _ _ => by
      have : 10 ^ 16 < 10 ^ 35 := by norm_num
      omega)
    (fun j => diagK (obliqueDir j))
    (wk := fun _ _ => ((10 ^ 16 : ℕ) : ℝ) * (2 * Real.pi / L)) (fun _ _ => by positivity)
    (fun j => abs_angleZD_window_le (obliqueLo M j) (diagK (obliqueDir j)) (fun l => by
      by_cases hl : l ∈ obliqueDir j
      · simp only [diagK, obliqueLo, hl, ↓reduceIte]
        rw [hLr]
        push_cast
        field_simp
        ring
      · simp only [diagK, obliqueLo, hl, ↓reduceIte]
        simp) (10 ^ 16))
    (fun j => obliquePacket_ne_zero hM hL j)
    (θ := fun _ => arrivalFibre)
    (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (fun _ => trainF_lift_zero) (fun _ => scaledTrainF_lift_zero _)
    (R := fun _ => 220000 / (M : ℝ)) (fun _ => by positivity)
    (fun _ => by rw [scaledTrainF_deriv_lift_zero]; ring)
    (fun _ => rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩)
    (fun j => obliqueSite L M j)
    (w := fun _ _ => Real.pi / 20000) (δ := fun _ _ => Real.pi / 60000)
    (fun _ _ => by positivity) (fun _ _ => hγ) (fun _ _ => by linarith)
    (fun _ _ => by linarith)
    (ε := fun _ => 1 / 10 ^ 6)
    (ta := fun j => diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 20000)
    (tb := fun j => diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 120000)
    (tc := fun j => diagE (obliqueDir j) * (2 * M) / 8 + diagE (obliqueDir j) * M / 120000)
    (T := fun j => diagE (obliqueDir j) * (2 * M) / 8)
    (fun j l => by
      have harg : 2 * Real.pi * (obliqueSite L M j l).val / L
          - 2 * Real.pi / L * groupVelD 2 1 (diagK (obliqueDir j)) l
            * (diagE (obliqueDir j) * (2 * M) / 8) = 0 := by
        have := (hσ0 j).ne'
        by_cases hl : l ∈ obliqueDir j
        · rw [hc j l hl]
          simp only [obliqueSite, hl, ↓reduceIte]
          rw [ZMod.val_natCast_of_lt h2ML, hLr]
          push_cast
          field_simp
          ring
        · rw [hc0 j l hl]
          simp only [obliqueSite, hl, ↓reduceIte]
          rw [ZMod.val_zero]
          simp
      rw [harg, Real.cos_zero]
      exact hγ)
    (fun _ => by positivity)
    (fun j => flatTailD_chart_le hL hM (by linarith [hs3 j]) (by linarith [hs5 j]))
    (fun j => by linarith [hs3 j]) (fun j => by linarith [hs3 j])
    (fun j => by linarith [hs3 j]) (fun j => by linarith [hs3 j])
    (i₀ := ![0, 0, 0, 1])
    (fun j => by
      have := (hσ0 j).ne'
      rw [hc j _ (hi₀ j), abs_of_pos (hcpos j)]
      have e : 2 * Real.pi / (diagE (obliqueDir j) * (M : ℝ))
          * (diagE (obliqueDir j) * (2 * M) / 8
            - (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 20000))
            = Real.pi / 10000 := by
        field_simp
        ring
      rw [e]
      linarith)
    (fun j => by
      have := (hσ0 j).ne'
      rw [hc j _ (hi₀ j), abs_of_pos (hcpos j)]
      have e : 2 * Real.pi / (diagE (obliqueDir j) * (M : ℝ))
          * (diagE (obliqueDir j) * (2 * M) / 8) = Real.pi / 2 := by
        field_simp
        ring
      rw [e]
      linarith)
    (fun j l => by
      have := (hσ0 j).ne'
      by_cases hl : l ∈ obliqueDir j
      · rw [hc j l hl, abs_of_pos (hcpos j)]
        have e : 2 * Real.pi / (diagE (obliqueDir j) * (M : ℝ))
            * (diagE (obliqueDir j) * (2 * M) / 8
              - (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 120000))
              = Real.pi / 60000 := by
          field_simp
          ring
        rw [e]
        linarith
      · rw [hc0 j l hl, abs_zero, zero_mul]
        linarith)
    (fun j l => by
      have := (hσ0 j).ne'
      by_cases hl : l ∈ obliqueDir j
      · rw [hc j l hl, abs_of_pos (hcpos j)]
        have e : 2 * Real.pi / (diagE (obliqueDir j) * (M : ℝ))
            * (diagE (obliqueDir j) * (2 * M) / 8 + diagE (obliqueDir j) * M / 120000
              - diagE (obliqueDir j) * (2 * M) / 8) = Real.pi / 60000 := by
          field_simp
          ring
        rw [e]
        linarith
      · rw [hc0 j l hl, abs_zero, zero_mul]
        linarith)
    (fun j => by
      have e : 220000 / (M : ℝ) / 4 * (1 / 10 ^ 6)
          * (diagE (obliqueDir j) * (2 * M) / 8 + diagE (obliqueDir j) * M / 120000
            - (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 120000))
            = 11 / 12000000 * diagE (obliqueDir j) := by
        field_simp
        ring
      rw [e]
      linarith [hσ5 j])
    (fun j => by
      have e : 220000 / (M : ℝ) / 4 * (1 / 10 ^ 6)
          * (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 20000)
            = 11 / 200 * (4999 / 20000) * diagE (obliqueDir j) := by
        field_simp
        ring
      rw [e]
      linarith [hσ5 j])
    t ht1 ht2

/-- ★★★ **Four resting clocks, two of them reached off the axes, locate the origin from
their tick counts, with numbers.** Three axes, `L = 8M` sites per axis with `M ≥ 10³⁵`,
`J = 2`, `μ = 1`, the Clifford family `σ_x ⊗ σ_i` with `σ_z ⊗ 1`. Four two-level clocks of
rate `220000/M` at the sites `(2M, 0, 0)`, `(2M, 2M, 0)`, `(2M, 2M, 2M)` and `(0, 2M, 0)`.
To each a flat messenger packet goes from the origin, with `10¹⁶` momenta per axis about
`π/4` along each axis of the observer's direction; its speed is `8 √m / √(1 + 8m)` for a
direction of `m` axes: `8/3`, `8√2/√17`, `8√3/5`, `8/3`. Each pointer has the profile
`(27500/M) · trainF` and starts at `(1/12, 0)`; its gate is "not within `π/20000` on every
axis". At any reading times `t j` within `√(1 + 8m) M/120000` of the arrival time
`√(1 + 8m) M/4` there are tick counts `N j`, each of its own flow, such that every point `y`
of space whose distance to each observer's site is that observer's speed times
`N j · 2π/(220000/M)` is within `M/12` of the origin. The nearest observer is `2M` away. -/
theorem torus_oblique_chart_instance {M : ℕ} (hL : L = 8 * M) (hM : 10 ^ 35 ≤ M)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 120000 ≤ t j)
    (ht2 : ∀ j, t j ≤ diagE (obliqueDir j) * (2 * M) / 8
      + diagE (obliqueDir j) * M / 120000) :
    ∃ N : Fin 4 → ℕ,
      (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1)
            (tickClockH (220000 / (M : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => obliqueSite L M j)
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
            trainF_periodic (scaledTrainF_periodic (27500 / (M : ℝ))) contDiff_trainF
            (contDiff_scaledTrainF (27500 / (M : ℝ))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (obliquePacket_ne_zero hM hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (t j) (N j))
      ∧ ∀ y : EuclideanSpace ℝ (Fin 3),
          (∀ j, ‖y - diagPlace (obliqueDir j) (2 * M)‖
            = 8 / diagE (obliqueDir j) * Real.sqrt ((obliqueDir j).card : ℝ)
              * ((N j : ℝ) * (2 * Real.pi / (220000 / (M : ℝ))))) →
          ‖y‖ ≤ (M : ℝ) / 12 := by
  have hMr : (10 ^ 35 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith [show (0 : ℝ) < 10 ^ 35 by positivity]
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hσ0 : ∀ j, 0 < diagE (obliqueDir j) := fun j => diagE_pos _
  have hσ3 : ∀ j, 3 ≤ diagE (obliqueDir j) := fun j => by
    have h1 : (1 : ℝ) ≤ (obliqueDir j).card := by exact_mod_cast (obliqueDir_card j).1
    nlinarith [diagE_sq (obliqueDir j), hσ0 j]
  have hs3 : ∀ j, 3 * (M : ℝ) ≤ diagE (obliqueDir j) * M := fun j =>
    mul_le_mul_of_nonneg_right (hσ3 j) hM0.le
  have hK0 : (0 : ℝ) ≤ 3 / (2 * (M : ℝ)) := by positivity
  have hT : ∀ j : Fin 4, 0 ≤ diagE (obliqueDir j) * (2 * (M : ℝ)) / 8 := fun j => by
    have := hσ0 j
    positivity
  obtain ⟨N, hNb⟩ := torus_oblique_counts hL hM e₁ t ht1 ht2
  refine ⟨N, fun j => (hNb j).1, fun y hy => ?_⟩
  have H := chart_of_arrival_counts (x := (0 : EuclideanSpace ℝ (Fin 3))) hK0
    (groupVelVec 2 1 (diagK (obliqueDir 0)))
    (fun j : Fin 4 => groupVelVec 2 1 (diagK (obliqueDir j)))
    (T₀ := diagE (obliqueDir 0) * (2 * M) / 8)
    (T := fun j => diagE (obliqueDir j) * (2 * M) / 8)
    (fun z => by
      simp only [zero_add, smul_groupVelVec_diag]
      exact oblique_geometry_const hM0 z)
    (c₀ := (N 0 : ℝ) * (2 * Real.pi / (220000 / (M : ℝ))))
    (ta₀ := diagE (obliqueDir 0) * (2 * M) / 8 - diagE (obliqueDir 0) * M / 20000)
    (e₀ := 3 * Real.pi / 2
        * (diagE (obliqueDir 0) * (2 * M) / 8 - diagE (obliqueDir 0) * M / 120000
          - (diagE (obliqueDir 0) * (2 * M) / 8 - diagE (obliqueDir 0) * M / 20000))
      + 7 * Real.pi / (220000 / (M : ℝ)))
    (g₀ := diagE (obliqueDir 0) * (2 * M) / 8
      - (diagE (obliqueDir 0) * (2 * M) / 8 - diagE (obliqueDir 0) * M / 20000))
    (c := fun j => (N j : ℝ) * (2 * Real.pi / (220000 / (M : ℝ))))
    (ta := fun j => diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 20000)
    (e := fun j => 3 * Real.pi / 2
        * (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 120000
          - (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 20000))
      + 7 * Real.pi / (220000 / (M : ℝ)))
    (g := fun j => diagE (obliqueDir j) * (2 * M) / 8
      - (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 20000))
    (hT 0) hT (hNb 0).2 (fun j => (hNb j).2) (by linarith [hs3 0])
    (fun j => by linarith [hs3 j]) le_rfl (fun _ => le_rfl) (y := y)
    (by
      rw [zero_add, smul_groupVelVec_diag, norm_groupVelVec_diag]
      exact hy 0)
    (fun j => by
      rw [zero_add, smul_groupVelVec_diag, norm_groupVelVec_diag]
      exact hy j)
  rw [sub_zero] at H
  -- each observer's term of the bound
  have hA : ∀ j : Fin 4,
      ‖groupVelVec 2 1 (diagK (obliqueDir j))‖
          * (3 * Real.pi / 2
              * (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 120000
                - (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 20000))
            + 7 * Real.pi / (220000 / (M : ℝ))
            + (diagE (obliqueDir j) * (2 * M) / 8
                - (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 20000)))
        * (2 * (diagE (obliqueDir j) * (2 * M) / 8 * ‖groupVelVec 2 1 (diagK (obliqueDir j))‖)
          + ‖groupVelVec 2 1 (diagK (obliqueDir j))‖
            * (3 * Real.pi / 2
                * (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 120000
                  - (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 20000))
              + 7 * Real.pi / (220000 / (M : ℝ))
              + (diagE (obliqueDir j) * (2 * M) / 8
                  - (diagE (obliqueDir j) * (2 * M) / 8
                    - diagE (obliqueDir j) * M / 20000))))
        ≤ 9 / 4000 * (4 + 9 / 4000) * ((obliqueDir j).card : ℝ) * (M : ℝ) ^ 2 := fun j => by
    have hσ := hσ0 j
    have hσne := hσ.ne'
    have hr0 : 0 ≤ Real.sqrt ((obliqueDir j).card : ℝ) := Real.sqrt_nonneg _
    have hr2 : Real.sqrt ((obliqueDir j).card : ℝ) ^ 2 = (obliqueDir j).card :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    rw [norm_groupVelVec_diag]
    generalize Real.sqrt ((obliqueDir j).card : ℝ) = r at hr0 hr2
    have hinv : 8 / diagE (obliqueDir j) ≤ 8 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (hσ3 j)
    have hinv0 : 0 < 8 / diagE (obliqueDir j) := by positivity
    have eΔ : 8 / diagE (obliqueDir j) * r
        * (3 * Real.pi / 2
            * (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 120000
              - (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 20000))
          + 7 * Real.pi / (220000 / (M : ℝ))
          + (diagE (obliqueDir j) * (2 * M) / 8
              - (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 20000)))
        = r * M * (8 * (Real.pi / 16000 + 1 / 20000)
          + 8 / diagE (obliqueDir j) * (7 * Real.pi / 220000)) := by
      field_simp
      ring
    have eT : diagE (obliqueDir j) * (2 * M) / 8 * (8 / diagE (obliqueDir j) * r)
        = 2 * M * r := by
      field_simp
    rw [eΔ, eT]
    have hq : 8 * (Real.pi / 16000 + 1 / 20000)
        + 8 / diagE (obliqueDir j) * (7 * Real.pi / 220000) ≤ 9 / 4000 := by
      have h1 : 8 / diagE (obliqueDir j) * (7 * Real.pi / 220000)
          ≤ 8 / 3 * (7 * Real.pi / 220000) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
      linarith
    have hq0 : 0 ≤ 8 * (Real.pi / 16000 + 1 / 20000)
        + 8 / diagE (obliqueDir j) * (7 * Real.pi / 220000) := by positivity
    generalize 8 * (Real.pi / 16000 + 1 / 20000)
      + 8 / diagE (obliqueDir j) * (7 * Real.pi / 220000) = q at hq hq0
    have hrM : 0 ≤ r * (M : ℝ) := mul_nonneg hr0 hM0.le
    have h1 : r * M * q ≤ r * M * (9 / 4000) := mul_le_mul_of_nonneg_left hq hrM
    have h2 : 2 * (2 * (M : ℝ) * r) + r * M * q ≤ r * M * (4 + 9 / 4000) := by linarith
    calc r * M * q * (2 * (2 * (M : ℝ) * r) + r * M * q)
        ≤ r * M * (9 / 4000) * (r * M * (4 + 9 / 4000)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 9 / 4000 * (4 + 9 / 4000) * (r ^ 2) * (M : ℝ) ^ 2 := by ring
      _ = 9 / 4000 * (4 + 9 / 4000) * ((obliqueDir j).card : ℝ) * (M : ℝ) ^ 2 := by rw [hr2]
  have c0 : ((obliqueDir 0).card : ℝ) = 1 := by norm_num [obliqueDir]
  have c1 : ((obliqueDir 1).card : ℝ) = 2 := by norm_num [obliqueDir]
  have c2 : ((obliqueDir 2).card : ℝ) = 3 := by norm_num [obliqueDir]
  have c3 : ((obliqueDir 3).card : ℝ) = 1 := by norm_num [obliqueDir]
  have h0 := hA 0
  have h1 := hA 1
  have h2 := hA 2
  have h3 := hA 3
  rw [c0] at h0
  rw [c1] at h1
  rw [c2] at h2
  rw [c3] at h3
  have hnum : (33 : ℝ) / 4 * (9 / 4000 * (4 + 9 / 4000)) ≤ 1 / 12 := by norm_num
  refine H.trans ?_
  rw [Fin.sum_univ_four]
  calc 3 / (2 * (M : ℝ)) * _
      ≤ 3 / (2 * (M : ℝ)) * (11 / 2 * (9 / 4000 * (4 + 9 / 4000)) * (M : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hK0
    _ = 33 / 4 * (9 / 4000 * (4 + 9 / 4000)) * M := by
        field_simp
        ring
    _ ≤ 1 / 12 * M := mul_le_mul_of_nonneg_right hnum hM0.le
    _ = (M : ℝ) / 12 := by ring

/-! ### The same in one run -/

/-- The gate of the observer `j`: "the messenger is not within `π/20000` of the clock's site
on every axis", times the clock's quadrature. -/
def obliqueGate (L : ℕ) [NeZero L] (M : ℕ) (j : Fin 4) :
    Matrix (ChartIdx L) (ChartIdx L) ℂ :=
  gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (fun _ : Fin 2 => obliqueSite L M j)
    (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY

/-- The start of the observer `j`'s two carriers: its messenger packet at the origin and its
clock. -/
def obliquePairRay {M : ℕ} (hL : L = 8 * M) (hM : 10 ^ 35 ≤ M) (j : Fin 4) :
    GenArena (ChartIdx L) :=
  prodRay (Projectivization.mk ℂ _ (obliquePacket_ne_zero hM hL j))
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)

/-- **The one run**: the eight carriers of the four observers and their four gated pointers,
on the four-pointer arena, from the product of the four observers' starts with every pointer
at `(1/12, 0)`. -/
def obliqueRun {M : ℕ} (hL : L = 8 * M) (hM : 10 ^ 35 ≤ M) {n : ℕ}
    (e : (ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L) ≃ Fin (n + 1)) (s : ℝ) :
    QuadSigma n :=
  fourCarrierFlow e
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1) (tickClockH (220000 / (M : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1) (tickClockH (220000 / (M : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1) (tickClockH (220000 / (M : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1) (tickClockH (220000 / (M : ℝ))))
    (obliqueGate L M 0) (obliqueGate L M 1) (obliqueGate L M 2) (obliqueGate L M 3)
    (scaledTrainF_periodic (27500 / (M : ℝ))) (scaledTrainF_periodic (27500 / (M : ℝ)))
    (scaledTrainF_periodic (27500 / (M : ℝ))) (scaledTrainF_periodic (27500 / (M : ℝ)))
    (contDiff_scaledTrainF (27500 / (M : ℝ))) (contDiff_scaledTrainF (27500 / (M : ℝ)))
    (contDiff_scaledTrainF (27500 / (M : ℝ))) (contDiff_scaledTrainF (27500 / (M : ℝ))) s
    ((((idxArenaEquiv e (prodRay (prodRay (obliquePairRay hL hM 0) (obliquePairRay hL hM 1))
            (prodRay (obliquePairRay hL hM 2) (obliquePairRay hL hM 3))),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
     ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

/-- ★★★ **The four clocks, two of them reached off the axes, in one run.** The lattice, the
clocks, the messengers, the gates, the profile and the starts of
`torus_oblique_chart_instance`, with the eight carriers one composite carrier and the four
gated pointers the four pointers of one arena (`obliqueRun`). At reading times `t j` within
`√(1 + 8m) M/120000` of `√(1 + 8m) M/4` the four pointers of that one flow line have tick
counts `N j`, and every point `y` of space whose distance to each observer's site is that
observer's speed times `N j · 2π/(220000/M)` is within `M/12` of the origin. -/
theorem torus_oblique_chart_one_arena {M : ℕ} (hL : L = 8 * M) (hM : 10 ^ 35 ≤ M) {n : ℕ}
    (e : (ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L) ≃ Fin (n + 1))
    (t : Fin 4 → ℝ)
    (ht1 : ∀ j, diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 120000 ≤ t j)
    (ht2 : ∀ j, t j ≤ diagE (obliqueDir j) * (2 * M) / 8
      + diagE (obliqueDir j) * M / 120000) :
    ∃ N : Fin 4 → ℕ,
      IsTickCount {x : QuadSigma n | x.1.1.1.2 ∈ readyArc 2}
          {x : QuadSigma n | x.1.1.1.2 ∈ displayArc} (obliqueRun hL hM e) (t 0) (N 0)
        ∧ IsTickCount {x : QuadSigma n | x.1.1.2 ∈ readyArc 2}
          {x : QuadSigma n | x.1.1.2 ∈ displayArc} (obliqueRun hL hM e) (t 1) (N 1)
        ∧ IsTickCount {x : QuadSigma n | x.1.2 ∈ readyArc 2}
          {x : QuadSigma n | x.1.2 ∈ displayArc} (obliqueRun hL hM e) (t 2) (N 2)
        ∧ IsTickCount {x : QuadSigma n | x.2 ∈ readyArc 2}
          {x : QuadSigma n | x.2 ∈ displayArc} (obliqueRun hL hM e) (t 3) (N 3)
        ∧ ∀ y : EuclideanSpace ℝ (Fin 3),
            (∀ j, ‖y - diagPlace (obliqueDir j) (2 * M)‖
              = 8 / diagE (obliqueDir j) * Real.sqrt ((obliqueDir j).card : ℝ)
                * ((N j : ℝ) * (2 * Real.pi / (220000 / (M : ℝ))))) →
            ‖y‖ ≤ (M : ℝ) / 12 := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := (Fin 3 → ZMod L) × (Fin 2 × Fin 2)))
  obtain ⟨N, hN, hY⟩ := torus_oblique_chart_instance (a := a) hL hM
    (Fintype.equivFinOfCardEq ha) t ht1 ht2
  have hD := latticeDiracHam_isHermitian (L := L) cliffordThree 2 1
  have hC := tickClockH_isHermitian (220000 / (M : ℝ))
  have hP := compositeH_isHermitian hD hC
  have hG : ∀ j, (obliqueGate L M j).IsHermitian := fun j =>
    gateOp_isHermitian _ _ _ tickClockY_isHermitian (fun i j hij => absurd rfl hij)
  have hψ := scaledTrainF_lift_zero (27500 / (M : ℝ))
  have key : ∀ j s,
      (coincFlow (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2))
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1)
          (tickClockH (220000 / (M : ℝ))) 0 (obliqueGate L M j)
          trainF_periodic (scaledTrainF_periodic (27500 / (M : ℝ))) contDiff_trainF
          (contDiff_scaledTrainF (27500 / (M : ℝ))) s
          ((idxArenaEquiv (prodIdx (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2)))
            (prodRay (Projectivization.mk ℂ _ (obliquePacket_ne_zero hM hL j))
              (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))).2
        = pshift (freeShift hP (obliqueGate L M j)
            ((scaledTrainF_periodic (27500 / (M : ℝ))).deriv_periodic.lift 0)
            (obliquePairRay hL hM j) s)
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) := fun j s =>
    coincFlow_snd _ _ hD hC Matrix.isHermitian_zero (hG j) trainF_periodic
      (scaledTrainF_periodic (27500 / (M : ℝ))) contDiff_trainF
      (contDiff_scaledTrainF (27500 / (M : ℝ))) s _ _ trainF_lift_zero hψ
  have hrun := fun s => fourCarrier_run e hP hP hP hP (hG 0) (hG 1)
    (G₃ := obliqueGate L M 2) (G₄ := obliqueGate L M 3)
    (scaledTrainF_periodic (27500 / (M : ℝ))) (scaledTrainF_periodic (27500 / (M : ℝ)))
    (scaledTrainF_periodic (27500 / (M : ℝ))) (scaledTrainF_periodic (27500 / (M : ℝ)))
    (contDiff_scaledTrainF (27500 / (M : ℝ))) (contDiff_scaledTrainF (27500 / (M : ℝ)))
    (contDiff_scaledTrainF (27500 / (M : ℝ))) (contDiff_scaledTrainF (27500 / (M : ℝ)))
    (obliquePairRay hL hM 0) (obliquePairRay hL hM 1) (obliquePairRay hL hM 2)
    (obliquePairRay hL hM 3)
    (θ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (χ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ξ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) hψ hψ hψ hψ s
  refine ⟨N, ?_, ?_, ?_, ?_, hY⟩
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma n => x.1.1.1.2) (γ' := obliqueRun hL hM e)
      (fun s _ _ => (key 0 s).trans
        (congrArg (fun x : QuadSigma n => x.1.1.1.2) (hrun s)).symm) (N 0)).1 (hN 0)
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma n => x.1.1.2) (γ' := obliqueRun hL hM e)
      (fun s _ _ => (key 1 s).trans
        (congrArg (fun x : QuadSigma n => x.1.1.2) (hrun s)).symm) (N 1)).1 (hN 1)
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma n => x.1.2) (γ' := obliqueRun hL hM e)
      (fun s _ _ => (key 2 s).trans
        (congrArg (fun x : QuadSigma n => x.1.2) (hrun s)).symm) (N 2)).1 (hN 2)
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma n => x.2) (γ' := obliqueRun hL hM e)
      (fun s _ _ => (key 3 s).trans
        (congrArg (fun x : QuadSigma n => x.2) (hrun s)).symm) (N 3)).1 (hN 3)

end Instance

end CSD.RecordLayer

end
