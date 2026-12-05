/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusChart
public import CsdLean4.RecordLayer.TorusArrivalInstance

/-!
# Four resting clocks locate the origin of a three-dimensional lattice, with numbers

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, fourth brick: values for
statement S1 of [`specs/unified-m7-feasibility.md`](../../specs/unified-m7-feasibility.md)
§5, obligations UO-17 and UO-29, link L3 of the skeleton for `d = 3`. No new assumption
beyond those of UD-313 and UD-314.

`RecordLayer/UnifiedTorusChart.lean` (`torus_resting_chart`) locates the origin from the
tick counts of a family of resting observers under hypotheses on the lattice, the packets,
the gates and the times. This module exhibits one family of values in three dimensions that
meets all of them, and evaluates the bound.

* `sq_div_four_le_one_sub_cos` — `1 − cos δ ≥ δ²/4` for `|δ| ≤ 1`;
* `latticeED_axis`, ★ `groupVelD_axis`, `groupVelVec_axis`, `norm_groupVelVec_axis`,
  `smul_groupVelVec_axis` — for `J = 2`, `μ = 1` the momentum `π/4` along one axis has
  energy `3` and velocity `8/3` along that axis and `0` along the others;
* `abs_angleZD_axis_le` — the window of `n` momenta per axis from the mode `M` of one axis,
  for `L = 8M`;
* `flatTailD_fin_three`, ★★ `flatTailD_chart_le` — the tail of the flat packet in three
  dimensions; with `M ≥ 10³⁵`, `10¹⁶` momenta per axis and half-angle `π/60000` it is at
  most `10⁻⁶` up to the flow time `2M`;
* `chartSpinor`, `chartSpinor_fixed`, `star_chartSpinor_dotProduct` — a spinor for
  `cliffordThree`;
* ★ `chart_geometry_const` — the sites `2M`, `4M` of the first axis and `2M` of the second
  and third have the geometry constant `3/(2M)`;
* `chartAx`, `chartDist`, `chartDist_bounds`, `chartPacket_ne_zero`;
* ★★★ `torus_resting_chart_instance` — **the instance.** `L = 8M`, `M ≥ 10³⁵`: four clocks
  of rate `220000/M` at those sites, four messengers from the origin at the speed `8/3`,
  gates of width `π/20000`. There are tick counts `N j`, each of its own flow, such that
  every point of `EuclideanSpace ℝ (Fin 3)` whose distance to each clock's site is
  `(8/3) · N j · 2π/(220000/M)` is within `M/16` of the origin. The nearest clock is `2M`
  away.

## Exact scope

* **Four flows, not one run.** Each observer has its own flow, arena and start
  (`torus_resting_chart`). One arena for all four is not built.
* **The messengers go along the axes.** Each has momentum `π/4` on one axis and `0` on the
  others, so all four speeds are `8/3` and the gate is closed along one axis only. The
  instance does not exercise an arrival at an angle (UD-313 covers it with hypotheses) or
  the lattice's direction term (UD-207).
* **The sizes are those of crude constants.** `M ≥ 10³⁵` sites and `10¹⁶` momenta per axis
  come from the bound `1/(1 − cos δ)` on a packet's tail and from the reading error
  `(3π/2)(t_b − t_a)`. They are not estimates of anything physical, and no smaller lattice
  is shown to fail.
* **The accuracy is `M/16` against distances `2M` and `4M`**, about three parts in a
  hundred of the nearest distance. It is one family, not a limit: nothing here lets the
  accuracy improve.
* **Supplied by the arena:** the clocks' sites, the speed `8/3`, the rate `220000/M`, the
  constant `3/(2M)`. Read: the four counts. By its test this is not UO-29.
* **The clocks do not hop** (UD-314). **A point with the read distances is supposed**, not
  shown to exist. **One fibre for each pointer** (`θ₂ = 0`, where the profiles vanish), from
  product rays, and one start `(1/12, 0)`: a null set. All times are flow times (UA-7), and
  each reading window has the width `M/20000`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-18, UO-17, UO-29, UD-243, UD-313, UD-314,
UD-315, UD-316); `specs/unified-m7-feasibility.md` (§5 S1);
`RecordLayer/UnifiedTorusChart.lean` (`torus_resting_chart`, `groupVelVec`);
`RecordLayer/TorusArrivalInstance.lean` (`flatPacketD_ne_zero`, the two-dimensional
instance); `RecordLayer/TorusArrivalExhibit.lean` (`arrivalFibre`);
`CV/DiracLatticeD.lean` (`cliffordThree`); `CV/DiracAnisotropy.lean` (`groupVelD`,
`latticeED_sq`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Numbers -/

/-- For `|δ| ≤ 1`, `1 − cos δ ≥ δ²/4`. -/
theorem sq_div_four_le_one_sub_cos {δ : ℝ} (hδ : |δ| ≤ 1) : δ ^ 2 / 4 ≤ 1 - Real.cos δ := by
  have h := (abs_le.1 (Real.cos_bound hδ)).2
  have h4 : |δ| ^ 4 ≤ |δ| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) hδ (by norm_num)
  rw [sq_abs] at h4
  nlinarith

section Axis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The energy at the momentum `π/4` along one axis, for `J = 2`, `μ = 1`, is `3`. -/
theorem latticeED_axis (i : ι) : latticeED 2 1 (Pi.single i (Real.pi / 4)) = 3 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : latticeED 2 1 (Pi.single i (Real.pi / 4)) ^ 2 = 9 := by
    rw [latticeED_sq, Finset.sum_eq_single i (fun l _ hl => by
      rw [Pi.single_eq_of_ne hl, Real.sin_zero]; ring) (fun hi => absurd (Finset.mem_univ i) hi),
      Pi.single_eq_same, Real.sin_pi_div_four]
    nlinarith [h2]
  exact (sq_eq_sq₀ (latticeED_nonneg _ _ _) (by norm_num)).1 (by rw [hsq]; norm_num)

/-- ★ The group velocity at the momentum `π/4` along the axis `i`, for `J = 2`, `μ = 1`, is
`8/3` along `i` and `0` along the other axes. -/
theorem groupVelD_axis (i : ι) :
    groupVelD 2 1 (Pi.single i (Real.pi / 4)) = Pi.single i (8 / 3 : ℝ) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  funext l
  simp only [groupVelD, sinS, latticeED_axis]
  by_cases hl : l = i
  · subst hl
    rw [Pi.single_eq_same, Pi.single_eq_same, Real.sin_pi_div_four, Real.cos_pi_div_four]
    nlinarith [h2]
  · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, Real.sin_zero]
    ring

/-- The group velocity as a vector, along one axis. -/
theorem groupVelVec_axis (i : ι) :
    groupVelVec 2 1 (Pi.single i (Real.pi / 4)) = EuclideanSpace.single i (8 / 3 : ℝ) := by
  rw [groupVelVec, groupVelD_axis]
  rfl

theorem norm_groupVelVec_axis (i : ι) :
    ‖groupVelVec 2 1 (Pi.single i (Real.pi / 4))‖ = 8 / 3 := by
  rw [groupVelVec_axis]
  exact (PiLp.norm_single 2 (fun _ : ι => ℝ) i (8 / 3 : ℝ)).trans
    (Real.norm_of_nonneg (by norm_num))

/-- The place reached along the axis `i` in the time `3d/8` is the site `d` of that axis. -/
theorem smul_groupVelVec_axis (i : ι) (d : ℝ) :
    (3 * d / 8) • groupVelVec 2 1 (Pi.single i (Real.pi / 4)) = EuclideanSpace.single i d := by
  rw [groupVelVec_axis]
  ext l
  by_cases hl : l = i
  · subst hl
    simp
    ring
  · simp [hl]

end Axis

/-! ### The window, the tail, the spinor and the geometry constant -/

section Window

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}

/-- The momenta of a window of `n` per axis that starts at the mode `M` of the axis `i` are
within `n · 2π/L` of `π/4` along `i` and of `0` along the others, for `L = 8M`. -/
theorem abs_angleZD_axis_le {M : ℕ} (hL : L = 8 * M) (hM : 0 < M) (i : ι) (n : ℕ) :
    ∀ m ∈ boxWindowD (Pi.single i (M : ℤ)) (fun _ : ι => n), ∀ j,
      |angleZD L m j - (Pi.single i (Real.pi / 4) : ι → ℝ) j| ≤ n * (2 * Real.pi / L) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hLr : (L : ℝ) = 8 * M := by rw [hL, Nat.cast_mul]; norm_num
  intro m hm j
  have hmj := Fintype.mem_piFinset.1 hm j
  simp only [Finset.mem_Ico] at hmj
  have hk : (Pi.single i (Real.pi / 4) : ι → ℝ) j
      = 2 * Real.pi * (((Pi.single i (M : ℤ) : ι → ℤ) j : ℤ) : ℝ) / L := by
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_same, hLr]
      push_cast
      field_simp
      ring
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
      simp
  have hd0 : (0 : ℝ) ≤ (m j : ℝ) - (((Pi.single i (M : ℤ) : ι → ℤ) j : ℤ) : ℝ) :=
    sub_nonneg.2 (by exact_mod_cast hmj.1)
  have hd1 : (m j : ℝ) - (((Pi.single i (M : ℤ) : ι → ℤ) j : ℤ) : ℝ) ≤ n := by
    have h' : (m j : ℝ) < (((Pi.single i (M : ℤ) : ι → ℤ) j : ℤ) : ℝ) + n := by
      exact_mod_cast hmj.2
    linarith
  have hc0 : 0 ≤ 2 * Real.pi / (L : ℝ) := by positivity
  show |2 * Real.pi * (m j : ℝ) / L - (Pi.single i (Real.pi / 4) : ι → ℝ) j| ≤ _
  rw [hk, ← sub_div, ← mul_sub, abs_of_nonneg (by positivity)]
  calc 2 * Real.pi * ((m j : ℝ) - (((Pi.single i (M : ℤ) : ι → ℤ) j : ℤ) : ℝ)) / L
      = 2 * Real.pi / L * ((m j : ℝ) - (((Pi.single i (M : ℤ) : ι → ℤ) j : ℤ) : ℝ)) := by
        ring
    _ ≤ 2 * Real.pi / L * n := mul_le_mul_of_nonneg_left hd1 hc0
    _ = n * (2 * Real.pi / L) := by ring

end Window

/-- The tail of the flat packet with `n` momenta per axis of width `n · 2π/L`, `J = 2`,
`μ = 1`, in three dimensions, with the sides `cos δ`. -/
theorem flatTailD_fin_three (L : ℕ) (n : ℕ) (δ τ : ℝ) :
    flatTailD L 2 1 (fun _ : Fin 3 => n) (fun _ => n * (2 * Real.pi / L))
        (fun _ => Real.cos δ) τ
      = 3 * ((1 / (n : ℝ) + 4 * (2 * Real.pi / L) ^ 2
          + τ * (2 * Real.pi / L) ^ 2 * (68 * n + 36)) / (1 - Real.cos δ)) := by
  simp only [flatTailD, alignDefect, windowStepErrD, Fin.sum_univ_three, abs_two]
  ring

/-- With `L = 8M`, `M ≥ 10³⁵`, `10¹⁶` momenta per axis and the half-angle `π/60000`, that
tail is at most `10⁻⁶` up to the flow time `2M`. -/
theorem flatTailD_chart_le {L M : ℕ} (hL : L = 8 * M) (hM : 10 ^ 35 ≤ M) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 * M) :
    flatTailD L 2 1 (fun _ : Fin 3 => 10 ^ 16) (fun _ => (10 ^ 16 : ℕ) * (2 * Real.pi / L))
        (fun _ => Real.cos (Real.pi / 60000)) τ ≤ 1 / 10 ^ 6 := by
  have hMr : (10 ^ 35 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith [show (0 : ℝ) < 10 ^ 35 by positivity]
  have hLr : (L : ℝ) = 8 * M := by rw [hL, Nat.cast_mul]; norm_num
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hh : 2 * Real.pi / (L : ℝ) * M = Real.pi / 4 := by
    rw [hLr]
    field_simp
    ring
  have hcos := sq_div_four_le_one_sub_cos (δ := Real.pi / 60000)
    (by rw [abs_of_pos (by positivity)]; linarith)
  have hδ2 : (27 : ℝ) / 10 ^ 10 ≤ (Real.pi / 60000) ^ 2 := by
    rw [div_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [flatTailD_fin_three]
  push_cast
  generalize 2 * Real.pi / (L : ℝ) = x at hh ⊢
  have hpos : 0 < x := by
    by_contra hx
    rw [not_lt] at hx
    nlinarith
  have h5 : x * 10 ^ 35 ≤ x * M := mul_le_mul_of_nonneg_left hMr hpos.le
  have hs : x ≤ 1 / 10 ^ 35 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h6 : τ * x ^ 2 ≤ 2 * x := by
    calc τ * x ^ 2 ≤ 2 * M * x ^ 2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg x)
      _ = 2 * (x * M) * x := by ring
      _ ≤ 2 * x := by rw [hh]; nlinarith
  have h60 : 0 ≤ τ * x ^ 2 := by positivity
  have h7 : τ * x ^ 2 * (68 * 10 ^ 16 + 36) ≤ 2 * (1 / 10 ^ 35) * (68 * 10 ^ 16 + 36) :=
    mul_le_mul_of_nonneg_right (h6.trans (by linarith)) (by positivity)
  have h8 : x ^ 2 ≤ 1 / 10 ^ 35 := by
    have : x ^ 2 ≤ x := by nlinarith [show (1 : ℝ) / 10 ^ 35 ≤ 1 by norm_num]
    linarith
  have hden : (0 : ℝ) < 1 - Real.cos (Real.pi / 60000) := by
    have : (0 : ℝ) < 27 / 10 ^ 10 := by positivity
    linarith
  rw [← mul_div_assoc, div_le_iff₀ hden]
  have hnum : 3 * (1 / (10 : ℝ) ^ 16 + 4 * x ^ 2 + τ * x ^ 2 * (68 * 10 ^ 16 + 36))
      ≤ 4 / 10 ^ 16 := by
    have e1 : (2 : ℝ) * (1 / 10 ^ 35) * (68 * 10 ^ 16 + 36) ≤ 2 / 10 ^ 17 := by norm_num
    have e2 : (4 : ℝ) * (1 / 10 ^ 35) ≤ 1 / 10 ^ 17 := by norm_num
    have e3 : (3 : ℝ) * (1 / 10 ^ 16 + 1 / 10 ^ 17 + 2 / 10 ^ 17) ≤ 4 / 10 ^ 16 := by norm_num
    linarith
  have hlow : (4 : ℝ) / 10 ^ 16 ≤ 1 / 10 ^ 6 * (27 / 10 ^ 10 / 4) := by norm_num
  have hmono : (1 : ℝ) / 10 ^ 6 * (27 / 10 ^ 10 / 4)
      ≤ 1 / 10 ^ 6 * (1 - Real.cos (Real.pi / 60000)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-! ### The spinor of the three-axis family -/

/-- The spinor of the instance: the first of the four components. -/
def chartSpinor : Fin 2 × Fin 2 → ℂ := Pi.single (0, 0) 1

theorem chartSpinor_fixed :
    (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ chartSpinor = chartSpinor := by
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [chartSpinor, Matrix.mulVec, dotProduct, pauli, diracSz, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Pi.single_apply]

theorem star_chartSpinor_dotProduct : star chartSpinor ⬝ᵥ chartSpinor = 1 := by
  simp [chartSpinor, dotProduct, Pi.single_apply]

/-! ### The geometry constant of the four places -/

/-- ★ **The four places are in general position, with the constant `3/(2M)`**: the sites
`2M` and `4M` of the first axis and `2M` of the second and of the third. -/
theorem chart_geometry_const {M : ℝ} (hM : 0 < M) (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ ≤ 3 / (2 * M)
      * (|⟪z, EuclideanSpace.single (0 : Fin 3) (2 * M) - EuclideanSpace.single 0 (2 * M)⟫|
        + |⟪z, EuclideanSpace.single (0 : Fin 3) (4 * M) - EuclideanSpace.single 0 (2 * M)⟫|
        + |⟪z, EuclideanSpace.single (1 : Fin 3) (2 * M) - EuclideanSpace.single 0 (2 * M)⟫|
        + |⟪z, EuclideanSpace.single (2 : Fin 3) (2 * M)
            - EuclideanSpace.single 0 (2 * M)⟫|) := by
  have hn : ‖z‖ ≤ |z 0| + |z 1| + |z 2| := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2), sq_abs (z 0),
      sq_abs (z 1), sq_abs (z 2), mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1)),
      mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 2)),
      mul_nonneg (abs_nonneg (z 1)) (abs_nonneg (z 2))]
  simp only [inner_sub_right, EuclideanSpace.inner_single_right, conj_trivial, sub_self,
    inner_zero_right, abs_zero, zero_add]
  have e1 : |4 * M * z 0 - 2 * M * z 0| = 2 * M * |z 0| := by
    rw [show 4 * M * z 0 - 2 * M * z 0 = 2 * M * z 0 by ring, abs_mul,
      abs_of_pos (by positivity)]
  have e2 : |2 * M * z 1 - 2 * M * z 0| = 2 * M * |z 1 - z 0| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  have e3 : |2 * M * z 2 - 2 * M * z 0| = 2 * M * |z 2 - z 0| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  rw [e1, e2, e3]
  have t1 : |z 1| ≤ |z 1 - z 0| + |z 0| := by
    have := abs_add_le (z 1 - z 0) (z 0)
    rwa [sub_add_cancel] at this
  have t2 : |z 2| ≤ |z 2 - z 0| + |z 0| := by
    have := abs_add_le (z 2 - z 0) (z 0)
    rwa [sub_add_cancel] at this
  have e4 : 3 / (2 * M) * (2 * M * |z 0| + 2 * M * |z 1 - z 0| + 2 * M * |z 2 - z 0|)
      = 3 * (|z 0| + |z 1 - z 0| + |z 2 - z 0|) := by
    field_simp
  rw [e4]
  linarith [abs_nonneg (z 1 - z 0), abs_nonneg (z 2 - z 0)]

/-! ### The instance -/

/-- The axis of each of the four observers: two on the first axis, one on each other. -/
def chartAx : Fin 4 → Fin 3 := ![0, 0, 1, 2]

/-- The site of each observer along its axis: `2M`, `4M`, `2M`, `2M`. -/
def chartDist (M : ℕ) : Fin 4 → ℕ := ![2 * M, 4 * M, 2 * M, 2 * M]

theorem chartDist_bounds (M : ℕ) (j : Fin 4) : 2 * M ≤ chartDist M j ∧ chartDist M j ≤ 4 * M := by
  fin_cases j <;> simp [chartDist] <;> omega

section Instance

variable {L : ℕ} [NeZero L] {a : ℕ}

/-- The messenger packet of the instance along the axis `i` is not zero. -/
theorem chartPacket_ne_zero {M : ℕ} (hL : L = 8 * M) (hM : 10 ^ 35 ≤ M) (i : Fin 3) :
    (WithLp.toLp 2 (packetD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1 chartSpinor
      (boxWindowD (Pi.single i (M : ℤ)) (fun _ : Fin 3 => 10 ^ 16))
      (unitAmpD L 2 1 (flatAmpD (Pi.single i (M : ℤ)) (fun _ : Fin 3 => 10 ^ 16))) 0) :
        EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))) ≠ 0 :=
  flatPacketD_ne_zero cliffordThree chartSpinor_fixed star_chartSpinor_dotProduct one_pos _
    (fun _ => by positivity) (fun _ => by
      have : 10 ^ 16 < 10 ^ 35 := by norm_num
      omega)

/-- ★★★ **Four resting clocks locate the origin of a three-dimensional lattice from their
tick counts, with numbers.** Three axes, `L = 8M` sites per axis with `M ≥ 10³⁵`, `J = 2`,
`μ = 1`, the Clifford family `σ_x ⊗ σ_i` with `σ_z ⊗ 1`. Four observers: two-level clocks of
rate `220000/M` at the sites `2M` and `4M` of the first axis and `2M` of the second and of
the third. To each a flat messenger packet goes from the origin, with `10¹⁶` momenta per
axis about `π/4` along the observer's axis, at the speed `8/3`. Each observer's pointer has
the profile `(27500/M) · trainF` and starts at `(1/12, 0)`; its gate is "not within
`π/20000` on every axis". At any reading times `t j` with
`3d_j/8 − M/40000 ≤ t j ≤ 3d_j/8 + M/40000`, `d_j` the observer's site, there are tick
counts `N j`, each of its own flow, such that every point `y` of space whose distance to
each observer's site is `(8/3) · N j · 2π/(220000/M)` is within `M/16` of the origin. The
nearest observer is `2M` away. -/
theorem torus_resting_chart_instance {M : ℕ} (hL : L = 8 * M) (hM : 10 ^ 35 ≤ M)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, 3 * (chartDist M j : ℝ) / 8 - M / 40000 ≤ t j)
    (ht2 : ∀ j, t j ≤ 3 * (chartDist M j : ℝ) / 8 + M / 40000) :
    ∃ N : Fin 4 → ℕ,
      (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1)
            (tickClockH (220000 / (M : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => (Pi.single (chartAx j) ((chartDist M j : ℕ) : ZMod L) :
                Fin 3 → ZMod L))
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
            trainF_periodic (scaledTrainF_periodic (27500 / (M : ℝ))) contDiff_trainF
            (contDiff_scaledTrainF (27500 / (M : ℝ))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (chartPacket_ne_zero hL hM (chartAx j)))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (t j) (N j))
      ∧ ∀ y : EuclideanSpace ℝ (Fin 3),
          (∀ j, ‖y - EuclideanSpace.single (chartAx j) (chartDist M j : ℝ)‖
            = 8 / 3 * ((N j : ℝ) * (2 * Real.pi / (220000 / (M : ℝ))))) →
          ‖y‖ ≤ (M : ℝ) / 16 := by
  have hMr : (10 ^ 35 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith [show (0 : ℝ) < 10 ^ 35 by positivity]
  have hMn : 0 < M := by exact_mod_cast hM0
  have hLr : (L : ℝ) = 8 * M := by rw [hL, Nat.cast_mul]; norm_num
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hd1 : ∀ j, 2 * (M : ℝ) ≤ chartDist M j := fun j => by
    exact_mod_cast (chartDist_bounds M j).1
  have hd2 : ∀ j, (chartDist M j : ℝ) ≤ 4 * M := fun j => by
    exact_mod_cast (chartDist_bounds M j).2
  have hdL : ∀ j, chartDist M j < L := fun j => by
    have := (chartDist_bounds M j).2
    omega
  have hγ : Real.cos (Real.pi / 60000) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / 60000)
      (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : 0 < (Real.pi / 60000) ^ 2 / 4 := by positivity
    linarith
  have hc : ∀ j : Fin 4, 2 * Real.pi / L
      * groupVelD 2 1 (Pi.single (chartAx j) (Real.pi / 4)) (chartAx j)
        = 2 * Real.pi / (3 * M) := fun j => by
    rw [groupVelD_axis, Pi.single_eq_same, hLr]
    field_simp
  have hc0 : ∀ (j : Fin 4) (l : Fin 3), l ≠ chartAx j → 2 * Real.pi / L
      * groupVelD 2 1 (Pi.single (chartAx j) (Real.pi / 4)) l = 0 := fun j l hl => by
    rw [groupVelD_axis, Pi.single_eq_of_ne hl, mul_zero]
  have hcpos : (0 : ℝ) < 2 * Real.pi / (3 * M) := by positivity
  obtain ⟨N, hN, hY⟩ := torus_resting_chart (O := Fin 4) e₁ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := 1) one_pos
    (G₁ := fun _ => 0) (fun _ => Matrix.isHermitian_zero) trainF_periodic
    (scaledTrainF_periodic (27500 / (M : ℝ))) contDiff_trainF
    (contDiff_scaledTrainF (27500 / (M : ℝ)))
    (fun j => (Pi.single (chartAx j) (M : ℤ) : Fin 3 → ℤ))
    (Nw := fun _ _ => 10 ^ 16) (fun _ _ => by positivity)
    (fun _ _ => by
      have : 10 ^ 16 < 10 ^ 35 := by norm_num
      omega)
    (fun j => (Pi.single (chartAx j) (Real.pi / 4) : Fin 3 → ℝ))
    (wk := fun _ _ => ((10 ^ 16 : ℕ) : ℝ) * (2 * Real.pi / L)) (fun _ _ => by positivity)
    (fun j => abs_angleZD_axis_le hL hMn (chartAx j) (10 ^ 16))
    (fun j => chartPacket_ne_zero hL hM (chartAx j))
    (θ := fun _ => arrivalFibre)
    (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (fun _ => trainF_lift_zero) (fun _ => scaledTrainF_lift_zero _)
    (R := fun _ => 220000 / (M : ℝ)) (fun _ => by positivity)
    (fun _ => by rw [scaledTrainF_deriv_lift_zero]; ring)
    (fun _ => rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩)
    (fun j => (Pi.single (chartAx j) ((chartDist M j : ℕ) : ZMod L) : Fin 3 → ZMod L))
    (w := fun _ _ => Real.pi / 20000) (δ := fun _ _ => Real.pi / 60000)
    (fun _ _ => by positivity) (fun _ _ => hγ) (fun _ _ => by linarith)
    (fun _ _ => by linarith)
    (ε := fun _ => 1 / 10 ^ 6)
    (ta := fun j => 3 * (chartDist M j : ℝ) / 8 - 3 * M / 20000)
    (tb := fun j => 3 * (chartDist M j : ℝ) / 8 - M / 40000)
    (tc := fun j => 3 * (chartDist M j : ℝ) / 8 + M / 40000)
    (T := fun j => 3 * (chartDist M j : ℝ) / 8)
    (fun j l => by
      have harg : 2 * Real.pi
            * ((Pi.single (chartAx j) ((chartDist M j : ℕ) : ZMod L) : Fin 3 → ZMod L) l).val / L
          - 2 * Real.pi / L * groupVelD 2 1 (Pi.single (chartAx j) (Real.pi / 4)) l
            * (3 * (chartDist M j : ℝ) / 8) = 0 := by
        by_cases hl : l = chartAx j
        · subst hl
          rw [hc j, Pi.single_eq_same, ZMod.val_natCast_of_lt (hdL j), hLr]
          field_simp
          ring
        · rw [hc0 j l hl, Pi.single_eq_of_ne hl, ZMod.val_zero]
          simp
      rw [harg, Real.cos_zero]
      exact hγ)
    (fun _ => by positivity)
    (fun j => flatTailD_chart_le hL hM (by linarith [hd1 j]) (by linarith [hd2 j]))
    (fun j => by linarith [hd1 j]) (fun j => by linarith) (fun j => by linarith)
    (fun j => by linarith) (i₀ := chartAx)
    (fun j => by
      rw [hc j, abs_of_pos hcpos]
      have e : 2 * Real.pi / (3 * (M : ℝ))
          * (3 * (chartDist M j : ℝ) / 8 - (3 * (chartDist M j : ℝ) / 8 - 3 * M / 20000))
            = Real.pi / 10000 := by
        field_simp
        ring
      rw [e]
      linarith)
    (fun j => by
      rw [hc j, abs_of_pos hcpos]
      have e : 2 * Real.pi / (3 * (M : ℝ)) * (3 * (chartDist M j : ℝ) / 8)
          = Real.pi / 4 * ((chartDist M j : ℝ) / M) := by
        field_simp
        ring
      have h4 : (chartDist M j : ℝ) / M ≤ 4 := by
        rw [div_le_iff₀ hM0]
        exact hd2 j
      rw [e]
      nlinarith)
    (fun j l => by
      by_cases hl : l = chartAx j
      · subst hl
        rw [hc j, abs_of_pos hcpos]
        have e : 2 * Real.pi / (3 * (M : ℝ))
            * (3 * (chartDist M j : ℝ) / 8 - (3 * (chartDist M j : ℝ) / 8 - M / 40000))
              = Real.pi / 60000 := by
          field_simp
          ring
        rw [e]
        linarith
      · rw [hc0 j l hl, abs_zero, zero_mul]
        linarith)
    (fun j l => by
      by_cases hl : l = chartAx j
      · subst hl
        rw [hc j, abs_of_pos hcpos]
        have e : 2 * Real.pi / (3 * (M : ℝ))
            * (3 * (chartDist M j : ℝ) / 8 + M / 40000 - 3 * (chartDist M j : ℝ) / 8)
              = Real.pi / 60000 := by
          field_simp
          ring
        rw [e]
        linarith
      · rw [hc0 j l hl, abs_zero, zero_mul]
        linarith)
    (fun j => by
      have e : 220000 / (M : ℝ) / 4 * (1 / 10 ^ 6)
          * (3 * (chartDist M j : ℝ) / 8 + M / 40000 - (3 * (chartDist M j : ℝ) / 8 - M / 40000))
            = 11 / 4000000 := by
        field_simp
        ring
      rw [e]
      norm_num)
    (fun j => by
      have e : 220000 / (M : ℝ) / 4 * (1 / 10 ^ 6)
          * (3 * (chartDist M j : ℝ) / 8 - 3 * M / 20000)
            = 11 / 200 * (3 / 8 * ((chartDist M j : ℝ) / M) - 3 / 20000) := by
        field_simp
        ring
      have h4 : (chartDist M j : ℝ) / M ≤ 4 := by
        rw [div_le_iff₀ hM0]
        exact hd2 j
      rw [e]
      linarith)
    (0 : Fin 4) (K := 3 / (2 * (M : ℝ))) (by positivity)
    (fun z => by
      simp only [smul_groupVelVec_axis]
      rw [Fin.sum_univ_four]
      have e0 : EuclideanSpace.single (chartAx 0) ((chartDist M 0 : ℕ) : ℝ)
          = EuclideanSpace.single (0 : Fin 3) (2 * (M : ℝ)) := by simp [chartAx, chartDist]
      have e1 : EuclideanSpace.single (chartAx 1) ((chartDist M 1 : ℕ) : ℝ)
          = EuclideanSpace.single (0 : Fin 3) (4 * (M : ℝ)) := by simp [chartAx, chartDist]
      have e2 : EuclideanSpace.single (chartAx 2) ((chartDist M 2 : ℕ) : ℝ)
          = EuclideanSpace.single (1 : Fin 3) (2 * (M : ℝ)) := by simp [chartAx, chartDist]
      have e3 : EuclideanSpace.single (chartAx 3) ((chartDist M 3 : ℕ) : ℝ)
          = EuclideanSpace.single (2 : Fin 3) (2 * (M : ℝ)) := by simp [chartAx, chartDist]
      rw [e0, e1, e2, e3]
      exact chart_geometry_const hM0 z)
    t ht1 ht2
  refine ⟨N, hN, fun y hy => ?_⟩
  have H := hY y (fun j => by
    rw [smul_groupVelVec_axis, norm_groupVelVec_axis]
    exact hy j)
  simp only [norm_groupVelVec_axis] at H
  have g0 : ((chartDist M 0 : ℕ) : ℝ) = 2 * M := by simp [chartDist]
  have g1 : ((chartDist M 1 : ℕ) : ℝ) = 4 * M := by simp [chartDist]
  have g2 : ((chartDist M 2 : ℕ) : ℝ) = 2 * M := by simp [chartDist]
  have g3 : ((chartDist M 3 : ℕ) : ℝ) = 2 * M := by simp [chartDist]
  have hR : 7 * Real.pi / (220000 / (M : ℝ)) = 7 * Real.pi * M / 220000 := by
    field_simp
  rw [Fin.sum_univ_four, g0, g1, g2, g3, hR] at H
  have hq0 : 0 ≤ 8 / 3 * (3 * Real.pi / 2 * ((M : ℝ) / 8000) + 7 * Real.pi * M / 220000
      + 3 * M / 20000) := by positivity
  have hq1 : 8 / 3 * (3 * Real.pi / 2 * ((M : ℝ) / 8000) + 7 * Real.pi * M / 220000
      + 3 * M / 20000) ≤ 9 / 4000 * M := by
    have hπM : Real.pi * M ≤ 3.15 * M := mul_le_mul_of_nonneg_right (by linarith) hM0.le
    linarith
  have key : 3 / (2 * (M : ℝ))
      * (8 / 3 * (3 * Real.pi / 2 * ((M : ℝ) / 8000) + 7 * Real.pi * M / 220000
          + 3 * M / 20000)
        * (18 * M + 4 * (8 / 3 * (3 * Real.pi / 2 * ((M : ℝ) / 8000)
          + 7 * Real.pi * M / 220000 + 3 * M / 20000)))) ≤ (M : ℝ) / 16 := by
    generalize 8 / 3 * (3 * Real.pi / 2 * ((M : ℝ) / 8000) + 7 * Real.pi * M / 220000
      + 3 * M / 20000) = q at hq0 hq1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hq1 hq1 hq0 (by positivity : (0 : ℝ) ≤ 9 / 4000 * M),
      mul_le_mul_of_nonneg_right hq1 hM0.le]
  refine H.trans (le_trans (le_of_eq ?_) key)
  ring

end Instance

end CSD.RecordLayer

end
