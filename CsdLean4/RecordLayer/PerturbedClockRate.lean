/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TriangleOpenPreparation
public import CsdLean4.RecordLayer.TransponderRabi
public import CsdLean4.RecordLayer.UnifiedTorusPinnedClock

/-!
# The rate of a clock that its pointers act back on, computed

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447 (RS2, task 8; work package 4). No
new assumption.

Off the fibre where the pointers' profiles vanish, the pointers act back on the clock they
read: the clock's matrix gains the term `c Y`, `Y` the observable the pointers are coupled to
and `c` the sum of the conserved profile values (`hexaRun_fibre`). `fibre6_rate_le` bounds the
effect in the operator norm, with a factor of the run's length squared, and the region of
starts of `torus_family_triangle_robust` shrinks with the run for that reason.

Here the effect is computed for the two-level clock `tickClockH R` read through its quadrature
`tickClockY` with the gate open throughout. The clock stays a clock: its reading is still a
sine, with the rate `Ω = √(R² + 4c²)` and the amplitude `R/Ω`.

* `backActedRate`, `backActedRate_pos`, `backActedRate_sq`, `le_backActedRate`,
  ★ `backActedRate_sub_le`, ★ `le_backActedRate_sub` — `Ω = √(R² + 4c²)`; `c²/R ≤ Ω − R ≤ 2c²/R`
  for `|c| ≤ R/2`;
* ★★★ `arenaObs_tickClockY_perturbed` — **along the free orbit of `tickClockH R + c · Y` from
  the prepared ray, `⟨Y⟩ = (R/Ω) sin(Ω u)`**;
* ★★ `freeShift_tickClock_perturbed` — the displacement of a pointer of strength `z` on that
  orbit is `(−2 z R/Ω²)(1 − cos Ω t)`, exactly, at every time;
* ★★★ `perturbed_clock_count` — **a count at every flow time, on a region that does not
  depend on the time.** A pointer whose angle is `pshift (freeShift …)` along that orbit,
  started at `1/12 + η`, with `|η| ≤ 1/100`, `|c| ≤ R/10` and a strength within a tenth of
  `R/10`: at every `T ≥ 0` it has a count `N` with `|2π N − Ω T| ≤ 2π`;
* ★★ `perturbed_reading_bounds` — the reading `N · 2π/R` against `T`: it exceeds `T` by at
  most `2π/R + 2 (c/R)² T` and, for `|c| ≤ R/2`, by at least `(c/R)² T − 2π/R`. **The
  relative error is fixed by `c/R`; the absolute error grows with the run**: an error of at
  most `B` ticks forces `c² T ≤ 2π (B + 1) R`, so for that the region must shrink as `1/√T`,
  and it need not shrink faster;
* `tickM`, `tickS`, `tickM_mul_self`, `tickS_mul_self`, `tickClock_add_eq`,
  `tickClock_add_eq'`, `tickClock_add_isHermitian`, `idxFreeU_tickClock_add_val`,
  `idxFreeU_tickClock_add_vec`, `inner_tickClockY_re`, `freeShift_congr`, `fibreH6_tickClock`,
  `tickSix_pointer_reading` — the steps;
* `tickSix`, ★★★ `tickClock_six_pointers_uniform` — **the instance, in one flow**: the tick
  clock with six pointers coupled to its quadrature, the flow of the six-pointer arena. From
  every six pointer starts within `1/100` of `(1/12, 0)`, at every flow time `T ≥ 0`, the six
  pointers have counts `N_i` with `|N_i · 2π/R − T| ≤ 2π/R + T/5000`.

## Exact scope

* **The clock alone, at rest, with the gate open throughout.** No carrier moves, there is no
  meeting and no projector "the two clocks are not near" in the pointers' observable. So this
  is not the triangle. The region of `torus_family_triangle_robust` still shrinks as `k⁻²`.
* **What the triangle needs beyond this.** There the observable is that projector times the
  clock's level swap, and the clock's two levels are two masses of a moving carrier. With the
  term `c · (projector) · (swap)` in the matrix, the orbit is not solved: the occupancy
  estimates of the corpus are along the uncoupled orbit only.
* **The count's error is in the perturbed rate `Ω`**, which depends on the start through
  `c`. Read with the rest tick `2π/R`, the reading runs fast by the relative amount
  `Ω/R − 1`, between `(c/R)²` and `2 (c/R)²`. With an error allowed that is fixed in ticks
  while the run grows, the admissible `c` falls as `1/√T` (computed here, both sides); the
  estimate "at least as `1/k`" recorded in BACKLOG #447 was a guess and is replaced by this.
* **Six pointers on one clock**, all with the profile `(R/10) · trainF`. The sum of the six
  conserved profile values is `c`.

References: `specs/BACKLOG.md` #447; `specs/operational-spacetime-architecture.md` (N1, F7);
`specs/unified-record-spacetime-plan.md` (UA-18, UD-370); `RecordLayer/TriangleFibreDrift.lean`
(`hexaRun_fibre`, `fibreH6`); `RecordLayer/TriangleBackReaction.lean` (`fibre6_rate_le`);
`RecordLayer/TriangleOpenPreparation.lean` (`torus_family_triangle_robust`);
`RecordLayer/UnifiedReleasedReading.lean` (`tickClockH`, `tickClockY`, `tickClockVec`,
`arenaObs_tickClockY`); `RecordLayer/TransponderRabi.lean`
(`exp_neg_I_add_smul_of_commute_invol`); `RecordLayer/UnifiedTwoCounts.lean`
(`isSwing_snd_of_abs_shift_sub_le`); `RecordLayer/UnifiedCountAtWrite.lean`
(`IsSwing.exists_tickCount_abs_sub_le`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The perturbed rate -/

/-- **The rate of the clock with the term `c Y` beside its levels**: `√(R² + 4c²)`. -/
def backActedRate (R c : ℝ) : ℝ := Real.sqrt (R ^ 2 + 4 * c ^ 2)

theorem backActedRate_sq (R c : ℝ) : backActedRate R c ^ 2 = R ^ 2 + 4 * c ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem backActedRate_pos {R : ℝ} (hR : 0 < R) (c : ℝ) : 0 < backActedRate R c :=
  Real.sqrt_pos.2 (by positivity)

theorem le_backActedRate (R c : ℝ) : R ≤ backActedRate R c :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg c])

/-- ★ The rate is raised by at most `2c²/R`. -/
theorem backActedRate_sub_le {R : ℝ} (hR : 0 < R) (c : ℝ) :
    backActedRate R c - R ≤ 2 * c ^ 2 / R := by
  have h1 := backActedRate_sq R c
  have h2 := le_backActedRate R c
  rw [le_div_iff₀ hR]
  nlinarith [backActedRate_pos hR c]

/-- ★ The rate is raised by at least `c²/R`, for `|c| ≤ R/2`. -/
theorem le_backActedRate_sub {R c : ℝ} (hR : 0 < R) (hc : |c| ≤ R / 2) :
    c ^ 2 / R ≤ backActedRate R c - R := by
  have h1 := backActedRate_sq R c
  have h2 := le_backActedRate R c
  have hc2 : c ^ 2 ≤ (R / 2) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hc).1]) (abs_le.1 hc).2
  have h3 : backActedRate R c ≤ 2 * R := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith
  rw [div_le_iff₀ hR]
  nlinarith [backActedRate_pos hR c]

/-! ### The clock's matrix with the term `c Y` -/

/-- The clock's matrix with the term `c Y`, less `R/2`: `−(R/2) σ_z + c Y`. -/
def tickM (R c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-((R / 2 : ℝ) : ℂ), Complex.I * (c : ℂ); -(Complex.I * (c : ℂ)), ((R / 2 : ℝ) : ℂ)]

theorem tickM_mul_self (R c : ℝ) :
    tickM R c * tickM R c
      = (((backActedRate R c / 2) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : ((backActedRate R c / 2) ^ 2 : ℝ) = R ^ 2 / 4 + c ^ 2 := by
    rw [div_pow, backActedRate_sq]
    ring
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tickM, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals
    first
      | (ring_nf; done)
      | (ring_nf; rw [Complex.I_sq]; done)
      | (ring_nf; rw [Complex.I_sq]; ring)

theorem tickClock_add_eq (R c : ℝ) :
    tickClockH R + (c : ℂ) • tickClockY
      = ((R / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + tickM R c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tickClockH, tickClockY, tickM] <;> ring


/-- The involution of the perturbed clock: `tickM` over half the rate. -/
def tickS (R c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ((2 / backActedRate R c : ℝ) : ℂ) • tickM R c

theorem tickS_mul_self {R : ℝ} (hR : 0 < R) (c : ℝ) : tickS R c * tickS R c = 1 := by
  have hΩ := (backActedRate_pos hR c).ne'
  rw [tickS, Matrix.smul_mul, Matrix.mul_smul, tickM_mul_self, smul_smul, smul_smul]
  have e : ((2 / backActedRate R c : ℝ) : ℂ) * ((2 / backActedRate R c : ℝ) : ℂ)
      * (((backActedRate R c / 2) ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    field_simp
  rw [e, one_smul]

theorem tickClock_add_eq' {R : ℝ} (hR : 0 < R) (c : ℝ) :
    tickClockH R + (c : ℂ) • tickClockY
      = ((R / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        + ((backActedRate R c / 2 : ℝ) : ℂ) • tickS R c := by
  have hΩ := (backActedRate_pos hR c).ne'
  rw [tickClock_add_eq, tickS, smul_smul]
  have e : ((backActedRate R c / 2 : ℝ) : ℂ) * ((2 / backActedRate R c : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    field_simp
  rw [e, one_smul]

theorem tickClock_add_isHermitian (R c : ℝ) :
    (tickClockH R + (c : ℂ) • tickClockY).IsHermitian :=
  (tickClockH_isHermitian R).add (isHermitian_real_smul tickClockY_isHermitian c)

/-- The propagator of the perturbed clock: a phase times `cos (Ω u/2) − i sin (Ω u/2) S`. -/
theorem idxFreeU_tickClock_add_val {R : ℝ} (hR : 0 < R) (c u : ℝ) :
    (idxFreeU (tickClock_add_isHermitian R c) u).val
      = Complex.exp (-(Complex.I * ((R / 2 * u : ℝ) : ℂ)))
        • (Complex.cos ((backActedRate R c / 2 * u : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
          - (Complex.I * Complex.sin ((backActedRate R c / 2 * u : ℝ) : ℂ)) • tickS R c) := by
  rw [idxFreeU_val]
  have hc : tickS R c * (((R / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      = (((R / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * tickS R c := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  have h := exp_neg_I_add_smul_of_commute_invol hc (tickS_mul_self hR c) (backActedRate R c / 2) u
  rw [← tickClock_add_eq' hR c] at h
  rw [h]
  have e1 : u • ((-Complex.I) • (((R / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
      = algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (-(Complex.I * ((R / 2 * u : ℝ) : ℂ))) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_smul, ← smul_assoc, Complex.real_smul]
    congr 1
    push_cast
    ring
  rw [e1, ← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one,
    ← Complex.exp_eq_exp_ℂ, Matrix.smul_mul, one_mul]


/-! ### The perturbed clock's reading -/

/-- The quadrature at the vector `(x₀ + i y, x₁ − i y)`. -/
theorem inner_tickClockY_re (x₀ x₁ y : ℝ) :
    (inner ℂ (!₂[(x₀ : ℂ) + y * Complex.I, (x₁ : ℂ) - y * Complex.I] : EuclideanSpace ℂ (Fin 2))
      (Matrix.toEuclideanLin tickClockY
        !₂[(x₀ : ℂ) + y * Complex.I, (x₁ : ℂ) - y * Complex.I])).re
      = 2 * y * (x₀ + x₁) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [toEuclideanLin_coord]
  simp [tickClockY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The perturbed propagator on the prepared vector. -/
theorem idxFreeU_tickClock_add_vec {R : ℝ} (hR : 0 < R) (c u : ℝ) :
    Matrix.toEuclideanLin (idxFreeU (tickClock_add_isHermitian R c) u).val tickClockVec
      = Complex.exp (-(Complex.I * ((R / 2 * u : ℝ) : ℂ)))
        • (!₂[((Real.cos (backActedRate R c / 2 * u)
              + 2 * c / backActedRate R c * Real.sin (backActedRate R c / 2 * u) : ℝ) : ℂ)
            + ((R / backActedRate R c * Real.sin (backActedRate R c / 2 * u) : ℝ) : ℂ) * Complex.I,
          ((Real.cos (backActedRate R c / 2 * u)
              - 2 * c / backActedRate R c * Real.sin (backActedRate R c / 2 * u) : ℝ) : ℂ)
            - ((R / backActedRate R c * Real.sin (backActedRate R c / 2 * u) : ℝ) : ℂ)
              * Complex.I] :
          EuclideanSpace ℂ (Fin 2)) := by
  rw [idxFreeU_tickClock_add_val hR]
  ext i
  fin_cases i
  · simp [tickS, tickM, tickClockVec]
    linear_combination (-(2 * (c : ℂ) / (backActedRate R c : ℂ)
      * Complex.sin ((backActedRate R c : ℂ) / 2 * u))) * Complex.I_sq
  · simp [tickS, tickM, tickClockVec]
    linear_combination (2 * (c : ℂ) / (backActedRate R c : ℂ)
      * Complex.sin ((backActedRate R c : ℂ) / 2 * u)) * Complex.I_sq


/-- ★★★ **The perturbed clock's reading is a sine with the perturbed rate.** Along the free
orbit of `tickClockH R + c · tickClockY` from the prepared ray,
`⟨Y⟩ = (R/Ω) sin(Ω u)`, `Ω = √(R² + 4c²)`. -/
theorem arenaObs_tickClockY_perturbed {R : ℝ} (hR : 0 < R) (c u : ℝ) :
    arenaObs tickClockY (arenaKick (idxFreeU (tickClock_add_isHermitian R c) u)
      (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero))
      = R / backActedRate R c * Real.sin (backActedRate R c * u) := by
  have hU : ((idxFreeU (tickClock_add_isHermitian R c) u).val)ᴴ
      * (idxFreeU (tickClock_add_isHermitian R c) u).val = 1 := by
    have hmem := (idxFreeU (tickClock_add_isHermitian R c) u).property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
  rw [arenaKick_mk _ tickClockVec_ne_zero, arenaObs_mk_eq_inner,
    Matrix.norm_toEuclideanLin_of_isom hU tickClockVec]
  have hn : ‖tickClockVec‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [tickClockVec]
    norm_num
  have hφ : (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((R / 2 * u : ℝ) : ℂ))))
      * Complex.exp (-(Complex.I * ((R / 2 * u : ℝ) : ℂ))) = 1 := by
    rw [Complex.conj_mul', Complex.norm_exp]
    simp
  rw [hn, idxFreeU_tickClock_add_vec hR, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, hφ, one_mul, inner_tickClockY_re]
  have h2 : Real.sin (backActedRate R c * u)
      = 2 * Real.sin (backActedRate R c / 2 * u) * Real.cos (backActedRate R c / 2 * u) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  rw [h2]
  ring

/-- ★★ **The displacement of a pointer on the perturbed clock**, exactly:
`(−2 z R/Ω²)(1 − cos Ω t)`. -/
theorem freeShift_tickClock_perturbed {R : ℝ} (hR : 0 < R) (c z t : ℝ) :
    freeShift (tickClock_add_isHermitian R c) tickClockY z
        (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero) t
      = -2 * z * R / backActedRate R c ^ 2 * (1 - Real.cos (backActedRate R c * t)) := by
  have hΩ := (backActedRate_pos hR c).ne'
  rw [freeShift]
  simp only [arenaObs_tickClockY_perturbed hR]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hΩ, integral_sin,
    mul_zero, Real.cos_zero, smul_eq_mul]
  field_simp


/-! ### A count at every time, on a region that does not depend on the time -/

/-- The displacement along the free orbit of a matrix depends on the matrix only. -/
theorem freeShift_congr {ν : Type*} [Fintype ν] [DecidableEq ν] {H H' : Matrix ν ν ℂ}
    (h : H = H') (hH : H.IsHermitian) (hH' : H'.IsHermitian) (G : Matrix ν ν ℂ) (z : ℝ)
    (p : GenArena ν) (t : ℝ) : freeShift hH G z p t = freeShift hH' G z p t := by
  subst h
  rfl

/-- ★★★ **The perturbed clock's pointer has a count at every flow time.** A pointer whose
angle is `pshift (freeShift Y z′ p t)` along the free orbit of `tickClockH R + c · Y` from the
prepared ray, started at `1/12 + η`. If `|η| ≤ 1/100`, `|c| ≤ R/10` and `z′` is within `R/100`
of `−R/10`, then at every `T ≥ 0` it has a count `N` with `|2π N − Ω T| ≤ 2π`,
`Ω = √(R² + 4c²)`. The three conditions do not involve `T`. -/
theorem perturbed_clock_count {R : ℝ} (hR : 0 < R) {c z' η : ℝ} {X : Type*} {π : X → KTorus}
    {γ : ℝ → X} {θ : KTorus}
    (hπ : ∀ t, π (γ t) = pshift (freeShift (tickClock_add_isHermitian R c) tickClockY z'
      (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero) t) θ)
    (hθ1 : θ.1 = ((1 / 12 + η : ℝ) : AddCircle (1 : ℝ)))
    (hη : |η| ≤ 1 / 100) (hc : |c| ≤ R / 10) (hz : |z' - -(R / 10)| ≤ R / 100) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ N : ℕ, IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ T N
      ∧ |(N : ℝ) * (2 * Real.pi) - backActedRate R c * T| ≤ 2 * Real.pi := by
  have hΩ := backActedRate_pos hR c
  have hΩ2 := backActedRate_sq R c
  have hc2 : c ^ 2 ≤ (R / 10) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hc).1]) (abs_le.1 hc).2
  have hz' := abs_le.1 hz
  have hΩ20 : 0 < backActedRate R c ^ 2 := by positivity
  have hAl : 43 / 250 ≤ -2 * z' * R / backActedRate R c ^ 2 := by
    rw [le_div_iff₀ hΩ20]
    nlinarith
  have hAu : -2 * z' * R / backActedRate R c ^ 2 ≤ 11 / 50 := by
    rw [div_le_iff₀ hΩ20]
    nlinarith
  have hq : rep ((((1 / 12 : ℝ) : CircleFibre)), θ.2).1 = 1 / 12 :=
    rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  have hη0 := abs_nonneg η
  have hsw := isSwing_snd_of_abs_shift_sub_le (Y := Unit)
    (γ := fun t => ((), π (γ t))) (q := ((((1 / 12 : ℝ) : CircleFibre)), θ.2))
    (σ := fun t => η + freeShift (tickClock_add_isHermitian R c) tickClockY z'
      (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero) t)
    (R := backActedRate R c) (A := -2 * z' * R / backActedRate R c ^ 2) (δ := |η|) (T := T) hΩ
    (by linarith) hη0
    (fun t _ _ => by
      show π (γ t) = _
      rw [hπ t, pshift_eq_of_start hθ1])
    (fun t _ _ => by
      rw [freeShift_tickClock_perturbed hR, add_sub_cancel_right])
    (by rw [hq]; linarith) (by rw [hq]; linarith) (by rw [hq]; linarith)
    (by rw [hq]; linarith)
  obtain ⟨N, hN, hb⟩ := hsw.exists_tickCount_abs_sub_le hT
  exact ⟨N, hN, hb⟩

/-- ★★ **The reading of the perturbed clock against the flow time.** A count `N` with
`|2π N − Ω T| ≤ 2π`, read with the rest tick `2π/R`: the reading exceeds `T` by at most
`2π/R + 2 (c/R)² T`, and by at least `−2π/R`; for `|c| ≤ R/2` by at least
`(c/R)² T − 2π/R`. -/
theorem perturbed_reading_bounds {R : ℝ} (hR : 0 < R) {c T : ℝ} (hT : 0 ≤ T) {N : ℕ}
    (hb : |(N : ℝ) * (2 * Real.pi) - backActedRate R c * T| ≤ 2 * Real.pi) :
    (N : ℝ) * (2 * Real.pi / R) - T ≤ 2 * Real.pi / R + 2 * (c / R) ^ 2 * T
      ∧ -(2 * Real.pi / R) ≤ (N : ℝ) * (2 * Real.pi / R) - T
      ∧ (|c| ≤ R / 2 → (c / R) ^ 2 * T - 2 * Real.pi / R ≤ (N : ℝ) * (2 * Real.pi / R) - T) := by
  have hb' := abs_le.1 hb
  have h1 := backActedRate_sub_le hR c
  have h2 := le_backActedRate R c
  have e1 : (N : ℝ) * (2 * Real.pi / R) - T
      = ((N : ℝ) * (2 * Real.pi) - backActedRate R c * T) / R
        + (backActedRate R c - R) * T / R := by
    field_simp
    ring
  have e2 : 2 * (c / R) ^ 2 * T = 2 * c ^ 2 / R * T / R := by
    field_simp
  have e3 : (c / R) ^ 2 * T = c ^ 2 / R * T / R := by
    field_simp
  have a1 : ((N : ℝ) * (2 * Real.pi) - backActedRate R c * T) / R ≤ 2 * Real.pi / R :=
    div_le_div_of_nonneg_right hb'.2 hR.le
  have a2 : -(2 * Real.pi / R) ≤ ((N : ℝ) * (2 * Real.pi) - backActedRate R c * T) / R := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right hb'.1 hR.le
  have a3 : (backActedRate R c - R) * T / R ≤ 2 * c ^ 2 / R * T / R :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hT) hR.le
  have a4 : 0 ≤ (backActedRate R c - R) * T / R :=
    div_nonneg (mul_nonneg (by linarith) hT) hR.le
  refine ⟨by rw [e1, e2]; linarith, by rw [e1]; linarith, fun hc => ?_⟩
  have a5 : c ^ 2 / R * T / R ≤ (backActedRate R c - R) * T / R :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_backActedRate_sub hR hc) hT) hR.le
  rw [e1, e3]
  linarith

/-! ### The instance: six pointers on one tick clock, in one flow -/

theorem fibreH6_tickClock (R a b c d u v : ℝ) :
    fibreH6 (tickClockH R) tickClockY tickClockY tickClockY tickClockY tickClockY tickClockY
        a b c d u v
      = tickClockH R + ((a + b + c + d + u + v : ℝ) : ℂ) • tickClockY := by
  simp only [fibreH6, fibreH]
  push_cast
  simp only [add_smul]
  abel

/-- **The run of the tick clock with six pointers coupled to its quadrature**, the flow of the
six-pointer arena, from the prepared ray and any six pointer angles. Each pointer has the
profile `(R/10) · trainF`. -/
def tickSix (R : ℝ) (θ ψ χ ξ ζ η : KTorus) (s : ℝ) : HexaSigma 1 :=
  sixCoupledFlow
    (Matrix.reindex (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (tickClockH R))
    (Matrix.reindex (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) tickClockY)
    (Matrix.reindex (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) tickClockY)
    (Matrix.reindex (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) tickClockY)
    (Matrix.reindex (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) tickClockY)
    (Matrix.reindex (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) tickClockY)
    (Matrix.reindex (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) tickClockY)
    (scaledTrainF_periodic (R / 10)) (scaledTrainF_periodic (R / 10))
    (scaledTrainF_periodic (R / 10))
    (scaledTrainF_periodic (R / 10)) (scaledTrainF_periodic (R / 10))
    (scaledTrainF_periodic (R / 10))
    (contDiff_scaledTrainF (R / 10)) (contDiff_scaledTrainF (R / 10))
    (contDiff_scaledTrainF (R / 10))
    (contDiff_scaledTrainF (R / 10)) (contDiff_scaledTrainF (R / 10))
    (contDiff_scaledTrainF (R / 10)) s
    ((((((idxArenaEquiv (Equiv.refl (Fin 2))
        (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero), θ), ψ), χ), ξ), ζ), η)

/-- One pointer of `tickSix`: its count and its reading. -/
theorem tickSix_pointer_reading {R : ℝ} (hR : 0 < R) {a b c d u v z' η : ℝ}
    (ha : |a| ≤ R / 1000) (hb : |b| ≤ R / 1000) (hc : |c| ≤ R / 1000) (hd : |d| ≤ R / 1000)
    (hu : |u| ≤ R / 1000) (hv : |v| ≤ R / 1000) (hz : |z' - -(R / 10)| ≤ R / 100)
    (hη : |η| ≤ 1 / 100) {X : Type*} {π : X → KTorus} {γ : ℝ → X} {θ : KTorus}
    (hF : (fibreH6 (tickClockH R) tickClockY tickClockY tickClockY tickClockY tickClockY
      tickClockY a b c d u v).IsHermitian)
    (hπ : ∀ t, π (γ t) = pshift (freeShift hF tickClockY z'
      (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero) t) θ)
    (hθ1 : θ.1 = ((1 / 12 + η : ℝ) : AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 ≤ T) :
    ∃ N : ℕ, IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ T N
      ∧ |(N : ℝ) * (2 * Real.pi / R) - T| ≤ 2 * Real.pi / R + T / 5000 := by
  have hsum : |a + b + c + d + u + v| ≤ 6 * (R / 1000) := by
    have a1 := abs_le.1 ha
    have a2 := abs_le.1 hb
    have a3 := abs_le.1 hc
    have a4 := abs_le.1 hd
    have a5 := abs_le.1 hu
    have a6 := abs_le.1 hv
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨N, hN, hb'⟩ := perturbed_clock_count hR (c := a + b + c + d + u + v) (π := π)
    (γ := γ) (θ := θ)
    (fun t => by
      rw [hπ t, freeShift_congr (fibreH6_tickClock R a b c d u v) hF
        (tickClock_add_isHermitian R _)])
    hθ1 hη (by linarith) hz hT
  obtain ⟨r1, r2, -⟩ := perturbed_reading_bounds hR hT hb'
  refine ⟨N, hN, ?_⟩
  have hsq : ((a + b + c + d + u + v) / R) ^ 2 ≤ (6 / 1000) ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have := sq_le_sq' (by linarith [(abs_le.1 hsum).1]) (abs_le.1 hsum).2
    nlinarith
  have hT' : 2 * ((a + b + c + d + u + v) / R) ^ 2 * T ≤ T / 5000 := by nlinarith
  have hπ0 := Real.pi_pos
  have hpos : 0 ≤ 2 * Real.pi / R := by positivity
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **Six pointers on one tick clock, in one flow, on a region that does not shrink.** The
tick clock of rate `R > 0` with six pointers coupled to its quadrature. From every six pointer
starts within `1/100` of `(1/12, 0)`, in both angles, at every flow time `T ≥ 0`, each of the
six pointers has a count `N` with `|N · 2π/R − T| ≤ 2π/R + T/5000`. The region depends neither
on `T` nor on `R`. -/
theorem tickClock_six_pointers_uniform {R : ℝ} (hR : 0 < R) {θ ψ χ ξ ζ η : KTorus}
    (hθ : NearStart (1 / 100) θ) (hψ : NearStart (1 / 100) ψ) (hχ : NearStart (1 / 100) χ)
    (hξ : NearStart (1 / 100) ξ) (hζ : NearStart (1 / 100) ζ) (hη : NearStart (1 / 100) η)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ N₁ N₂ N₃ N₄ N₅ N₆ : ℕ,
      (IsTickCount {x : HexaSigma 1 | x.1.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma 1 | x.1.1.1.1.1.2 ∈ displayArc} (tickSix R θ ψ χ ξ ζ η) T N₁
        ∧ |(N₁ : ℝ) * (2 * Real.pi / R) - T| ≤ 2 * Real.pi / R + T / 5000)
      ∧ (IsTickCount {x : HexaSigma 1 | x.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma 1 | x.1.1.1.1.2 ∈ displayArc} (tickSix R θ ψ χ ξ ζ η) T N₂
        ∧ |(N₂ : ℝ) * (2 * Real.pi / R) - T| ≤ 2 * Real.pi / R + T / 5000)
      ∧ (IsTickCount {x : HexaSigma 1 | x.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma 1 | x.1.1.1.2 ∈ displayArc} (tickSix R θ ψ χ ξ ζ η) T N₃
        ∧ |(N₃ : ℝ) * (2 * Real.pi / R) - T| ≤ 2 * Real.pi / R + T / 5000)
      ∧ (IsTickCount {x : HexaSigma 1 | x.1.1.2 ∈ readyArc 2}
          {x : HexaSigma 1 | x.1.1.2 ∈ displayArc} (tickSix R θ ψ χ ξ ζ η) T N₄
        ∧ |(N₄ : ℝ) * (2 * Real.pi / R) - T| ≤ 2 * Real.pi / R + T / 5000)
      ∧ (IsTickCount {x : HexaSigma 1 | x.1.2 ∈ readyArc 2}
          {x : HexaSigma 1 | x.1.2 ∈ displayArc} (tickSix R θ ψ χ ξ ζ η) T N₅
        ∧ |(N₅ : ℝ) * (2 * Real.pi / R) - T| ≤ 2 * Real.pi / R + T / 5000)
      ∧ (IsTickCount {x : HexaSigma 1 | x.2 ∈ readyArc 2}
          {x : HexaSigma 1 | x.2 ∈ displayArc} (tickSix R θ ψ χ ξ ζ η) T N₆
        ∧ |(N₆ : ℝ) * (2 * Real.pi / R) - T| ≤ 2 * Real.pi / R + T / 5000) := by
  obtain ⟨η₁, x₁, hη₁, hx₁, hθ1, hθ2⟩ := hθ
  obtain ⟨η₂, x₂, hη₂, hx₂, hψ1, hψ2⟩ := hψ
  obtain ⟨η₃, x₃, hη₃, hx₃, hχ1, hχ2⟩ := hχ
  obtain ⟨η₄, x₄, hη₄, hx₄, hξ1, hξ2⟩ := hξ
  obtain ⟨η₅, x₅, hη₅, hx₅, hζ1, hζ2⟩ := hζ
  obtain ⟨η₆, x₆, hη₆, hx₆, hη1, hη2⟩ := hη
  have hg0 : (0 : ℝ) < R / 10 := by positivity
  have hgabs : |R / 10| ≤ R / 10 := (abs_of_pos hg0).le
  have aθ := scaledTrainF_near (g := R / 10) hθ2 hgabs hx₁.le
  have aψ := scaledTrainF_near (g := R / 10) hψ2 hgabs hx₂.le
  have aχ := scaledTrainF_near (g := R / 10) hχ2 hgabs hx₃.le
  have aξ := scaledTrainF_near (g := R / 10) hξ2 hgabs hx₄.le
  have aζ := scaledTrainF_near (g := R / 10) hζ2 hgabs hx₅.le
  have aη := scaledTrainF_near (g := R / 10) hη2 hgabs hx₆.le
  have e1 : R / 10 * (1 / 100) = R / 1000 := by ring
  have e2 : R / 10 * (7 * (1 / 100)) ≤ R / 100 := by linarith
  have hH := tickClockH_isHermitian R
  have hY := tickClockY_isHermitian
  have hF := fibreH6_isHermitian hH hY hY hY hY hY hY
    ((scaledTrainF_periodic (R / 10)).lift θ.2) ((scaledTrainF_periodic (R / 10)).lift ψ.2)
    ((scaledTrainF_periodic (R / 10)).lift χ.2) ((scaledTrainF_periodic (R / 10)).lift ξ.2)
    ((scaledTrainF_periodic (R / 10)).lift ζ.2) ((scaledTrainF_periodic (R / 10)).lift η.2)
  have hrun := fun t => hexaRun_fibre (Equiv.refl (Fin 2)) hH hY hY hY hY hY hY
    (scaledTrainF_periodic (R / 10)) (scaledTrainF_periodic (R / 10))
    (scaledTrainF_periodic (R / 10))
    (scaledTrainF_periodic (R / 10)) (scaledTrainF_periodic (R / 10))
    (scaledTrainF_periodic (R / 10))
    (contDiff_scaledTrainF (R / 10)) (contDiff_scaledTrainF (R / 10))
    (contDiff_scaledTrainF (R / 10))
    (contDiff_scaledTrainF (R / 10)) (contDiff_scaledTrainF (R / 10))
    (contDiff_scaledTrainF (R / 10))
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero) θ ψ χ ξ ζ η hF t
  have key : ∀ {π : HexaSigma 1 → KTorus} {φ : KTorus} {z' η' : ℝ},
      (∀ t, π (tickSix R θ ψ χ ξ ζ η t) = pshift (freeShift hF tickClockY z'
        (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero) t) φ) →
      φ.1 = ((1 / 12 + η' : ℝ) : AddCircle (1 : ℝ)) → |z' - -(R / 10)| ≤ R / 10 * (7 * (1 / 100)) →
      |η'| < 1 / 100 →
      ∃ N : ℕ, IsTickCount {x : HexaSigma 1 | π x ∈ readyArc 2}
          {x : HexaSigma 1 | π x ∈ displayArc} (tickSix R θ ψ χ ξ ζ η) T N
        ∧ |(N : ℝ) * (2 * Real.pi / R) - T| ≤ 2 * Real.pi / R + T / 5000 :=
    fun hπ hφ hz hη' => tickSix_pointer_reading hR (e1 ▸ aθ.1) (e1 ▸ aψ.1) (e1 ▸ aχ.1)
      (e1 ▸ aξ.1) (e1 ▸ aζ.1) (e1 ▸ aη.1) (hz.trans e2) hη'.le hF hπ hφ hT
  obtain ⟨N₁, h₁⟩ := key (π := fun x : HexaSigma 1 => x.1.1.1.1.1.2)
    (fun t => congrArg (fun x : HexaSigma 1 => x.1.1.1.1.1.2) (hrun t)) hθ1 aθ.2.2 hη₁
  obtain ⟨N₂, h₂⟩ := key (π := fun x : HexaSigma 1 => x.1.1.1.1.2)
    (fun t => congrArg (fun x : HexaSigma 1 => x.1.1.1.1.2) (hrun t)) hψ1 aψ.2.2 hη₂
  obtain ⟨N₃, h₃⟩ := key (π := fun x : HexaSigma 1 => x.1.1.1.2)
    (fun t => congrArg (fun x : HexaSigma 1 => x.1.1.1.2) (hrun t)) hχ1 aχ.2.2 hη₃
  obtain ⟨N₄, h₄⟩ := key (π := fun x : HexaSigma 1 => x.1.1.2)
    (fun t => congrArg (fun x : HexaSigma 1 => x.1.1.2) (hrun t)) hξ1 aξ.2.2 hη₄
  obtain ⟨N₅, h₅⟩ := key (π := fun x : HexaSigma 1 => x.1.2)
    (fun t => congrArg (fun x : HexaSigma 1 => x.1.2) (hrun t)) hζ1 aζ.2.2 hη₅
  obtain ⟨N₆, h₆⟩ := key (π := fun x : HexaSigma 1 => x.2)
    (fun t => congrArg (fun x : HexaSigma 1 => x.2) (hrun t)) hη1 aη.2.2 hη₆
  exact ⟨N₁, N₂, N₃, N₄, N₅, N₆, h₁, h₂, h₃, h₄, h₅, h₆⟩


end CSD.RecordLayer

end
