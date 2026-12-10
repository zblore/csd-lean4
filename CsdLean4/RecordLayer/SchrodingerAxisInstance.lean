/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SchrodingerAxisRun
public import CsdLean4.RecordLayer.UnifiedTorusMovingClockInstance

/-!
# The route on the Schrödinger carrier, with values: its own counts are rejected

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, forty-fifth brick: values for
`torus_schr_axis_reading` and `schr_spread_rejects` (UD-355), so a run of the route on the
comparison carrier of UO-18's dispersion comparison. No new assumption.

The lattice of UD-321: three axes, `L = 65536 Q` sites per axis, `Q ≥ 10⁴⁰`, hop `J = 2`. The
messenger is a flat Schrödinger packet of `10²⁰` momenta per axis from the angle
`x_m = 5π/32768` on the first axis, started at the origin, with the speed `c = 4 sin x_m`. The
two clocks are flat Schrödinger devices of `10²⁰` momenta per axis from `x_d = 3π/32768`, speed
`v = 4 sin x_d`, rest energies `0` and `16/Q`, started `7680 Q` and `10240 Q` sites ahead: the
places of the moving group's clocks `0` and `4` (`movPlaces Q`), `2560 Q` apart. The pointer is
UD-328's: profile `(16/(10 Q)) trainF`, start `(1/12, 0)`, gate "not within `π/20000`", box
tolerance `π/60000`.

* `schrXm`, `schrXd`, `schrC`, `schrV` and ★★ `schr_speed_bounds` — `0 < c − v`,
  `2.4 (c − v) ≤ c ≤ 2.6 (c − v)`, `c ≤ 2/1000`, `7/10⁴ ≤ c − v`: the ratio `c/(c − v)` is
  `5/2` within the lattice's corrections;
* ★★ `schrFlatTail_inst_le` — the tail of each carrier is at most `10⁻¹⁰` up to `2·10⁷ Q`.

The run itself is `torus_schr_route_rejected`.

## Exact scope

* **Two runs, one for each clock on the axis.** The other three clocks of the moving group are
  not run; the five-clock check needs only these two.
* **The readings are the counts times the rest tick `2π/(16/Q)`, scaled by `c`** so that the
  messenger has the speed `1` in the chart's unit (sites). The places are the fabric's,
  uncontracted (UO-28).
* **One configuration**, not a family; flow times (UA-7); the fibres where both profiles vanish.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The speeds -/

/-- The messenger's angle on the first axis: `5π/32768`. -/
def schrXm : ℝ := 5 * Real.pi / 32768

/-- The clocks' angle on the first axis: `3π/32768`. -/
def schrXd : ℝ := 3 * Real.pi / 32768

/-- The messenger's speed `c = 2J sin x_m`, `J = 2`. -/
def schrC : ℝ := 2 * 2 * Real.sin schrXm

/-- The clocks' speed `v = 2J sin x_d`, `J = 2`. -/
def schrV : ℝ := 2 * 2 * Real.sin schrXd

/-- ★★ **The speeds**: `0 < c − v`, `2.4 (c − v) ≤ c ≤ 2.6 (c − v)`, `0 < c ≤ 2/1000` and
`7/10⁴ ≤ c − v`. -/
theorem schr_speed_bounds :
    0 < schrC - schrV ∧ 24 / 10 * (schrC - schrV) ≤ schrC ∧ schrC ≤ 26 / 10 * (schrC - schrV)
      ∧ 0 < schrC ∧ schrC ≤ 2 / 1000 ∧ 7 / 10 ^ 4 ≤ schrC - schrV := by
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  have hd0 : 0 < schrXd := by unfold schrXd; positivity
  have hm0 : 0 < schrXm := by unfold schrXm; positivity
  have hmd : schrXm = 5 / 3 * schrXd := by unfold schrXm schrXd; ring
  have hd1 : schrXd ≤ 3 / 10 ^ 4 := by unfold schrXd; linarith
  have hd1' : 28 / 10 ^ 5 ≤ schrXd := by unfold schrXd; linarith
  have hd2 : schrXd ^ 3 ≤ 9 / 10 ^ 8 * schrXd := by
    have : schrXd ^ 2 ≤ (3 / 10 ^ 4) ^ 2 := pow_le_pow_left₀ hd0.le hd1 2
    nlinarith
  have hm2 : schrXm ^ 3 ≤ 5 / 10 ^ 7 * schrXd := by
    rw [hmd]
    have : schrXd ^ 2 ≤ (3 / 10 ^ 4) ^ 2 := pow_le_pow_left₀ hd0.le hd1 2
    nlinarith
  have sd1 := Real.sin_le hd0.le
  have sd2 := Real.sin_gt_sub_cube hd0
  have sm1 := Real.sin_le hm0.le
  have sm2 := Real.sin_gt_sub_cube hm0
  unfold schrC schrV
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The kinetic energy's tail bound for one carrier of the instance. -/
theorem schrFlatTail_inst_le {L Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ 2 * 10 ^ 7 * Q) :
    schrFlatTail L 2 (fun _ : Fin 3 => 10 ^ 20)
        (fun _ => ((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L))
        (fun _ => Real.cos (Real.pi / 60000)) T ≤ 1 / 10 ^ 10 := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have hLr : (L : ℝ) = 65536 * Q := by rw [hL, Nat.cast_mul]; norm_num
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  have hx0 : 0 < 2 * Real.pi / (L : ℝ) := by rw [hLr]; positivity
  have hxQ : 2 * Real.pi / (L : ℝ) * Q = Real.pi / 32768 := by
    rw [hLr]
    field_simp
    ring
  have hxs : 2 * Real.pi / (L : ℝ) ≤ 1 / 10 ^ 44 := by
    rw [le_div_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_left hQr hx0.le
    linarith
  have hxT : 2 * Real.pi / (L : ℝ) * T ≤ 2000 := by
    have := mul_le_mul_of_nonneg_left hT hx0.le
    nlinarith
  have hcos : (3 / 60000 : ℝ) ^ 2 / 4 ≤ 1 - Real.cos (Real.pi / 60000) := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / 60000)
      (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : (3 / 60000 : ℝ) ^ 2 ≤ (Real.pi / 60000) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    linarith
  have hden : 0 < 1 - Real.cos (Real.pi / 60000) := lt_of_lt_of_le (by norm_num) hcos
  have hterm : (1 / ((10 ^ 20 : ℕ) : ℝ) + |T| * (2 * Real.pi / L * (2 * |(2 : ℝ)|
        * (((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L) + 2 * Real.pi / L))))
        / (1 - Real.cos (Real.pi / 60000)) ≤ 3 / 10 ^ 11 := by
    rw [div_le_iff₀ hden, abs_of_nonneg hT0, abs_two]
    have hc20 : ((10 ^ 20 : ℕ) : ℝ) = 10 ^ 20 := by norm_num
    rw [hc20]
    have e : T * (2 * Real.pi / L * (2 * 2 * (10 ^ 20 * (2 * Real.pi / L) + 2 * Real.pi / L)))
        = 4 * (2 * Real.pi / L * T) * ((10 ^ 20 + 1) * (2 * Real.pi / L)) := by ring
    rw [e]
    have h1 : (10 ^ 20 + 1) * (2 * Real.pi / (L : ℝ)) ≤ (10 ^ 20 + 1) * (1 / 10 ^ 44) :=
      mul_le_mul_of_nonneg_left hxs (by positivity)
    have h2 := mul_le_mul hxT h1 (by positivity) (by norm_num)
    nlinarith
  unfold schrFlatTail
  rw [Fin.sum_univ_three]
  linarith

/-! ### The carriers -/

section Carriers

variable {L : ℕ} [NeZero L]

/-- The messenger's window: from `5 Q` on the first axis, from `0` on the others. -/
def schrMessLo (Q : ℕ) : Fin 3 → ℤ := fun i => if i = 0 then ((5 * Q : ℕ) : ℤ) else 0

/-- The clocks' window: from `3 Q` on the first axis, from `0` on the others. -/
def schrClockLo (Q : ℕ) : Fin 3 → ℤ := fun i => if i = 0 then ((3 * Q : ℕ) : ℤ) else 0

/-- The angles of a window's lower corner. -/
def schrAngles (L : ℕ) (lo : Fin 3 → ℤ) : Fin 3 → ℝ := fun j => 2 * Real.pi * ((lo j : ℤ) : ℝ) / L

omit [NeZero L] in
theorem schrAngles_zero {Q n : ℕ} (hL : L = 65536 * Q) (hQ : 0 < Q) :
    schrAngles L (fun i => if i = 0 then ((n * Q : ℕ) : ℤ) else 0) 0
      = 2 * Real.pi * n / 65536 := by
  have hLr : (L : ℝ) = 65536 * Q := by rw [hL, Nat.cast_mul]; norm_num
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  simp only [schrAngles, hLr]
  push_cast
  field_simp

omit [NeZero L] in
theorem schrAngles_ne {lo : Fin 3 → ℤ} (h : ∀ i, i ≠ 0 → lo i = 0) {i : Fin 3} (hi : i ≠ 0) :
    schrAngles L lo i = 0 := by
  simp [schrAngles, h i hi]

/-- The messenger's internal space: one level of energy `0`. -/
theorem schrMess_internal :
    (0 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ (fun _ => (1 : ℂ)) = ((0 : ℝ) : ℂ) • (fun _ => (1 : ℂ))
      ∧ ∑ a : Fin 1, star ((fun _ => (1 : ℂ)) a) * (fun _ => (1 : ℂ)) a = 1 := by
  constructor
  · funext i
    simp
  · simp

/-- A flat Schrödinger packet with a unit internal spinor is not zero. -/
theorem schrPacketD_flat_ne_zero {S : Type*} [Fintype S] (J μ : ℝ)
    {u : S → ℂ} (hn : ∑ a, star (u a) * u a = 1) (lo : Fin 3 → ℤ) {N : Fin 3 → ℕ}
    (hN : ∀ j, 0 < N j) (hNL : ∀ j, N j < L) :
    (WithLp.toLp 2 (schrPacketD (L := L) J μ u (boxWindowD lo N)
      (schrUnitAmp L (flatAmpD lo N)) 0) : EuclideanSpace ℂ ((Fin 3 → ZMod L) × S)) ≠ 0 := by
  intro h
  rw [WithLp.toLp_eq_zero] at h
  obtain ⟨-, hD⟩ := noWrapD_distinctD_of_box (L := L) (W := boxWindowD lo N) (lo := lo)
    (fun m hm j => by
      have a := (Fintype.mem_piFinset.1 hm) j
      have b := hNL j
      simp only [Finset.mem_Ico] at a
      omega)
  have hnorm := chainInnerD_schrPacketD_unitAmp (L := L) J μ hn hD (flatAmpD lo N) 0
  rw [sum_flatAmpD_sq lo hN, h] at hnorm
  simp [chainInnerD] at hnorm

/-- The flat Schrödinger device is not zero. -/
theorem schrDevice_flat_ne_zero (J μ₀ μ₁ : ℝ) (lo : Fin 3 → ℤ) {N : Fin 3 → ℕ}
    (hN : ∀ j, 0 < N j) (hNL : ∀ j, N j < L) :
    (WithLp.toLp 2 (schrDevice (L := L) J μ₀ μ₁ (boxWindowD lo N)
      (schrUnitAmp L (flatAmpD lo N)) 0) : EuclideanSpace ℂ ((Fin 3 → ZMod L) × Fin 2)) ≠ 0 := by
  intro h
  obtain ⟨-, hD⟩ := noWrapD_distinctD_of_box (L := L) (W := boxWindowD lo N) (lo := lo)
    (fun m hm j => by
      have a := (Fintype.mem_piFinset.1 hm) j
      have b := hNL j
      simp only [Finset.mem_Ico] at a
      omega)
  have hn0 : ∑ a, star ((Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) a)
      * (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) a = 1 := by
    simp [Fin.sum_univ_two]
  have hnorm := chainInnerD_schrPacketD_unitAmp (L := L) J μ₀ hn0 hD (flatAmpD lo N) 0
  rw [sum_flatAmpD_sq lo hN] at hnorm
  have h2 := re_chainInnerD_schrPacket_level (L := L) J μ₀ μ₁ (boxWindowD lo N)
    (schrUnitAmp L (flatAmpD lo N)) 0
  rw [h, norm_zero, hnorm, Complex.ofReal_re] at h2
  norm_num at h2

omit [NeZero L] in
theorem schr_inst_NL {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) :
    ∀ _ : Fin 3, (10 ^ 20 : ℕ) < L := fun _ => by
  have : 10 ^ 20 < 10 ^ 40 := by norm_num
  omega

/-- The instance's messenger is not zero. -/
theorem schrMessInst_ne_zero {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) :
    (WithLp.toLp 2 (schrPacketD (L := L) 2 0 (fun _ : Fin 1 => (1 : ℂ))
      (boxWindowD (schrMessLo Q) (fun _ => 10 ^ 20))
      (schrUnitAmp L (flatAmpD (schrMessLo Q) (fun _ => 10 ^ 20))) 0)
      : EuclideanSpace ℂ ((Fin 3 → ZMod L) × Fin 1)) ≠ 0 :=
  schrPacketD_flat_ne_zero 2 0 schrMess_internal.2 _ (fun _ => by positivity)
    (schr_inst_NL hQ hL)

/-- The instance's clock is not zero. -/
theorem schrClockInst_ne_zero {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) :
    (WithLp.toLp 2 (schrDevice (L := L) 2 0 (16 / (Q : ℝ))
      (boxWindowD (schrClockLo Q) (fun _ => 10 ^ 20))
      (schrUnitAmp L (flatAmpD (schrClockLo Q) (fun _ => 10 ^ 20))) 0)
      : EuclideanSpace ℂ ((Fin 3 → ZMod L) × Fin 2)) ≠ 0 :=
  schrDevice_flat_ne_zero 2 0 _ _ (fun _ => by positivity) (schr_inst_NL hQ hL)

end Carriers

/-! ### The runs -/

section Run

variable {L : ℕ} [NeZero L] {a b : ℕ}
  (e₁ : (Fin 3 → ZMod L) × Fin 1 ≃ Fin (a + 1)) (e₂ : (Fin 3 → ZMod L) × Fin 2 ≃ Fin (b + 1))

/-- The relative angular rate of the instance: `(2π/L)(c − v)`. -/
def schrOmega (L : ℕ) : ℝ := 2 * Real.pi / L * schrC - 2 * Real.pi / L * schrV

/-- The gate-passage time of the instance: `π/(12000 Ω)`. -/
def schrDb (L : ℕ) : ℝ := Real.pi / (12000 * schrOmega L)

/-- The reading error of the instance, in flow time. -/
def schrErr (L Q : ℕ) : ℝ :=
  2 * Real.pi * (6 * (16 / (10 * (Q : ℝ))) * schrDb L + 7 / 2) / (16 / (Q : ℝ) - 0)

/-- The flow time at which the messenger reaches the gate's edge of a clock `n` sites
ahead. -/
def schrTa (L n : ℕ) : ℝ := (2 * Real.pi * n / L - Real.pi / 10000) / schrOmega L

/-- **The run of one clock of the instance**, `n` sites ahead on the first axis. -/
def schrRun {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) (n : ℕ) (t : ℝ) :
    EchoSigma (a * (b + 1) + b) :=
  coincFlow e₁ e₂ (latticeSchrHam (L := L) 2 (0 : Matrix (Fin 1) (Fin 1) ℂ))
    (latticeSchrHam (L := L) 2 (levelDiag 0 (16 / (Q : ℝ)))) 0
    (gateOp (Prod.fst : (Fin 3 → ZMod L) × Fin 1 → Fin 3 → ZMod L)
      (schrDeviceSite (axisSite L n))
      (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') (levelSwap (Fin 3 → ZMod L)))
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) t
    ((idxArenaEquiv (prodIdx e₁ e₂)
      (prodRay (Projectivization.mk ℂ _ (schrMessInst_ne_zero hQ hL))
        (Projectivization.mk ℂ _ (schrClockInst_ne_zero hQ hL))), arrivalFibre),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

set_option maxHeartbeats 1600000 in
/-- ★★★ **One clock of the instance.** For a clock `n` sites ahead, `1000 Q ≤ n ≤ 10240 Q`, the
run's pointer has a tick count `N` at `t_a + Δ_b` whose reading `N · 2π/(16/Q)` is within the
instance's error of `t_a`. -/
theorem torus_schr_inst_clock {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) {n : ℕ}
    (hn1 : 1000 * Q ≤ n) (hn2 : n ≤ 10240 * Q) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (schrRun e₁ e₂ hQ hL n) (schrTa L n + schrDb L) N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ) - 0)) - schrTa L n| ≤ schrErr L Q := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have hLr : (L : ℝ) = 65536 * Q := by rw [hL, Nat.cast_mul]; norm_num
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  obtain ⟨hD0, -, -, -, -, hD3⟩ := schr_speed_bounds
  have hx0 : 0 < 2 * Real.pi / (L : ℝ) := by rw [hLr]; positivity
  have hΩe : schrOmega L = 2 * Real.pi / L * (schrC - schrV) := by unfold schrOmega; ring
  have hΩ0 : 0 < schrOmega L := by rw [hΩe]; positivity
  have hΩinv : Real.pi / 3 / schrOmega L ≤ 2 * 10 ^ 7 * Q := by
    rw [div_le_iff₀ hΩ0, hΩe, hLr]
    have e : 2 * 10 ^ 7 * (Q : ℝ) * (2 * Real.pi / (65536 * Q) * (schrC - schrV))
        = 2 * 10 ^ 7 * 2 * Real.pi * (schrC - schrV) / 65536 := by
      field_simp
    rw [e]
    nlinarith
  have hnr1 : 1000 * (Q : ℝ) ≤ n := by exact_mod_cast hn1
  have hnr2 : (n : ℝ) ≤ 10240 * Q := by exact_mod_cast hn2
  have hφe : 2 * Real.pi * (n : ℝ) / L = Real.pi * n / (32768 * Q) := by
    rw [hLr]
    field_simp
    ring
  have hφ1 : 2 * Real.pi * (n : ℝ) / L ≤ 5 * Real.pi / 16 := by
    rw [hφe, div_le_iff₀ (by positivity)]
    nlinarith
  have hφ0 : Real.pi / 10000 ≤ 2 * Real.pi * (n : ℝ) / L := by
    rw [hφe, le_div_iff₀ (by positivity)]
    nlinarith
  have hΩDb : schrOmega L * schrDb L = Real.pi / 12000 := by
    unfold schrDb
    field_simp
  have hΩDc : schrOmega L * (7 * Real.pi / (60000 * schrOmega L)) = 7 * Real.pi / 60000 := by
    field_simp
  have hDb0 : 0 ≤ schrDb L := div_nonneg hπ0.le (mul_pos (by norm_num) hΩ0).le
  have hDbc : schrDb L ≤ 7 * Real.pi / (60000 * schrOmega L) := by
    unfold schrDb
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hπ0 hΩ0]
  -- the times
  set ta := (2 * Real.pi * n / L - Real.pi / 10000) / schrOmega L with hta
  have hta0 : 0 ≤ ta := div_nonneg (by linarith) hΩ0.le
  set T := ta + 7 * Real.pi / (60000 * schrOmega L) with hT
  have hTle : T ≤ Real.pi / 3 / schrOmega L := by
    rw [hT, hta, ← div_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hΩ0.le
  have hT0 : 0 ≤ T := by
    have : 0 ≤ 7 * Real.pi / (60000 * schrOmega L) := by positivity
    linarith
  have hT2 : T ≤ 2 * 10 ^ 7 * Q := hTle.trans hΩinv
  have hta2 : ta ≤ 2 * 10 ^ 7 * Q := by
    have : 0 ≤ 7 * Real.pi / (60000 * schrOmega L) := by positivity
    linarith
  -- the pointer
  have hg0 : (0 : ℝ) < 16 / (10 * (Q : ℝ)) := by positivity
  have hzt : ∀ s : ℝ, s ≤ 2 * 10 ^ 7 * Q → 0 ≤ s → 16 / (10 * (Q : ℝ)) * s ≤ 32 * 10 ^ 6 := by
    intro s hs hs0
    have h := mul_le_mul_of_nonneg_left hs hg0.le
    have e : 16 / (10 * (Q : ℝ)) * (2 * 10 ^ 7 * Q) = 32 * 10 ^ 6 := by
      field_simp
      ring
    linarith
  have hztA := hzt ta hta2 hta0
  have hA : -2 * -(16 / (10 * (Q : ℝ))) / (16 / (Q : ℝ) - 0) = 1 / 5 := by
    field_simp
    ring
  have hcosγ : Real.cos (Real.pi / 60000) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / 60000)
      (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : 0 < (Real.pi / 60000) ^ 2 / 4 := by positivity
    linarith
  have hwk := abs_angleZD_window_le (L := L) (schrMessLo Q) (schrAngles L (schrMessLo Q))
    (fun j => rfl) (10 ^ 20)
  have hwd := abs_angleZD_window_le (L := L) (schrClockLo Q) (schrAngles L (schrClockLo Q))
    (fun j => rfl) (10 ^ 20)
  have hk0 : schrAngles L (schrMessLo Q) 0 = schrXm := by
    rw [show schrMessLo Q = fun i => if i = 0 then ((5 * Q : ℕ) : ℤ) else 0 from rfl,
      schrAngles_zero hL (by exact_mod_cast hQ0)]
    unfold schrXm
    push_cast
    ring
  have hkd0 : schrAngles L (schrClockLo Q) 0 = schrXd := by
    rw [show schrClockLo Q = fun i => if i = 0 then ((3 * Q : ℕ) : ℤ) else 0 from rfl,
      schrAngles_zero hL (by exact_mod_cast hQ0)]
    unfold schrXd
    push_cast
    ring
  have hε := add_le_add (schrFlatTail_inst_le hL hQ hT0 hT2)
    (schrFlatTail_inst_le hL hQ hT0 hT2)
  obtain ⟨N, hN, hb⟩ := torus_schr_axis_reading e₁ e₂ (G₁ := 0) 2 Matrix.isHermitian_zero
    schrMess_internal.1 schrMess_internal.2 (Jd := 2) (μ₀ := 0) (μ₁ := 16 / (Q : ℝ))
    (by positivity) Matrix.isHermitian_zero trainF_periodic
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (schrMessLo Q) (Nw := fun _ => 10 ^ 20) (fun _ => by positivity) (schr_inst_NL hQ hL)
    (schrAngles L (schrMessLo Q))
    (fun i hi => schrAngles_ne (fun j hj => by simp [schrMessLo, hj]) hi)
    (wk := fun _ => ((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L)) (fun _ => by positivity)
    (fun i m hm => hwk m hm i) (schrMessInst_ne_zero hQ hL)
    (schrClockLo Q) (Nd := fun _ => 10 ^ 20) (fun _ => by positivity) (schr_inst_NL hQ hL)
    (schrAngles L (schrClockLo Q))
    (fun i hi => schrAngles_ne (fun j hj => by simp [schrClockLo, hj]) hi)
    (wd := fun _ => ((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L)) (fun _ => by positivity)
    (fun i m hm => hwd m hm i) (schrClockInst_ne_zero hQ hL) (n := n) (by omega)
    (θ := arrivalFibre) (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (w := fun _ => Real.pi / 20000) (δ := fun _ => Real.pi / 60000)
    (fun _ => by positivity) (fun _ => hcosγ) (fun _ => by linarith) (fun _ => by linarith)
    (Ω := schrOmega L) (gm := Real.pi / 10000) (Δb := schrDb L)
    (Δc := 7 * Real.pi / (60000 * schrOmega L)) (ε := 1 / 10 ^ 9)
    (by rw [hk0, hkd0]; unfold schrOmega schrC schrV; ring) hΩ0 (by linarith) hφ0
    (by linarith) hDb0 hDbc (by linarith) (by linarith) (by norm_num)
    (hε.trans (by norm_num))
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0]
      have h1 : 7 * Real.pi / (60000 * schrOmega L) - schrDb L ≤ 2 * 10 ^ 7 * Q := by
        linarith
      have h2 := hzt _ h1 (by linarith)
      nlinarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      nlinarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      nlinarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩, hA]
      nlinarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩, hA]
      nlinarith)
  refine ⟨N, hN, ?_⟩
  rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0] at hb
  exact hb

set_option maxHeartbeats 1600000 in
/-- ★★★ **The route rejects the Schrödinger carrier's own counts.** On the instance's lattice,
two runs, one for each of the moving group's clocks on the axis (`7680 Q` and `10240 Q` sites
ahead, the places `0` and `4` of `movPlaces Q`), have tick counts `N_A`, `N_B` at their gate
times; and for any readings of the group whose values at those two clocks are the counts times
the rest tick `2π/(16/Q)`, scaled by the messenger's speed `c`, no point of the group's chart
fits them within `1000 Q`. -/
theorem torus_schr_route_rejected {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) :
    ∃ NA NB : ℕ,
      IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (schrRun e₁ e₂ hQ hL (7680 * Q)) (schrTa L (7680 * Q) + schrDb L) NA
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (schrRun e₁ e₂ hQ hL (10240 * Q)) (schrTa L (10240 * Q) + schrDb L) NB
      ∧ ∀ (σ : Fin 5 → ℝ) (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
          σ 0 = schrC * ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ) - 0))) →
          σ 4 = schrC * ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ) - 0))) →
          ¬ FitsFive (movPlaces (Q : ℝ)) σ (1000 * Q) T y := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have hLr : (L : ℝ) = 65536 * Q := by rw [hL, Nat.cast_mul]; norm_num
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  obtain ⟨hD0, hD1, hD2, hc0, hc1, -⟩ := schr_speed_bounds
  obtain ⟨NA, hNA, hA⟩ := torus_schr_inst_clock e₁ e₂ hQ hL (n := 7680 * Q) (by omega)
    (by omega)
  obtain ⟨NB, hNB, hB⟩ := torus_schr_inst_clock e₁ e₂ hQ hL (n := 10240 * Q) (by omega)
    (by omega)
  refine ⟨NA, NB, hNA, hNB, fun σ T y h0 h4 => ?_⟩
  have hLpos : 0 < L := by
    have : 0 < Q := by exact_mod_cast hQ0
    omega
  have hE : schrErr L Q
      = Real.pi / 8 * (3145728 / 120000 / (schrC - schrV) + 7 / 2) * Q := by
    have hD : schrC - schrV ≠ 0 := hD0.ne'
    unfold schrErr schrDb schrOmega
    rw [hLr]
    field_simp
    ring
  have hr1 : 24 / 10 ≤ schrC / (schrC - schrV) := by rw [le_div_iff₀ hD0]; linarith
  have hr2 : schrC / (schrC - schrV) ≤ 26 / 10 := by rw [div_le_iff₀ hD0]; linarith
  refine schr_spread_rejects (c := schrC) (v := schrV) (Ω := schrOmega L)
    (gm := Real.pi / 10000) (E := schrErr L Q) (e := 1000 * Q) (nA := 7680 * Q)
    (nB := 10240 * Q) (ρA := (NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ) - 0)))
    (ρB := (NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ) - 0))) hLpos hc0 (by linarith) rfl hA hB
    ?_ ?_ h0 h4 T y
  · rw [hE]
    push_cast
    have k1 : schrC * (10240 * (Q : ℝ) - 7680 * Q) / (schrC - schrV)
        = 2560 * Q * (schrC / (schrC - schrV)) := by ring
    have k2 : 2 * schrC * (Real.pi / 8 * (3145728 / 120000 / (schrC - schrV) + 7 / 2) * Q)
        = Q * (Real.pi / 4 * (3145728 / 120000 * (schrC / (schrC - schrV))
          + 7 / 2 * schrC)) := by ring
    rw [k1, k2]
    have hin : 3145728 / 120000 * (schrC / (schrC - schrV)) + 7 / 2 * schrC ≤ 69 := by linarith
    have hin0 : 0 ≤ 3145728 / 120000 * (schrC / (schrC - schrV)) + 7 / 2 * schrC := by
      linarith
    have hK : Real.pi / 4 * (3145728 / 120000 * (schrC / (schrC - schrV)) + 7 / 2 * schrC)
        ≤ 315 / 400 * 69 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hK hQ0.le, mul_le_mul_of_nonneg_left hr1 hQ0.le]
  · rw [norm_movPlaces_four_sub_zero hQ0.le]
    push_cast
    ring

end Run

end CSD.RecordLayer

end
