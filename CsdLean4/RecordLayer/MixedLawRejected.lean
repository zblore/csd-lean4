/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.MixedLawRun

/-!
# A mixed law with an odd part as large as its even part: the run, and the route's rejection

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 4, 5 and 8, owed item
(g); obligation UO-18's rate-law comparison. No new assumption.

`torus_mixed_clock_instance` (UD-440) reads a moving clock through `x² + x/100`. Here the law
is `x² + x`: the odd part has the coefficient of the even part. The pointer's profile is a
third of UD-365's, so that the swing the odd part adds stays under a twelfth of a turn; the
pointer's turn is then `25 Q/8`. The route's five-clock check is applied to the counts.

* `oddMixedLaw` (`x² + x`), `contDiff_oddMixedLaw`, `oddMixedLaw_zero`,
  `oddMixedLaw_not_even_not_odd`, `oddMixedLaw_lipschitz` (constant `5` on `[−2, 2]`);
* ★★ `oddMixedLaw_drift` — its accumulation along a swing is `(a²/2) t` within
  `a²/(4R) + 2a/R`;
* `omTick`, `oddMixedRun`, ★★★ `torus_oddMixed_clock_instance` — **the moving clock of UD-329
  read through `x² + x`: the count times the turn `25 Q/8` is within `10 m Q + 11 Q` of the
  flow time `1280 m Q`, `m = 3, 4`, and exceeds the proper time `1024 m Q` by at least
  `246 m Q − 11 Q`**;
* ★★★ `torus_oddMixed_route_rejected` — **the route rejects these counts**: for readings of the
  moving group whose values at its two clocks on the axis are the route's `movReading` of the
  counts times the turn, no point of the group's chart fits them within `320 Q`.

## Exact scope

* **One law, in one configuration.** Two clocks of the moving group; the rejection uses their
  spread only (`not_fitsFive_of_spread`), as UD-365's. The tolerance is `320 Q` against
  UD-365's `400 Q`, because the count's bound is wider (`10 m Q + 11 Q` against `6 m Q + 4 Q`);
  the linear coupling's readings fit within `52 Q` (UD-334).
* **A weaker pointer.** The profile is a third of UD-365's. With UD-365's profile the odd
  part's swing does not fit under the start's margin, and nothing is shown for that pointer.
* **The gate is known to be open up to `1280 m Q − 1280 m Q/1900`**, later than UD-440's
  `1280 m Q/1500` before the meeting.
* **The observer's tick is the pointer's turn at the alignment `1`**, as UD-365.
* One run for each clock, one messenger; the reading is of `t_a`; flow times (UA-7). The
  readings are the route's `movReading` with the offsets of UD-334. UO-18 is not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-12, UO-18, UD-329, UD-334, UD-365, UD-429,
UD-440, UD-442); `RecordLayer/MixedLawRun.lean` (`torus_drift_clock_reading`,
`torus_mixed_clock_instance`); `RecordLayer/UnifiedSquareRoute.lean`
(`torus_square_route_rejected`); `RecordLayer/UnifiedTorusFamilyEther.lean`
(`not_fitsFive_of_spread`, `movPlaces`); `RecordLayer/UnifiedTorusMovingChart.lean`
(`movReading`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The law -/

/-- **A mixed law with an odd part as large as its even part**: `x² + x`. -/
def oddMixedLaw (x : ℝ) : ℝ := x ^ 2 + x

theorem contDiff_oddMixedLaw : ContDiff ℝ ∞ oddMixedLaw :=
  (contDiff_id.pow 2).add contDiff_id

theorem oddMixedLaw_zero : oddMixedLaw 0 = 0 := by
  simp [oddMixedLaw]

/-- The law is neither even nor odd: `Φ (−1) = 0` and `Φ 1 = 2`. -/
theorem oddMixedLaw_not_even_not_odd :
    oddMixedLaw (-1) ≠ oddMixedLaw 1 ∧ oddMixedLaw (-1) ≠ -oddMixedLaw 1 := by
  constructor <;> norm_num [oddMixedLaw]

/-- The law is Lipschitz with constant `5` on `[−2, 2]`. -/
theorem oddMixedLaw_lipschitz (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    |oddMixedLaw x - oddMixedLaw y| ≤ 5 * |x - y| := by
  have e : oddMixedLaw x - oddMixedLaw y = (x + y + 1) * (x - y) := by
    unfold oddMixedLaw
    ring
  have h1 : |x + y + 1| ≤ 5 := by
    have a := abs_le.1 hx
    have b := abs_le.1 hy
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- ★★ **The law's accumulation along a swing is the square law's drift**, within
`a²/(4R) + 2a/R` of `(a²/2) t`: the linear part swings and adds no drift. -/
theorem oddMixedLaw_drift {a : ℝ} (ha : 0 ≤ a) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    |(∫ u in (0 : ℝ)..t, oddMixedLaw (-(a * Real.sin (R * u)))) - a ^ 2 / 2 * t|
      ≤ a ^ 2 / (4 * R) + a / (1 / 2 * R) := by
  have hsq := abs_integral_sin_sq_sub_le a hR t
  have hc1 : Continuous fun u : ℝ => squareLaw (-(a * Real.sin (R * u))) :=
    contDiff_squareLaw.continuous.comp
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
  have hc2 : Continuous fun u : ℝ => -a * Real.sin (R * u) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have e1 : (fun u : ℝ => oddMixedLaw (-(a * Real.sin (R * u))))
      = fun u : ℝ => squareLaw (-(a * Real.sin (R * u))) + -a * Real.sin (R * u) := by
    funext u
    unfold oddMixedLaw squareLaw
    ring
  have e2 : ∫ u in (0 : ℝ)..t, -a * Real.sin (R * u)
      = -a * (R⁻¹ * (1 - Real.cos (R * t))) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.sin x) hR.ne', integral_sin]
    simp
  have hcos : |1 - Real.cos (R * t)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.neg_one_le_cos (R * t), Real.cos_le_one (R * t)]
  have h2 : |-a * (R⁻¹ * (1 - Real.cos (R * t)))| ≤ a / (1 / 2 * R) := by
    rw [abs_mul, abs_neg, abs_of_nonneg ha, abs_mul, abs_of_pos (inv_pos.2 hR)]
    calc a * (R⁻¹ * |1 - Real.cos (R * t)|) ≤ a * (R⁻¹ * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos (inv_pos.2 hR).le) ha
      _ = a / (1 / 2 * R) := by
          field_simp
  rw [e1, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), e2]
  have a1 := abs_le.1 hsq
  have a2 := abs_le.1 h2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-! ### The run, with values -/

section Instance

variable {L : ℕ} [NeZero L] {a b : ℕ}
  (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
  (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))

/-- The flow time of one turn of the instance's pointer on `oddMixedLaw`, at the alignment `1`:
`25 Q/8`. -/
def omTick (Q : ℕ) : ℝ := 25 * (Q : ℝ) / 8

/-- **The run of one clock read through `x² + x`**: UD-329's run from the start `2048 m Q`,
the last pointer coupled to the gate times the level swap through `oddMixedLaw`, with the
profile `−(4/(25 Q)) · trainF`, a third of `sqRun`'s, and its start. -/
def oddMixedRun {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) (m : ℕ) (t : ℝ) :
    EchoSigma (a * (b + 1) + b) :=
  coincLawFlow e₁ e₂
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
    (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
      (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (idSite L Q m))
      (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
      (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
    contDiff_oddMixedLaw
    trainF_periodic (scaledTrainF_periodic (-(4 / (25 * (Q : ℝ))))) contDiff_trainF
    (contDiff_scaledTrainF (-(4 / (25 * (Q : ℝ))))) t
    ((idxArenaEquiv (prodIdx e₁ e₂)
      (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
        (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

set_option maxHeartbeats 1600000 in
/-- ★★★ **A moving clock read through `x² + x` counts the flow time, with values.** The run of
UD-329 from the start `2048 m Q`, `m = 3, 4`, the pointer coupled through
`oddMixedLaw x = x² + x`: the messenger reaches the clock at the flow time `1280 m Q`, and at
any reading time within `1280 m Q/20000` of it the pointer has a tick count `N` whose product
with its turn `25 Q/8` is within `10 m Q + 11 Q` of the flow time `1280 m Q`. The clock moves
at `3/5` of the lattice's speed, so the proper time of its displacement is `1024 m Q`: the
reading exceeds it by at least `246 m Q − 11 Q`. -/
theorem torus_oddMixed_clock_instance {Q m : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (hm3 : 3 ≤ m) (hm4 : m ≤ 4) {t : ℝ}
    (ht1 : 1280 * (m : ℝ) * Q - 1280 * m * Q / 20000 ≤ t)
    (ht2 : t ≤ 1280 * (m : ℝ) * Q + 1280 * m * Q / 20000) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (oddMixedRun e₁ e₂ hQ hL m) t N
      ∧ |(N : ℝ) * omTick Q - 1280 * m * Q| ≤ 10 * m * Q + 11 * Q
      ∧ 246 * (m : ℝ) * Q - 11 * Q ≤ (N : ℝ) * omTick Q - 4 / 5 * (1280 * m * Q) := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have hQn : 0 < Q := by exact_mod_cast hQ0
  have hLr : (L : ℝ) = 65536 * Q := by rw [hL, Nat.cast_mul]; norm_num
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hmr3 : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hmr4 : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
  have hmQ3 : 3 * (Q : ℝ) ≤ m * Q := mul_le_mul_of_nonneg_right hmr3 hQ0.le
  have hmQ4 : (m : ℝ) * Q ≤ 4 * Q := mul_le_mul_of_nonneg_right hmr4 hQ0.le
  have hπm3 : Real.pi * 3 ≤ Real.pi * m := mul_le_mul_of_nonneg_left hmr3 hπ0.le
  have hπm4 : Real.pi * m ≤ Real.pi * 4 := mul_le_mul_of_nonneg_left hmr4 hπ0.le
  obtain ⟨hμlo, hμhi⟩ := movMu_bounds
  have hμ := movMu_pos
  -- the profile
  have hΔQ : 16 / (Q : ℝ) * Q = 16 := by field_simp
  have hg0 : (0 : ℝ) < 4 / (25 * (Q : ℝ)) := by positivity
  have hgΔ : 4 / (25 * (Q : ℝ)) = 16 / (Q : ℝ) * (1 / 100) := by
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  -- the lattice spacing in angle
  have hx0 : 0 < 2 * Real.pi / (L : ℝ) := by rw [hLr]; positivity
  have hxQ : 2 * Real.pi / (L : ℝ) * Q = Real.pi / 32768 := by
    rw [hLr]
    field_simp
    ring
  -- the speeds
  have hvm := abs_le.1 abs_groupVelD_mess_sub_le
  have hvu := abs_le.1 abs_groupVelD_mov_sub_le
  -- cosines
  have hγ : Real.cos (Real.pi / 60000) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / 60000)
      (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : 0 < (Real.pi / 60000) ^ 2 / 4 := by positivity
    linarith
  have hγd : Real.cos (Real.pi / 120000) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / 120000)
      (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : 0 < (Real.pi / 120000) ^ 2 / 4 := by positivity
    linarith
  -- the windows
  have hwk := abs_angleZD_window_le (L := L) (fastLo Q 0) (fastMom 0) (fun l => by
    simp only [fastMom, fastLo]
    rw [hLr]
    push_cast
    field_simp
    ring) (10 ^ 16)
  have hwd := abs_angleZD_window_le (L := L) (fastLo Q 0) (fastMom 0) (fun l => by
    simp only [fastMom, fastLo]
    rw [hLr]
    push_cast
    field_simp
    ring) (10 ^ 20)
  -- the site of the clock
  have hsite0 : (idSite L Q m 0).val = 2048 * m * Q := by
    have h1 : idSite L Q m 0 = ((2048 * m * Q : ℕ) : ZMod L) := by simp [idSite]
    have h2 : 2048 * m * Q ≤ 2048 * 4 * Q := Nat.mul_le_mul_right Q (by omega)
    rw [h1]
    exact ZMod.val_natCast_of_lt (by omega)
  have harg0 : 2 * Real.pi * ((idSite L Q m 0).val : ℝ) / L = Real.pi * m / 16 := by
    rw [hsite0, hLr]
    push_cast
    field_simp
    ring
  -- the times
  have hta0 : (0 : ℝ) ≤ 1280 * m * Q - 1280 * m * Q / 1900 := by nlinarith
  have htc7 : 1280 * (m : ℝ) * Q + 1280 * m * Q / 20000 ≤ 7000 * Q := by nlinarith
  -- the relative angle on the first axis
  have hrel : ∀ s : ℝ, 2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0 * s
      - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) 0 * s
        + 2 * Real.pi * ((idSite L Q m 0).val : ℝ) / L)
      = (groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0)
        * (2 * Real.pi / L * s) - Real.pi * m / 16 := fun s => by
    rw [harg0]
    ring
  have hxs' : ∀ s : ℝ, 2 * Real.pi / (L : ℝ) * s = Real.pi / 32768 * (s / Q) := fun s => by
    rw [← hxQ]
    field_simp
  -- the clock's levels
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hΔs : 16 / (Q : ℝ) ≤ 16 / 10 ^ 40 := div_le_div_of_nonneg_left (by norm_num)
    (by positivity) hQr
  have hΔ : 16 / (Q : ℝ) ≤ movMu / 10 ^ 9 := by
    have : (16 : ℝ) / 10 ^ 40 ≤ 1 / 1000 / 10 ^ 9 := by norm_num
    have h2 : (1 : ℝ) / 1000 / 10 ^ 9 ≤ movMu / 10 ^ 9 :=
      div_le_div_of_nonneg_right hμlo (by positivity)
    linarith
  obtain ⟨hRlo, hRhi⟩ := movRate_mem hΔ0 hΔ
  have hR : 0 < latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
      - latticeED 2 movMu (fastMom 0) := by linarith
  have hxs : 2 * Real.pi / (L : ℝ) ≤ 1 / 10 ^ 44 := by
    rw [le_div_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_left hQr hx0.le
    linarith
  -- the alignment
  obtain ⟨hAlo, hAhi⟩ := flatAlignD_mem (L := L) cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) hμ (by linarith : movMu ≤ movMu + 16 / (Q : ℝ))
    (fastLo Q 0) (Nw := fun _ : Fin 3 => 10 ^ 20) (fun _ => by positivity) (fun _ => by
      have : 10 ^ 20 < 10 ^ 40 := by norm_num
      omega)
  have hA9 : 1 - 1 / 10 ^ 9 ≤ flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) := by
    refine le_trans ?_ hAlo
    rw [add_sub_cancel_left]
    have h3 : 16 / (Q : ℝ) / movMu ≤ 1 / 10 ^ 9 := by
      rw [div_le_iff₀ hμ]
      linarith
    have h4 : 0 ≤ 16 / (Q : ℝ) / movMu := by positivity
    nlinarith
  have hA0' : 0 ≤ flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) := le_trans (by norm_num) hA9
  -- the start's margin
  have hT1 : 4 / (25 * (Q : ℝ)) * ((2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2
      / (4 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)))) ≤ 1 / 80 := by
    have h4 : (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 ≤ 4 :=
      le_trans (pow_le_pow_left₀ (by linarith) (by linarith : 2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) ≤ 2) 2) (by norm_num)
    have h5 : (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2
        / (4 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)))
        ≤ 4 / (4
          * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) :=
      div_le_div_of_nonneg_right h4 (by positivity)
    have h6 : 4 / (25 * (Q : ℝ)) * (4 / (4
          * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)))) ≤ 1 / 80 := by
      rw [hgΔ, show 16 / (Q : ℝ) * (1 / 100) * (4 / (4
          * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))))
        = 16 / (Q : ℝ) * (1 / 100)
          / (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) by
          field_simp, div_le_iff₀ hR]
      linarith
    exact (mul_le_mul_of_nonneg_left h5 hg0.le).trans h6
  have hT3 : 4 / (25 * (Q : ℝ)) * (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
        / (1 / 2 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)))) ≤ 1 / 20 := by
    rw [hgΔ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hAhi hΔ0.le, hRlo]
  have hT2 : 4 / (25 * (Q : ℝ)) * (5 * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (1280 * m * Q - 1280 * m * Q / 1900))
      = 16 / (Q : ℝ) * Q * (1 / 100 * (5) * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (1280 * 1899 / 1900)) * m := by
    rw [hgΔ]
    ring
  have hmarg : 4 / (25 * (Q : ℝ)) * (5 * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (1280 * m * Q - 1280 * m * Q / 1900)
        + ((2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^
        2 / (4 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) + 2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
        / (1 / 2 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))))) ≤ 8 / 100 := by
    rw [show ∀ x y w : ℝ, 4 / (25 * (Q : ℝ)) * (x + (y + w))
        = 4 / (25 * (Q : ℝ)) * x + (4 / (25 * (Q : ℝ)) * y + 4 / (25 * (Q : ℝ)) * w) from
      fun x y w => by ring, hT2, hΔQ]
    linarith
  have hmpos : (0 : ℝ) < (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 / 2 := by
    have : (0 : ℝ) < flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) := lt_of_lt_of_le (by norm_num) hA9
    positivity
  have hMb0 : (0 : ℝ) ≤ (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^
        2 / (4 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) + 2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
        / (1 / 2 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) := by
    have h1 : (0 : ℝ) ≤ (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^
        2 / (4 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) := by positivity
    have h2 : (0 : ℝ) ≤ 2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
        / (1 / 2 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) := by positivity
    linarith
  obtain ⟨N, hN, hb⟩ := torus_drift_clock_reading e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := fastMu) fastMu_pos (Jd := 2) (μ₀ := movMu)
    (μ₁ := movMu + 16 / (Q : ℝ)) hμ (by linarith [show (0 : ℝ) ≤ 16 / (Q : ℝ) by positivity])
    (G₁ := 0) Matrix.isHermitian_zero
    trainF_periodic (scaledTrainF_periodic (-(4 / (25 * (Q : ℝ))))) contDiff_trainF
    (contDiff_scaledTrainF (-(4 / (25 * (Q : ℝ)))))
    contDiff_oddMixedLaw oddMixedLaw_zero (K := 5) (by norm_num) oddMixedLaw_lipschitz
    (fastLo Q 0) (Nw := fun _ => 10 ^ 16) (fun _ => by positivity)
    (fun _ => by
      have : 10 ^ 16 < 10 ^ 40 := by norm_num
      omega)
    (fastMom 0) (wk := fun _ => ((10 ^ 16 : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (fastPacket_ne_zero hQ hL 0)
    (fastLo Q 0) (Nd := fun _ => 10 ^ 20) (fun _ => by positivity)
    (fun _ => by
      have : 10 ^ 20 < 10 ^ 40 := by norm_num
      omega)
    (fastMom 0) (wd := fun _ => ((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwd
    (wsum := 3 * (((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L)))
    (fun m hm => by
      rw [Fin.sum_univ_three]
      linarith [hwd m hm 0, hwd m hm 1, hwd m hm 2])
    (idSite L Q m)
    (θ := arrivalFibre) (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero, neg_neg]; exact hg0)
    (w := fun _ => Real.pi / 20000) (δ' := fun _ => Real.pi / 60000)
    (δd := fun _ => Real.pi / 120000)
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => by linarith) (fun _ => hγ)
    (fun _ => by linarith) (fun _ => by linarith)
    (η := 1 / 10 ^ 9) (ε := 2 / 10 ^ 6) (ta := 1280 * m * Q - 1280 * m * Q / 1900)
    (tb := 1280 * m * Q - 1280 * m * Q / 20000) (tc := 1280 * m * Q + 1280 * m * Q / 20000)
    (m := (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 / 2) (Mb := (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^
        2 / (4 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) + 2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
        / (1 / 2 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))))
    hmpos hMb0 (fun t => oddMixedLaw_drift (by linarith) hR t)
    (by norm_num)
    (by
      have a1 := flatTailD_fast_le hL hQ htc7
      have a2 := flatTailD_mov_le hL hQ (μ := movMu) hμlo htc7
      have a3 := flatTailD_mov_le hL hQ (μ := movMu + 16 / (Q : ℝ))
        (by linarith [show (0 : ℝ) ≤ 16 / (Q : ℝ) by positivity]) htc7
      linarith)
    hta0 (by nlinarith) (by nlinarith)
    (by
      rw [add_sub_cancel_left]
      have hc20 : ((10 ^ 20 : ℕ) : ℝ) = 10 ^ 20 := by norm_num
      have hμ2 : 1 ≤ 10 ^ 6 * movMu ^ 2 := by nlinarith
      have h1 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / movMu ^ 2 ≤ 16 * (16 / (Q : ℝ)) * 10 ^ 6 := by
        rw [div_le_iff₀ (pow_pos hμ 2)]
        calc 4 * 2 ^ 2 * (16 / (Q : ℝ)) = 16 * (16 / (Q : ℝ)) * 1 := by ring
          _ ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * movMu ^ 2) :=
              mul_le_mul_of_nonneg_left hμ2 (by positivity)
          _ = 16 * (16 / (Q : ℝ)) * 10 ^ 6 * movMu ^ 2 := by ring
      have h2 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / movMu ^ 2
            * (3 * (((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L)))
          ≤ 16 * (16 / (Q : ℝ)) * 10 ^ 6 * (3 * (10 ^ 20 * (1 / 10 ^ 44))) :=
        mul_le_mul h1 (by rw [hc20]; linarith) (by positivity) (by positivity)
      have h3 := mul_le_mul hAhi h2 (by positivity) zero_le_one
      have h4 : 2 * (1280 * (m : ℝ) * Q - 1280 * m * Q / 1900) ≤ 2 * (5120 * Q) := by
        linarith
      have h5 := mul_le_mul h4 h3 (mul_nonneg hA0' (by positivity)) (by positivity)
      refine h5.trans ?_
      have h6 : 2 * (5120 * (Q : ℝ)) * (1 * (16 * (16 / (Q : ℝ)) * 10 ^ 6
            * (3 * (10 ^ 20 * (1 / 10 ^ 44)))))
          = 16 / (Q : ℝ) * Q * (2 * 5120 * (16 * 10 ^ 6 * (3 * (10 ^ 20 * (1 / 10 ^ 44))))) := by
        ring
      rw [h6, hΔQ]
      norm_num)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => by
      have hd := abs_groupVelD_levels_sub_le hμ
        (by linarith [show (0 : ℝ) ≤ 16 / (Q : ℝ) by positivity] :
          movMu ≤ movMu + 16 / (Q : ℝ)) 2 (fastMom 0) i
      rw [abs_two, add_sub_cancel_left] at hd
      have hΔs : 16 / (Q : ℝ) ≤ 16 / 10 ^ 40 := div_le_div_of_nonneg_left (by norm_num)
        (by positivity) hQr
      have hd' : |groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i
          - groupVelD 2 movMu (fastMom 0) i| ≤ 1 / 10 ^ 30 := by
        refine hd.trans ?_
        rw [div_le_iff₀ hμ]
        have : (16 : ℝ) / 10 ^ 40 ≤ 1 / 10 ^ 30 * (1 / 1000) := by norm_num
        nlinarith
      have hxs1 : 2 * Real.pi / (L : ℝ) * s ≤ 1 := by
        rw [hxs' s]
        have : s / (Q : ℝ) ≤ 7000 := by
          rw [div_le_iff₀ hQ0]
          linarith
        nlinarith
      have hxs0 : 0 ≤ 2 * Real.pi / (L : ℝ) * s := mul_nonneg hx0.le hs0
      show Real.cos (Real.pi / 60000 - Real.pi / 120000)
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i * s
          - 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)
      rw [← Real.cos_abs (2 * Real.pi / L * groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i * s
          - 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
      rw [show 2 * Real.pi / L * groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i * s
            - 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s
          = 2 * Real.pi / L * s * (groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i
            - groupVelD 2 movMu (fastMom 0) i) by ring, abs_mul, abs_of_nonneg hxs0]
      have h9 := mul_le_mul hxs1 hd' (abs_nonneg _) zero_le_one
      have h10 : (1 : ℝ) * (1 / 10 ^ 30) ≤ Real.pi / 60000 - Real.pi / 120000 := by
        have : (1 : ℝ) * (1 / 10 ^ 30) ≤ 3 / 120000 := by norm_num
        linarith
      linarith)
    (fun s hs0 hs => ⟨0, by
      have hr0 : 0 ≤ s / (Q : ℝ) := div_nonneg hs0 hQ0.le
      have hr1 : s / (Q : ℝ) ≤ 1280 * m * 1899 / 1900 := by
        rw [div_le_iff₀ hQ0]
        linarith
      have hb0 : 0 ≤ Real.pi / 32768 * (s / (Q : ℝ)) := by positivity
      have hb1 : Real.pi / 32768 * (s / (Q : ℝ))
          ≤ Real.pi / 32768 * (1280 * m * 1899 / 1900) :=
        mul_le_mul_of_nonneg_left hr1 (by positivity)
      have hv0 : 0 ≤ groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0 := by
        linarith [hvm.1, hvu.2]
      have hv1 : groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0
          ≤ 8 / 5 + 151 / 10 ^ 7 := by linarith [hvm.2, hvu.1]
      have hp0 := mul_nonneg hv0 hb0
      have hp1 := mul_le_mul hv1 hb1 hb0 (by norm_num)
      have hp2 : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (1280 * m * 1899 / 1900))
          ≤ Real.pi * m / 16 - Real.pi / 11000 := by
        have e : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (1280 * m * 1899 / 1900))
            = (8 / 5 + 151 / 10 ^ 7) * (1280 * 1899 / 1900) / 32768 * (Real.pi * m) := by ring
        rw [e]
        linarith
      show Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0 * s
          - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) 0 * s
            + 2 * Real.pi * ((idSite L Q m 0).val : ℝ) / L))
        < Real.cos (Real.pi / 20000 + 2 * (Real.pi / 60000))
      rw [hrel s, hxs' s, ← Real.cos_abs
        ((groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0)
          * (Real.pi / 32768 * (s / (Q : ℝ))) - Real.pi * m / 16),
        abs_of_nonpos (by linarith)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)⟩)
    (fun s hbs hs i => by
      by_cases hi : i = 0
      · subst hi
        have hr0 : 1280 * m * (1 - 1 / 20000) ≤ s / (Q : ℝ) := by
          rw [le_div_iff₀ hQ0]
          linarith
        have hr1 : s / (Q : ℝ) ≤ 1280 * m * (1 + 1 / 20000) := by
          rw [div_le_iff₀ hQ0]
          linarith
        have hb0 : Real.pi / 32768 * (1280 * m * (1 - 1 / 20000))
            ≤ Real.pi / 32768 * (s / (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hr0 (by positivity)
        have hb1 : Real.pi / 32768 * (s / (Q : ℝ))
            ≤ Real.pi / 32768 * (1280 * m * (1 + 1 / 20000)) :=
          mul_le_mul_of_nonneg_left hr1 (by positivity)
        have hbpos : 0 ≤ Real.pi / 32768 * (s / (Q : ℝ)) :=
          le_trans (by positivity) hb0
        have hv0 : 8 / 5 - 151 / 10 ^ 7
            ≤ groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0 := by
          linarith [hvm.1, hvu.2]
        have hv1 : groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0
            ≤ 8 / 5 + 151 / 10 ^ 7 := by linarith [hvm.2, hvu.1]
        have hp0 := mul_le_mul hv0 hb0 (by positivity) (by linarith)
        have hp1 := mul_le_mul hv1 hb1 hbpos (by norm_num)
        have hq0 : Real.pi * m / 16 - Real.pi / 60000
            ≤ (8 / 5 - 151 / 10 ^ 7) * (Real.pi / 32768 * (1280 * m * (1 - 1 / 20000))) := by
          have e : (8 / 5 - 151 / 10 ^ 7) * (Real.pi / 32768 * (1280 * m * (1 - 1 / 20000)))
              = (8 / 5 - 151 / 10 ^ 7) * (1280 * (1 - 1 / 20000)) / 32768
                * (Real.pi * m) := by ring
          rw [e]
          linarith
        have hq1 : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (1280 * m * (1 + 1 / 20000)))
            ≤ Real.pi * m / 16 + Real.pi / 60000 := by
          have e : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (1280 * m * (1 + 1 / 20000)))
              = (8 / 5 + 151 / 10 ^ 7) * (1280 * (1 + 1 / 20000)) / 32768
                * (Real.pi * m) := by ring
          rw [e]
          linarith
        show Real.cos (Real.pi / 20000 - 2 * (Real.pi / 60000))
          ≤ Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0 * s
            - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) 0 * s
              + 2 * Real.pi * ((idSite L Q m 0).val : ℝ) / L))
        rw [hrel s, hxs' s, ← Real.cos_abs
          ((groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0)
            * (Real.pi / 32768 * (s / (Q : ℝ))) - Real.pi * m / 16)]
        refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
        rw [abs_le]
        constructor <;> linarith
      · have hval : (idSite L Q m i).val = 0 := by simp [idSite, hi]
        show Real.cos (Real.pi / 20000 - 2 * (Real.pi / 60000))
          ≤ Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) i * s
            - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s
              + 2 * Real.pi * ((idSite L Q m i).val : ℝ) / L))
        rw [groupVelD_fastMom_zero_of_ne _ _ hi, groupVelD_fastMom_zero_of_ne _ _ hi, hval]
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero, sub_self,
          Real.cos_zero]
        exact Real.cos_le_one _)
    (by
      rw [scaledTrainF_deriv_lift_zero, neg_neg]
      have e : 2 * (5) * (4 / (25 * (Q : ℝ))) * (2 / 10 ^ 6)
            * (1280 * m * Q + 1280 * m * Q / 20000 - (1280 * m * Q - 1280 * m * Q / 20000))
          = 16 / (Q : ℝ) * Q * (2 * (5) * (1 / 100) * (2 / 10 ^ 6) * (1280 / 10000))
            * m := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, neg_neg,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [hmarg])
    (by
      rw [scaledTrainF_deriv_lift_zero, neg_neg,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [hmarg])
    t ht1 ht2
  refine ⟨N, hN, ?_⟩
  rw [scaledTrainF_deriv_lift_zero, neg_neg] at hb
  have e : (N : ℝ) * (2 * Real.pi) - 2 * Real.pi * (4 / (25 * (Q : ℝ))
        * ((2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 / 2))
        * (1280 * m * Q - 1280 * m * Q / 1900)
      = 2 * Real.pi * ((N : ℝ) - 4 / (25 * (Q : ℝ))
        * (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 / 2
        * (1280 * m * Q - 1280 * m * Q / 1900)) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hb
  have hb' := abs_le.1 (le_of_mul_le_mul_left hb (by positivity : (0 : ℝ) < 2 * Real.pi))
  have e2 : (N : ℝ) * omTick Q - 1280 * m * Q
      = ((N : ℝ) - 4 / (25 * (Q : ℝ))
        * (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 / 2
        * (1280 * m * Q - 1280 * m * Q / 1900)) * (25 * Q / 8)
        - (1 - flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) ^ 2)
          * (1280 * m * Q - 1280 * m * Q / 1900) - 1280 * (m * Q) / 1900 := by
    unfold omTick
    field_simp
    ring
  have e3 : (6 * (5) * (4 / (25 * (Q : ℝ)))
        * (1280 * m * Q - 1280 * m * Q / 20000 - (1280 * m * Q - 1280 * m * Q / 1900)) + 7 / 2)
        * (25 * Q / 8)
      = 15 * 1280 * (181 / 380000) * (m * Q) + 175 / 16 * Q := by
    field_simp
    ring
  have hp : (0 : ℝ) ≤ 25 * Q / 8 := by positivity
  have l1 := mul_le_mul_of_nonneg_right hb'.1 hp
  have l2 := mul_le_mul_of_nonneg_right hb'.2 hp
  rw [neg_mul, e3] at l1
  rw [e3] at l2
  have hA2 : 1 - 2 / 10 ^ 9 ≤ flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) ^ 2 :=
    le_trans (by norm_num : (1 : ℝ) - 2 / 10 ^ 9 ≤ (1 - 1 / 10 ^ 9) ^ 2)
      (pow_le_pow_left₀ (by norm_num) hA9 2)
  have hA3 : flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) ^ 2 ≤ 1 := pow_le_one₀ hA0' hAhi
  have hta4 : (1280 * m * Q - 1280 * m * Q / 1900) ≤ 5120 * (Q : ℝ) := by linarith
  have k1 : 0 ≤ (1 - flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) ^ 2)
      * (1280 * m * Q - 1280 * m * Q / 1900) := mul_nonneg (by linarith) hta0
  have k2 : (1 - flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) ^ 2)
      * (1280 * m * Q - 1280 * m * Q / 1900) ≤ 2 / 10 ^ 9 * (5120 * Q) :=
    mul_le_mul (by linarith) hta4 hta0 (by norm_num)
  have fin : ∀ X W mQ : ℝ,
      -(15 * 1280 * (181 / 380000) * mQ + 175 / 16 * Q) ≤ X →
      X ≤ 15 * 1280 * (181 / 380000) * mQ + 175 / 16 * Q → 0 ≤ W →
      W ≤ 2 / 10 ^ 9 * (5120 * Q) → 3 * (Q : ℝ) ≤ mQ → mQ ≤ 4 * Q →
      |X - W - 1280 * mQ / 1900| ≤ 10 * mQ + 11 * Q := fun X W mQ a1 a2 a3 a4 a5 a6 => by
    rw [abs_le]
    constructor <;> linarith
  have hfin : |(N : ℝ) * omTick Q - 1280 * m * Q| ≤ 10 * m * Q + 11 * Q := by
    rw [e2, show 10 * (m : ℝ) * Q = 10 * (m * Q) by ring]
    exact fin _ _ _ l1 l2 k1 k2 hmQ3 hmQ4
  refine ⟨hfin, ?_⟩
  have c := abs_le.1 hfin
  linarith [c.1]


set_option maxHeartbeats 800000 in
/-- ★★★ **The route rejects the counts of clocks read through `x² + x`.** On UD-321's lattice,
the two runs of `oddMixedRun` for the moving group's clocks on the axis (started `6144 Q` and
`8192 Q` sites ahead: the places `0` and `4` of `movPlaces Q`) have tick counts `N_A` at the
flow time `3840 Q` and `N_B` at `5120 Q`; and for any readings of the group whose values at
those two clocks are the route's `movReading` of the counts times the pointer's turn `25 Q/8`,
no point of the group's chart fits them within `320 Q`. -/
theorem torus_oddMixed_route_rejected {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q) :
    ∃ NA NB : ℕ,
      IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (oddMixedRun e₁ e₂ hQ hL 3) (3840 * Q) NA
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (oddMixedRun e₁ e₂ hQ hL 4) (5120 * Q) NB
      ∧ ∀ (σ : Fin 5 → ℝ) (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
          σ 0 = movReading Q ((NA : ℝ) * omTick Q) 6 →
          σ 4 = movReading Q ((NB : ℝ) * omTick Q) 8 →
          ¬ FitsFive (movPlaces (Q : ℝ)) σ (320 * Q) T y := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  obtain ⟨NA, hNA, hA, -⟩ := torus_oddMixed_clock_instance e₁ e₂ (m := 3) hL hQ le_rfl
    (by norm_num) (t := 3840 * Q) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨NB, hNB, hB, -⟩ := torus_oddMixed_clock_instance e₁ e₂ (m := 4) hL hQ (by norm_num)
    le_rfl (t := 5120 * Q) (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨NA, NB, hNA, hNB, fun σ T y h0 h4 => ?_⟩
  push_cast at hA hB
  have aA := abs_le.1 hA
  have aB := abs_le.1 hB
  refine not_fitsFive_of_spread (i := 0) (j := 4) ?_
  rw [norm_movPlaces_four_sub_zero hQ0.le, h0, h4]
  unfold movReading
  linarith [aA.1, aA.2, aB.1, aB.2]

end Instance

end CSD.RecordLayer

end
