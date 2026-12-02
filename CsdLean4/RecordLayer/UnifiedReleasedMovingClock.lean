/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedNarrowGate

/-!
# The released return: a clock whose rate depends on its momentum

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22 (d); link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4,
condition R7; route (γ8k) of the task plans; contract UD-302).

In UD-288 to UD-301 the stamp's clock is two levels `0`, `R` beside the clock's sites: the
levels do not feel the clock's motion, so the count the arrival's record stops is the same
whatever the clock does. Here the stamp's clock is **UA-12's device**, the lattice Dirac
carrier with a rest energy for each level (`deviceHam`), and the count that the arrival's
record stops **depends on the device's momentum**.

**How.** The stamp's count theorem (`stamp_arrival_reading`) holds for any rate `R` and any
swing `A` with `13/100 ≤ A ≤ 37/100`; UD-292 to UD-301 use it at `A = 1/4` only. So
UD-295's instance is restated for any clock with two levels whose quadrature `1 ⊗ Y` reads
`q sin(R u)` along its free run, with `A = q ρ/R` in that range and no coupling changed
(`released_anyClock_open_starts`). Two rays of one clock with different rates then give two
counts, and the counts are ordered when the two phases over the flow time up to the
detector's first reading differ by more than the two errors
(`released_anyClock_slower_counts_less`). The device in one momentum `p` is such a ray: each
level is in the upper-band mode of momentum `p` at its own rest energy, the coherence between
the levels turns at `R(p) = E₁(p) − E₀(p)` exactly (`deviceCoherence_single`, #271), and the
quadrature is `levelAlign · sin(R(p) u)`, `levelAlign` the cosine between the two levels'
spinors (`arenaObs_quadrature_deviceModeRay_run`).

* ★★ `stampShift_released_scaledSine` — `stampShift_released_sine` for a sine of any
  amplitude;
* ★ `arenaObs_placedClockY_anyRun`, `one_kronecker_tickClockY_mulVec_zero`,
  `one_kronecker_tickClockY_mulVec_one`, ★ `arenaObs_one_kronecker_tickClockY_mk`,
  `arenaObs_one_kronecker_tickClockY_kick_mk` — the quadrature of any clock with two levels;
* `anyClockStart`, `anyClockOneRunStart`, `anyClockReadout`;
* ★★★ `released_anyClock_open_starts`, ★★★ `released_anyClock_idle_open_starts`,
  ★★★ `released_anyClock_measure_pos`, ★★★ `released_anyClock_idle_measure_pos` — UD-295 for
  any such clock: `|2π c − R t_a| ≤ 61π`;
* ★★★ `released_anyClock_slower_counts_less` — **of two rays of one clock, the one with the
  slower quadrature has counted less**;
* `levelAlign`, ★ `levelAlign_mem`, `deviceNorm_devicePacket_singleton`,
  `devicePacket_singleton_ne_zero`, `deviceModeRay`,
  ★★★ `arenaObs_quadrature_deviceModeRay_run` — the device in one momentum;
* ★★★ `released_deviceClock_slower_counts_less` — the same for the device, at two momenta;
* `dispE_four_three`, ★★ `movingClock_rates`, ★ `movingClock_separation`,
  ★★★ `released_deviceClock_moving_counts_less` — **a device with momentum has counted less
  than the same device at rest**, with hypotheses on the sizes of the arena only.

## Honest scope

⚠️ **A momentum, not a place and not a velocity that is read.** The device is in one
momentum mode: it is spread evenly over its ring and no term of the energy uses its place.
Its rate is `E₁(p) − E₀(p)`, which lies between `Δ μ₀/E₀` and `Δ μ₁/E₁`, `Δ = μ₁ − μ₀`
(`clockRate_mem`); `μ₀/E₀ = √(1 − (s/E₀)²)` with `s` the momentum term
(`div_dispE_eq_sqrt`). `s/E₀` is the velocity of a continuum particle with that energy and
momentum; the lattice's group velocity is that times `cos` of the momentum angle
(`hasDerivAt_dispE_lattice`). In the example the angle is `π/6`: `s/E₀ = 3/5` and the group
velocity is `(3/5)(√3/2)` of the lattice's `c`. No velocity is measured by a record here.

⚠️ **Two runs, not two clocks in one run.** The two counts are facts of two runs of one
arena from two sets of starts. They are compared through the flow time, which is the same
in both because the event carrier and the return carrier are the same. Nothing is said of a
clock moving with the device, and there is no reciprocity statement.

⚠️ **The arena is UD-295's, not UD-301's.** The detector's region is a fixed arc of the
return carrier's ring and the event is the event carrier's reaching the far half of its
ring. The meeting at the clock's place (UD-296 to UD-299) and the event as a meeting (UD-298,
UD-301) need a clock that stays near a site, and a mode does not. A device packet that has
both a place and a momentum is not treated: its quadrature is a sine only within an error
that grows with the flow time (`dirac_device`), and the count theorem here takes an exact
sine.

⚠️ **The comparison needs many ticks.** Each count is within `61π` of its phase, thirty
ticks and a half. The example takes `k ≥ 700`, so that a rate slower by fourteen parts in a
hundred loses more than sixty-one ticks.

⚠️ **The amplitude is below one.** The two levels' spinors differ, so the quadrature's
amplitude is `levelAlign`, between `1 − ((μ₁ − μ₀)/μ₀)²` and `1`. The stamp's range absorbs
it; no coupling is tuned to the momentum.

⚠️ **The stamp reads the quadrature `1 ⊗ Y`**, the other quadrature of the coherence that
UA-12's pointer reads through the level swap. The clause is recorded under UA-12 for the
author to confirm or strike.

⚠️ **Everything else as UD-295**: the count is held on a short window, fixed late, the
measure is the symplectic volume times Haar, the open sets have no size, flow times, the
speeds and `c = 1` are supplied.

References: `specs/BACKLOG.md` #437, #262, #271; `specs/unified-record-spacetime-plan.md`
(UA-12, UA-15, UA-17, UA-18, UA-20, UA-22, UO-26, UD-292, UD-295, UD-302; §9.4, R7);
`specs/unified-records-spacetime-task-plans.md` (§9, route (γ8k));
`CV/DiracDevice.lean` (`deviceHam`, `devicePacket`, `level_align`, `levelWeight_unitAmp`,
`device_observables`, `dirac_device`); `CV/DiracClockChain.lean` (`levelClockRate`,
`clockRate_mem`, `clockRate_zero`, `div_dispE_eq_sqrt`, `hasDerivAt_dispE_lattice`);
`RecordLayer/DiracTicks.lean` (`deviceProp_devicePacket`, `deviceCoherence_single`,
`levelClockRate_pos`); `RecordLayer/UnifiedDiracClock.lean` (`deviceRay`,
`idxFreeU_deviceHam_val`, `arenaObs_levelSwap_mk`); `RecordLayer/UnifiedReleasedStamp.lean`
(`stamp_arrival_reading`, `stamp_idle_reading`, `stampShift_released_sine`, `placedClockY`);
`RecordLayer/UnifiedReleasedNarrowGate.lean` (`released_narrow_open_starts`,
`released_arc_shift_bounds`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### A scaled sine read through a window of the detector's angle -/

section Obs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {HR : Matrix κ κ ℂ} {f b h₁ h₃ w : ℝ → ℝ} {N : ℕ}
  (e : ι × κ ≃ Fin (N + 1))

/-- ★★ **The stamp's displacement when its observable reads a sine of any amplitude.** As
`stampShift_released_sine`: if `M` reads `q sin(R u)` along the released run, the stamp's
displacement is `gatedSineShift` with `ρ = q (−2 h₃'(ψ₂))`. -/
theorem stampShift_released_scaledSine (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)
    (hh₁ : Function.Periodic h₁ 1) (hh₃ : Function.Periodic h₃ 1)
    (hw : Function.Periodic w 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b)
    (hch₁ : ContDiff ℝ ∞ h₁) (hch₃ : ContDiff ℝ ∞ h₃) (hcw : ContDiff ℝ ∞ w) (c : ℝ)
    (Md M : Matrix (ι × κ) (ι × κ) ℂ) (pa : GenArena ι) (r : GenArena κ)
    (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) {χ ψ : KTorus} (h1 : hh₁.lift χ.2 = 0)
    (h3 : hh₃.lift ψ.2 = 0) {R q : ℝ}
    (hM : ∀ u, arenaObs M (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
        (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r))
      = q * Real.sin (R * u))
    (a₁ : ℝ) (hχ : χ.1 = (a₁ : AddCircle (1 : ℝ))) (t : ℝ) :
    stampShift
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e Md)))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e M))) hh₁ hch₁ hh₃ hch₃ hw hcw
        (((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ), ψ) t
      = gatedSineShift (q * (-2 * hh₃.deriv_periodic.lift ψ.2)) R
        (fun u => 1 - w (a₁ + stepShift
          (contMDiff_add_const_smul
            (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
              (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
            (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
              ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
          (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
            (Matrix.reindex e e Md))) hh₁ hch₁
          ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) u)) t := by
  rw [stampShift_of_lift_eq_zero _ _ _ hh₁ hch₁ hh₃ hch₃ hw hcw _ h1 h3 t]
  unfold gatedSineShift
  rw [show ∀ I : ℝ, q * (-2 * hh₃.deriv_periodic.lift ψ.2) * I
      = hh₃.deriv_periodic.lift ψ.2 * (-2 * (q * I)) from fun I => by ring]
  refine congrArg (fun z : ℝ => hh₃.deriv_periodic.lift ψ.2 * z) ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show _ = -2 * (q * (Real.sin (R * u) * (1 - (1 - w _))))
  rw [sectorEnergy_released_run e hHa hP hHR hf hb hc hcb c M pa r a₀ φ u, hM u, hχ,
    ← AddCircle.coe_add, Function.Periodic.lift_coe]
  ring

end Obs

/-! ### The quadrature of any clock with two levels -/

section AnyClock

variable {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Fintype κ] [DecidableEq κ] {Hc : Matrix (S × Fin 2) (S × Fin 2) ℂ}
  {Ha P : Matrix ι ι ℂ} {f : ℝ → ℝ}

/-- ★ **The quadrature along the released run is the clock's own**, whatever the clock's
energy is and wherever the return carrier is: the clock runs freely beside the event
carrier. -/
theorem arenaObs_placedClockY_anyRun (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hf : Function.Periodic f 1) (hHc : Hc.IsHermitian) (φ : AddCircle (1 : ℝ))
    (u : ℝ) (pa : GenArena ι) (qc : GenArena (S × Fin 2)) (r : GenArena κ) :
    arenaObs (placedClockY ι S κ)
      (prodRay (arenaKick (idxCarrierU
          (kronecker_add_isHermitian hHa hHc)
          (kronecker_isHermitian hP (Matrix.isHermitian_one :
            (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ).IsHermitian)) hf φ u)
          (prodRay pa qc)) r)
      = arenaObs ((1 : Matrix S S ℂ) ⊗ₖ tickClockY) (arenaKick (idxFreeU hHc u) qc) := by
  rw [arenaKick_idxCarrierU_kronecker_add_prodRay hHa hP hHc, placedClockY,
    arenaObs_kronecker_one, arenaObs_one_kronecker]

/-- The quadrature's two rows. -/
theorem one_kronecker_tickClockY_mulVec_zero (Ψ : S × Fin 2 → ℂ) (p : S) :
    (((1 : Matrix S S ℂ) ⊗ₖ tickClockY) *ᵥ Ψ) (p, 0) = Complex.I * Ψ (p, 1) := by
  simp [Matrix.mulVec, dotProduct, tickClockY, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem one_kronecker_tickClockY_mulVec_one (Ψ : S × Fin 2 → ℂ) (p : S) :
    (((1 : Matrix S S ℂ) ⊗ₖ tickClockY) *ᵥ Ψ) (p, 1) = -Complex.I * Ψ (p, 0) := by
  simp [Matrix.mulVec, dotProduct, tickClockY, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- ★ **The quadrature at a ray**: minus twice the imaginary part of the coherence between
the two levels, over the squared norm. -/
theorem arenaObs_one_kronecker_tickClockY_mk {v : EuclideanSpace ℂ (S × Fin 2)}
    (hv : v ≠ 0) :
    arenaObs ((1 : Matrix S S ℂ) ⊗ₖ tickClockY) (Projectivization.mk ℂ v hv)
      = -2 * (∑ p, star (v (p, 0)) * v (p, 1)).im / ‖v‖ ^ 2 := by
  rw [arenaObs_mk_eq_inner]
  congr 1
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Complex.re_sum, Complex.im_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fin.sum_univ_two, toEuclideanLin_coord, toEuclideanLin_coord,
    one_kronecker_tickClockY_mulVec_zero, one_kronecker_tickClockY_mulVec_one]
  simp only [RCLike.inner_apply, Complex.star_def, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im]
  ring

/-- The quadrature after a kick, in the kicked vector's coordinates. -/
theorem arenaObs_one_kronecker_tickClockY_kick_mk (U : Matrix.unitaryGroup (S × Fin 2) ℂ)
    {v : EuclideanSpace ℂ (S × Fin 2)} (hv : v ≠ 0) :
    arenaObs ((1 : Matrix S S ℂ) ⊗ₖ tickClockY) (arenaKick U (Projectivization.mk ℂ v hv))
      = -2 * (∑ p, star ((U.val *ᵥ fun j => v j) (p, 0))
          * (U.val *ᵥ fun j => v j) (p, 1)).im / ‖v‖ ^ 2 := by
  have hU : (U.val)ᴴ * U.val = 1 := by
    have hmem := U.property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
  rw [arenaKick_mk _ hv, arenaObs_one_kronecker_tickClockY_mk,
    Matrix.norm_toEuclideanLin_of_isom hU v]
  simp only [toEuclideanLin_coord]

end AnyClock

/-! ### The instance: the arrival stops the count of any clock with two levels -/

section Instance

variable {N : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- **The prepared start of the arena with one added pointer**: the event packet at `θ`, the
clock on the ray `qc`, the return packet, the event pointer at `1/6` and the detector's
pointer at `1/12`, both fibres `0`. -/
def anyClockStart {J K : ℕ} (qc : GenArena (S × Fin 2)) {m n : ℕ} (hm : 0 < m)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (θ : ℝ) (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (e : ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    KSigma (N + 1) × KTorus :=
  ((idxArenaEquiv e (prodRay
      (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
      (qc))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
    ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

/-- **The prepared start with the stamp**: as `anyClockStart`, the stamp's pointer at `1/12`
on the fibre `0`. -/
def anyClockOneRunStart {J K : ℕ} (qc : GenArena (S × Fin 2)) {m n : ℕ} (hm : 0 < m)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (θ : ℝ) (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (e : ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    TriSigma N :=
  (anyClockStart qc hm hJ θ hn hK e,
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

set_option synthInstance.maxSize 1024 in
/-- **The tick readout of the arena of UD-295 with any clock of two levels**: the clock has
the sites `S` and the energy `Hc`, a Hermitian matrix on `S × Fin 2`. Pointer `0` is the
event's, pointer `1` the detector's, coupled to the arc from `π/2` of width `14/k` of the
return carrier's ring, pointer `2` the stamp's, coupled to the clock's quadrature `1 ⊗ Y`
through the window `arcWindow (1/6) (7/30) (1/6)` of the detector's angle. Every strength is
that of UD-295. -/
def anyClockReadout {J K : ℕ} (Hc : Matrix (S × Fin 2) (S × Fin 2) ℂ) (m k : ℕ)
    {n : ℕ} (hn : 0 < n)
    (hK : 640000 * n ^ 3 ≤ K + 1) (P : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
    (e : ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :=
  stampReadout
    (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ Hc)
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e ((P
            ⊗ₖ (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (S × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (S × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) ℂ)
        ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ)))))))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (placedClockY (ZMod (J + 1) × Fin 2) S
        (ZMod (K + 1) × Fin 2)))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)) (contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6))

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The arrival stops the count of any clock whose quadrature is a sine.** The arena
of UD-295 with the clock's energy any Hermitian `Hc` and its ray any `qc` such that the
quadrature reads `q sin(R u)` along the clock's free run, with `0 < R`, `0 < q` and
`13/100 ≤ q ρ/R ≤ 37/100`, `ρ = k/(1000 (m² + n²))` the stamp's rate: there is an open set
of starts of the whole arena, containing the prepared start, such that from each of its
starts, at every flow time `t` of
`[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, there is a number `c` for
which "the detector has counted `0` at `t_a = 1250 (m² + n²)(π/2 − 1/k) − θ`", "the detector
has counted `1` at `1250 (m² + n²)(π/2 + 6/k) − θ`" and "the stamp has counted `c` at `t`"
are recorded facts of the one run, and `|2π c − R t_a| ≤ 61π`. -/
theorem released_anyClock_open_starts {J K m n k : ℕ}
    {Hc : Matrix (S × Fin 2) (S × Fin 2) ℂ} (hHc : Hc.IsHermitian)
    (qc : GenArena (S × Fin 2)) {R q : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hY : ∀ u, arenaObs ((1 : Matrix S S ℂ) ⊗ₖ tickClockY)
      (arenaKick (idxFreeU hHc u) qc) = q * Real.sin (R * u))
    (hA1 : 13 / 100 * R ≤ q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (hA2 : q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) ≤ 37 / 100 * R)
    (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (anyClockOneRunStart qc hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (anyClockReadout Hc m k hn hK
            (regionProj (farHalf (J + 1))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - R * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)|
            ≤ 61 * Real.pi := by
  have hk : 2 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hρ0 : (0 : ℝ) < ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  obtain ⟨-, -, -, -, -, o6, o7, -, -, -, -, -, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  obtain ⟨m1, m2, m3⟩ := releasedStamp_numbers θ ha hb hkr
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hPh : (regionProj (farHalf (J + 1))).IsHermitian :=
    regionProj_isHermitian (farHalf (J + 1))
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hta : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
    sub_nonneg.2 (hθ1.trans o6)
  have ht2 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_nonneg.2 ((hθ1.trans o6).trans o7)
  have hab : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_le_sub_right o7 θ
  have hHs := contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ Hc)
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((regionProj (farHalf (J + 1)))
            ⊗ₖ (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (S × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ)
  have hGd :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (S × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) ℂ)
        ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ)))))))
  have hGd0 := releasedDetectorObs_nonpos e
    (ι := (ZMod (J + 1) × Fin 2) × (S × Fin 2))
    (Q := regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
    fun p => arenaObs_one_kronecker_regionProj_nonneg _ p
  have hGdb := abs_releasedObs_le_two e
    (M := (1 : Matrix ((ZMod (J + 1) × Fin 2) × (S × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) ℂ)
      ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
    (fun p => abs_arenaObs_one_kronecker_regionProj_le_one _ p)
  have hKc :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (placedClockY (ZMod (J + 1) × Fin 2) S
        (ZMod (K + 1) × Fin 2)))))
  have hKb := abs_releasedObs_le_two e
    (M := placedClockY (ZMod (J + 1) × Fin 2) S (ZMod (K + 1) × Fin 2))
    (fun p => abs_arenaObs_placedClockY_le_one p)
  have hhd := scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcd := contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hhc := scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcc := contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hw := arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)
  have hcw := contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6)
  have hWb := abs_windowObs_le_two hw
    (fun x => by
      rw [abs_of_nonneg (arcWindow_nonneg _ _ _ _)]
      exact arcWindow_le_one _ _ _ _) hKb
  have hσe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hneg : hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ)) < 0 := by
    have h := hσe
    have hσ0 : (0 : ℝ) < (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
    linarith
  have habs : |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
      = (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos (by positivity)]
  have hl' : hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
      = -(((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) / 2) := by
    have h := hρe
    linarith
  have E1 : ∀ t : ℝ, stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) t
      = returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) hhd
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t := fun t =>
    (stepShift_released e (kronecker_add_isHermitian hH' hHc)
      (kronecker_isHermitian hPh (Matrix.isHermitian_one :
        (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ).IsHermitian))
      hHR
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      hhd (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd 1
      (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
      (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (qc))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
      (0 : AddCircle (1 : ℝ))
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
      (scaledTrainF_lift_zero _) t).trans
    (returnDetectorShift_kronecker_add hH' hPh hHc hHR _ hhd _ 1 _ _ _ _ _ _ _ t)
  have d0 := stepShift_zero hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e)
  have E3 : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (anyClockOneRunStart qc hm hJ θ hn hK e) t
      = gatedSineShift (q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        R
        (fun u => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
          (1 / 12 + stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) u)) t :=
    fun t => by
      have h := stampShift_released_scaledSine e (kronecker_add_isHermitian hH' hHc)
        (kronecker_isHermitian hPh (Matrix.isHermitian_one :
          (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ).IsHermitian))
        hHR
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        hhd hhc hw (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd hcc hcw 1
        ((1 : Matrix _ _ ℂ) ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
        (placedClockY (ZMod (J + 1) × Fin 2) S (ZMod (K + 1) × Fin 2))
        (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (qc))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ))
        (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _)
        (R := R) (q := q)
        (fun u => (arenaObs_placedClockY_anyRun hH' hPh _ hHc _ u _ _ _).trans (hY u))
        (1 / 12) rfl t
      dsimp only at h
      rw [hρe] at h
      exact h
  have hWc : Continuous fun u : ℝ => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
      (1 / 12 + stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) u) :=
    continuous_const.sub (hcw.continuous.comp
      (continuous_const.add
        (continuous_stepShift_time hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e))))
  obtain ⟨b1, b2, b3⟩ := released_arc_shift_bounds hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1
  have hbc : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) :=
    sub_le_sub_right m3 θ
  have hTAC : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) := hab.trans hbc
  have hmono := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (anyClockStart qc hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ)
  have dm : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) a
        ≤ stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) b := fun a b h1 h2 h3 =>
    hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have dA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      0 ≤ stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) u ≤ 1 / 100 := by
    intro u h1 h2
    have e1 := dm 0 u le_rfl h1 (h2.trans hTAC)
    rw [d0] at e1
    exact ⟨e1, (dm u _ h1 h2 hTAC).trans ((E1 _).le.trans b1)⟩
  have dB : ∀ u, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      9 / 25 ≤ stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) u ≤ 17 / 20 := by
    intro u h1 h2
    have e1 : |stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) u
        - stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e)
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)|
        ≤ |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
          * (2 * (u - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))) :=
      abs_stepShift_sub_le hHs hGd hhd hcd hGdb (anyClockStart qc hm hJ θ hn hK e) h1
    rw [habs] at e1
    have e2 : (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
        * (2 * (u - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)))
        ≤ 2 / 11 := by
      rw [← m1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3 := abs_le.1 e1
    have e4 := (E1
      (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)).le.trans b3
    exact ⟨(b2.trans (E1 _).ge).trans (dm _ u ht2 h1 h2), by linarith [e3.2]⟩
  have gA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) u) = 1 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dA u h1 h2
      exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_le]; constructor <;> linarith)
  have gB : ∀ u, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) u) = 0 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dB u h1 h2
      have hnn : 0 ≤ 1 / 12
          + stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) u - 1 / 6 := by
        linarith
      exact arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_of_nonneg hnn]; linarith) (by rw [abs_of_nonneg hnn]; linarith)
  have hopen2 : ∀ t, 0 ≤ t →
      t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (anyClockOneRunStart qc hm hJ θ hn hK e) t
        - (q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          / R
          * (1 - Real.cos (R * t))|
        ≤ 0 := fun t h1 h2 => by
    rw [E3 t]
    refine (abs_gatedSineShift_sub_swing_le hWc hR.ne' (mul_nonneg hq.le hρ0.le) h1 (ε := 0)
      fun u hu0 hu1 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gA u hu0 (hu1.trans h2), sub_self]
    exact ⟨le_rfl, le_rfl⟩
  have hclosed2 : ∀ s t,
      (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ s →
      s ≤ t → t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (anyClockOneRunStart qc hm hJ θ hn hK e) t
        - stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (anyClockOneRunStart qc hm hJ θ hn hK e) s|
        ≤ 0 := fun s t h1 h2 h3 => by
    rw [E3 t, E3 s]
    refine (abs_gatedSineShift_sub_le hWc (mul_nonneg hq.le hρ0.le) h2 (C := 0)
      fun u hu1 hu2 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gB u (h1.trans hu1) (hu2.trans h3)]
    norm_num
  obtain ⟨τ, bd, hτ1, hbd0, hbd2, hz1⟩ := exists_mem_stampArrivalStarts hHs hGd hKc hhd hcd
    hhc hcc hw hcw (anyClockStart qc hm hJ θ hn hK e)
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hta hab
    (hmono.mono (Icc_subset_Icc_right hbc))
    ((E1 _).trans_lt (lt_of_le_of_lt b1 (by norm_num)))
    (lt_of_lt_of_le (by norm_num) (b2.trans (E1 _).ge))
    (by linarith [(dB _ le_rfl hbc).2])
  have hz2 : (anyClockOneRunStart qc hm hJ θ hn hK e)
      ∈ stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (anyClockOneRunStart qc hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) (1 / 200)
        (101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (1 / 12) (1 / 200) :=
    mem_stampReadingStarts_self hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ (by norm_num)
      (by
        show 2 * |hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))| < _
        rw [hl', abs_neg, abs_of_pos (by positivity)]
        linarith)
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨_, (isOpen_stampArrivalStarts hHs hGd hKc hhd hcd hhc hcc hw hcw τ bd _).inter
    (isOpen_stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ _ _ _ _), ⟨hz1, hz2⟩,
    fun z hz => ?_⟩
  have hcount := stamp_arrival_reading hHs hGd hKc hhd hcd hhc hcc hw hcw hWb hR
    (div_pos (mul_pos hq hρ0) hR) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 200)
    hτ1 hbd0 hbd2 hta hab hbc hopen2 hclosed2 hz.1 hz.2 (by norm_num) (by norm_num)
    (by linarith [(le_div_iff₀ hR).2 hA1]) (by linarith [(div_le_iff₀ hR).2 hA2]) (by norm_num)
  intro t h1 h2
  obtain ⟨c, hc, hbd⟩ := hcount t h1 h2
  refine ⟨c, hc, ?_⟩
  rw [m2] at hbd
  have hA := abs_le.1 hbd
  rw [abs_le]
  constructor <;> linarith [hA.1, hA.2]

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control, on an open set of starts.** With the event pointer coupled to nothing
(`P = 0`): from each start of an open set containing the prepared one, at every flow time
`t` of `[0, 1250 (m² + n²)(π/2 + 6/k) − θ]`, there is a number `c` for which "the detector
has counted `0` at `1250 (m² + n²)(π/2 + 6/k) − θ`" and "the stamp has counted `c` at `t`"
are recorded facts of the one run, and `|2π c − R t| ≤ 2π`. -/
theorem released_anyClock_idle_open_starts {J K m n k : ℕ}
    {Hc : Matrix (S × Fin 2) (S × Fin 2) ℂ} (hHc : Hc.IsHermitian)
    (qc : GenArena (S × Fin 2)) {R q : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hY : ∀ u, arenaObs ((1 : Matrix S S ℂ) ⊗ₖ tickClockY)
      (arenaKick (idxFreeU hHc u) qc) = q * Real.sin (R * u))
    (hA1 : 13 / 100 * R ≤ q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (hA2 : q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) ≤ 37 / 100 * R)
    (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (anyClockOneRunStart qc hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (anyClockReadout Hc m k hn hK
            (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - R * t|
            ≤ 2 * Real.pi := by
  have hk : 2 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hρ0 : (0 : ℝ) < ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  obtain ⟨-, -, -, -, -, o6, o7, -, -, -, -, -, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  obtain ⟨m1, m2, m3⟩ := releasedStamp_numbers θ ha hb hkr
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hPh : (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian :=
    Matrix.isHermitian_zero
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hta : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
    sub_nonneg.2 (hθ1.trans o6)
  have ht2 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_nonneg.2 ((hθ1.trans o6).trans o7)
  have hab : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_le_sub_right o7 θ
  have hHs := contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ Hc)
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (S × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ)
  have hGd :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (S × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) ℂ)
        ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ)))))))
  have hGd0 := releasedDetectorObs_nonpos e
    (ι := (ZMod (J + 1) × Fin 2) × (S × Fin 2))
    (Q := regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
    fun p => arenaObs_one_kronecker_regionProj_nonneg _ p
  have hGdb := abs_releasedObs_le_two e
    (M := (1 : Matrix ((ZMod (J + 1) × Fin 2) × (S × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) ℂ)
      ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
    (fun p => abs_arenaObs_one_kronecker_regionProj_le_one _ p)
  have hKc :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (placedClockY (ZMod (J + 1) × Fin 2) S
        (ZMod (K + 1) × Fin 2)))))
  have hKb := abs_releasedObs_le_two e
    (M := placedClockY (ZMod (J + 1) × Fin 2) S (ZMod (K + 1) × Fin 2))
    (fun p => abs_arenaObs_placedClockY_le_one p)
  have hhd := scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcd := contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hhc := scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcc := contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hw := arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)
  have hcw := contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6)
  have hWb := abs_windowObs_le_two hw
    (fun x => by
      rw [abs_of_nonneg (arcWindow_nonneg _ _ _ _)]
      exact arcWindow_le_one _ _ _ _) hKb
  have hσe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hneg : hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ)) < 0 := by
    have h := hσe
    have hσ0 : (0 : ℝ) < (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
    linarith
  have habs : |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
      = (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos (by positivity)]
  have hl' : hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
      = -(((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) / 2) := by
    have h := hρe
    linarith
  have E1 : ∀ t : ℝ, stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) t
      = returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) hhd
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t := fun t =>
    (stepShift_released e (kronecker_add_isHermitian hH' hHc)
      (kronecker_isHermitian hPh (Matrix.isHermitian_one :
        (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ).IsHermitian))
      hHR
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      hhd (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd 1
      (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
      (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (qc))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
      (0 : AddCircle (1 : ℝ))
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
      (scaledTrainF_lift_zero _) t).trans
    (returnDetectorShift_kronecker_add hH' hPh hHc hHR _ hhd _ 1 _ _ _ _ _ _ _ t)
  have d0 := stepShift_zero hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e)
  have E3 : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (anyClockOneRunStart qc hm hJ θ hn hK e) t
      = gatedSineShift (q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        R
        (fun u => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
          (1 / 12 + stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) u)) t :=
    fun t => by
      have h := stampShift_released_scaledSine e (kronecker_add_isHermitian hH' hHc)
        (kronecker_isHermitian hPh (Matrix.isHermitian_one :
          (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ).IsHermitian))
        hHR
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        hhd hhc hw (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd hcc hcw 1
        ((1 : Matrix _ _ ℂ) ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
        (placedClockY (ZMod (J + 1) × Fin 2) S (ZMod (K + 1) × Fin 2))
        (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (qc))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ))
        (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _)
        (R := R) (q := q)
        (fun u => (arenaObs_placedClockY_anyRun hH' hPh _ hHc _ u _ _ _).trans (hY u))
        (1 / 12) rfl t
      dsimp only at h
      rw [hρe] at h
      exact h
  have hWc : Continuous fun u : ℝ => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
      (1 / 12 + stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) u) :=
    continuous_const.sub (hcw.continuous.comp
      (continuous_const.add
        (continuous_stepShift_time hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e))))
  have d1 := released_arc_idle_shift_le hk5 hm hn hnk hJ hK hθ0 hθ1
  have hmono := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (anyClockStart qc hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
  have dm : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) a
        ≤ stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) b := fun a b h1 h2 h3 =>
    hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have dA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      0 ≤ stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) u ≤ 1 / 100 := by
    intro u h1 h2
    have e1 := dm 0 u le_rfl h1 h2
    rw [d0] at e1
    exact ⟨e1, (dm u _ h1 h2 le_rfl).trans ((E1 _).le.trans d1)⟩
  have gA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (anyClockStart qc hm hJ θ hn hK e) u) = 1 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dA u h1 h2
      exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_le]; constructor <;> linarith)
  have hopen2 : ∀ t, 0 ≤ t →
      t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (anyClockOneRunStart qc hm hJ θ hn hK e) t
        - (q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          / R
          * (1 - Real.cos (R * t))|
        ≤ 0 := fun t h1 h2 => by
    rw [E3 t]
    refine (abs_gatedSineShift_sub_swing_le hWc hR.ne' (mul_nonneg hq.le hρ0.le) h1 (ε := 0)
      fun u hu0 hu1 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gA u hu0 (hu1.trans h2), sub_self]
    exact ⟨le_rfl, le_rfl⟩
  have hz1 : (anyClockOneRunStart qc hm hJ θ hn hK e)
      ∈ stampZeroStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    mem_stampZeroStarts_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw
      (anyClockStart qc hm hJ θ hn hK e)
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hmono
      ((E1 _).trans_lt (lt_of_le_of_lt d1 (by norm_num)))
  have hz2 : (anyClockOneRunStart qc hm hJ θ hn hK e)
      ∈ stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (anyClockOneRunStart qc hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) (1 / 200)
        (101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (1 / 12) (1 / 200) :=
    mem_stampReadingStarts_self hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ (by norm_num)
      (by
        show 2 * |hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))| < _
        rw [hl', abs_neg, abs_of_pos (by positivity)]
        linarith)
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨_, (isOpen_stampZeroStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _).inter
    (isOpen_stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ _ _ _ _), ⟨hz1, hz2⟩,
    fun z hz => ?_⟩
  exact stamp_idle_reading hHs hGd hKc hhd hcd hhc hcc hw hcw hR
    (div_pos (mul_pos hq hρ0) hR) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 200)
    hopen2 hz.1 hz.2 (by norm_num) (by norm_num)
    (by linarith [(le_div_iff₀ hR).2 hA1]) (by linarith [(div_le_iff₀ hR).2 hA2])

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The arrival stops the count of any such clock, from a set of starts of positive
measure** for the measure of the dynamics. -/
theorem released_anyClock_measure_pos {J K m n k : ℕ}
    {Hc : Matrix (S × Fin 2) (S × Fin 2) ℂ} (hHc : Hc.IsHermitian)
    (qc : GenArena (S × Fin 2)) {R q : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hY : ∀ u, arenaObs ((1 : Matrix S S ℂ) ⊗ₖ tickClockY)
      (arenaKick (idxFreeU hHc u) qc) = q * Real.sin (R * u))
    (hA1 : 13 / 100 * R ≤ q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (hA2 : q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) ≤ 37 / 100 * R)
    (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (anyClockReadout Hc m k hn hK
            (regionProj (farHalf (J + 1))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - R * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)|
            ≤ 61 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_anyClock_open_starts hHc qc hR hq hY hA1 hA2 hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 e
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control, from a set of starts of positive measure.** -/
theorem released_anyClock_idle_measure_pos {J K m n k : ℕ}
    {Hc : Matrix (S × Fin 2) (S × Fin 2) ℂ} (hHc : Hc.IsHermitian)
    (qc : GenArena (S × Fin 2)) {R q : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hY : ∀ u, arenaObs ((1 : Matrix S S ℂ) ⊗ₖ tickClockY)
      (arenaKick (idxFreeU hHc u) qc) = q * Real.sin (R * u))
    (hA1 : 13 / 100 * R ≤ q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (hA2 : q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) ≤ 37 / 100 * R)
    (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (anyClockReadout Hc m k hn hK
            (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - R * t|
            ≤ 2 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_anyClock_idle_open_starts hHc qc hR hq hY hA1 hA2 hk5 hm hn hnk hmn hJ hK hθ0 hθ1 e
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

end Instance

/-! ### Of two clocks, the slower has counted less -/

section Compare

variable {N : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

set_option synthInstance.maxSize 1024 in
/-- ★★★ **Of two rays of one clock, the one with the slower quadrature has counted less when
the arrival's record stops the count.** One arena and one energy; two prepared starts that
differ only in the clock's ray, `qc` with the quadrature `q sin(R u)` and `qc'` with
`q' sin(R' u)`, both within the stamp's range. If `R' t_a + 122π < R t_a`,
`t_a = 1250 (m² + n²)(π/2 − 1/k) − θ`, there are two open sets of starts of positive measure,
one around each prepared start, such that for every start `z` of the first and `z'` of the
second and all flow times `t`, `t'` of the window, the stamp has counted `c` at `t` in the
run from `z` and `c'` at `t'` in the run from `z'`, each with the detector's two counts as
facts of the same run, and `c' < c`. -/
theorem released_anyClock_slower_counts_less {J K m n k : ℕ}
    {Hc : Matrix (S × Fin 2) (S × Fin 2) ℂ} (hHc : Hc.IsHermitian)
    (qc qc' : GenArena (S × Fin 2)) {R q R' q' : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hY : ∀ u, arenaObs ((1 : Matrix S S ℂ) ⊗ₖ tickClockY)
      (arenaKick (idxFreeU hHc u) qc) = q * Real.sin (R * u))
    (hA1 : 13 / 100 * R ≤ q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (hA2 : q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) ≤ 37 / 100 * R)
    (hR' : 0 < R') (hq' : 0 < q')
    (hY' : ∀ u, arenaObs ((1 : Matrix S S ℂ) ⊗ₖ tickClockY)
      (arenaKick (idxFreeU hHc u) qc') = q' * Real.sin (R' * u))
    (hA1' : 13 / 100 * R' ≤ q' * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (hA2' : q' * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) ≤ 37 / 100 * R')
    (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (hsep : R' * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
        + 122 * Real.pi
      < R * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
    (e : ((ZMod (J + 1) × Fin 2) × (S × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U U' : Set (TriSigma N), IsOpen U ∧ IsOpen U'
      ∧ (anyClockOneRunStart qc hm hJ θ hn hK e) ∈ U
      ∧ (anyClockOneRunStart qc' hm hJ θ hn hK e) ∈ U'
      ∧ 0 < ((echoVolume N).prod (volume : Measure KTorus)) U
      ∧ 0 < ((echoVolume N).prod (volume : Measure KTorus)) U'
      ∧ ∀ z ∈ U, ∀ z' ∈ U', ∀ t t',
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t' →
        t' ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c c' : ℕ,
          z ∈ compatibleSet (anyClockReadout Hc m k hn hK
            (regionProj (farHalf (J + 1))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ z' ∈ compatibleSet (anyClockReadout Hc m k hn hK
            (regionProj (farHalf (J + 1))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t' c']
          ∧ c' < c := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_anyClock_open_starts hHc qc hR hq hY hA1 hA2 hk5 hm hn hmk hnk hmn hmn' hJ hK
      hθ0 hθ1 e
  obtain ⟨U', hU', hx', hsub'⟩ :=
    released_anyClock_open_starts hHc qc' hR' hq' hY' hA1' hA2' hk5 hm hn hmk hnk hmn hmn' hJ
      hK hθ0 hθ1 e
  have := isOpenPosMeasure_stampMeasure N
  refine ⟨U, U', hU, hU', hx, hx', hU.measure_pos _ ⟨_, hx⟩, hU'.measure_pos _ ⟨_, hx'⟩,
    fun z hz z' hz' t t' h1 h2 h1' h2' => ?_⟩
  obtain ⟨c, hc, hb⟩ := hsub z hz t h1 h2
  obtain ⟨c', hc', hb'⟩ := hsub' z' hz' t' h1' h2'
  refine ⟨c, c', hc, hc', ?_⟩
  have e1 := (abs_le.1 hb).1
  have e2 := (abs_le.1 hb').2
  have hπ := Real.pi_pos
  have h3 : (c' : ℝ) * (2 * Real.pi) < (c : ℝ) * (2 * Real.pi) := by linarith
  exact_mod_cast lt_of_mul_lt_mul_right h3 (by positivity)

end Compare

/-! ### UA-12's device in one momentum -/

section Device

variable {M : ℕ}

/-- **The cosine between the upper-band spinors of the two levels** at the momentum angle
`θ`: the amplitude of the device's quadrature in one momentum. -/
def levelAlign (J μ₀ μ₁ θ : ℝ) : ℝ :=
  ((μ₀ + bandE J μ₀ θ) * (μ₁ + bandE J μ₁ θ) + (2 * J * Real.sin θ) ^ 2)
    / (spinNorm J μ₀ θ * spinNorm J μ₁ θ)

/-- ★ **The spinors of the two levels are nearly parallel**:
`1 − ((μ₁ − μ₀)/μ₀)² ≤ levelAlign ≤ 1`. -/
theorem levelAlign_mem {J μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁) (θ : ℝ) :
    1 - ((μ₁ - μ₀) / μ₀) ^ 2 ≤ levelAlign J μ₀ μ₁ θ ∧ levelAlign J μ₀ μ₁ θ ≤ 1 := by
  have h1 : 0 < μ₁ := h0.trans_le h01
  have hn0 := spinNorm_pos (J := J) h0 θ
  have hn1 := spinNorm_pos (J := J) h1 θ
  obtain ⟨hlo, hhi⟩ := level_align h0 h01 (2 * J * Real.sin θ)
  have e0 : spinNorm J μ₀ θ = Real.sqrt ((μ₀ + dispE μ₀ (2 * J * Real.sin θ)) ^ 2
      + (2 * J * Real.sin θ) ^ 2) := rfl
  have e1 : spinNorm J μ₁ θ = Real.sqrt ((μ₁ + dispE μ₁ (2 * J * Real.sin θ)) ^ 2
      + (2 * J * Real.sin θ) ^ 2) := rfl
  rw [← e0, ← e1] at hlo hhi
  have hP : 0 < spinNorm J μ₀ θ * spinNorm J μ₁ θ := mul_pos hn0 hn1
  have hq1 : (μ₀ + bandE J μ₀ θ) * (μ₁ + bandE J μ₁ θ) + (2 * J * Real.sin θ) ^ 2
      ≤ spinNorm J μ₀ θ * spinNorm J μ₁ θ := hhi
  have hq0 : (1 - ((μ₁ - μ₀) / μ₀) ^ 2) * (spinNorm J μ₀ θ * spinNorm J μ₁ θ)
      ≤ (μ₀ + bandE J μ₀ θ) * (μ₁ + bandE J μ₁ θ) + (2 * J * Real.sin θ) ^ 2 := hlo
  unfold levelAlign
  exact ⟨(le_div_iff₀ hP).2 hq0, (div_le_one hP).2 hq1⟩

/-- The device in one momentum has norm `1`. -/
theorem deviceNorm_devicePacket_singleton {J μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h1 : 0 < μ₁)
    (p : ℤ) (t : ℝ) :
    deviceNorm (devicePacket (L := M + 1) J μ₀ μ₁ {p} (fun _ => 1) t) = 1 := by
  rw [(device_observables J μ₀ μ₁ {p} (fun _ => 1) t).1,
    chainInner_packet_unitAmp h0 (distinct_singleton p),
    chainInner_packet_unitAmp h1 (distinct_singleton p)]
  simp
  norm_num

theorem devicePacket_singleton_ne_zero {J μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h1 : 0 < μ₁) (p : ℤ) :
    devicePacket (L := M + 1) J μ₀ μ₁ {p} (fun _ => 1) 0 ≠ 0 := fun h => by
  have h2 := deviceNorm_devicePacket_singleton (M := M) (J := J) h0 h1 p 0
  rw [h] at h2
  simp [deviceNorm] at h2

/-- **The ray of UA-12's device in the one momentum `p`**: both levels in the upper-band
mode of momentum `p`, each at its own rest energy, with equal weight. It has a definite
motion and no place. -/
def deviceModeRay {J μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h1 : 0 < μ₁) (p : ℤ) :
    GenArena ((ZMod (M + 1) × Fin 2) × Fin 2) :=
  deviceRay (devicePacket (L := M + 1) J μ₀ μ₁ {p} (fun _ => 1) 0)
    (devicePacket_singleton_ne_zero h0 h1 p)

/-- ★★★ **The quadrature of the device in one momentum is a sine at the rate of that
momentum**: `⟨1 ⊗ Y⟩ = levelAlign · sin(R(p) u)` along the device's free run, with
`R(p) = E₁(p) − E₀(p)` the splitting of the two levels' band energies at the momentum `p`
(`levelClockRate`). The rate depends on the device's motion. -/
theorem arenaObs_quadrature_deviceModeRay_run {J μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h1 : 0 < μ₁)
    (p : ℤ) (u : ℝ) :
    arenaObs ((1 : Matrix (ZMod (M + 1) × Fin 2) (ZMod (M + 1) × Fin 2) ℂ) ⊗ₖ tickClockY)
        (arenaKick (idxFreeU (deviceHam_isHermitian (L := M + 1) J μ₀ μ₁) u)
          (deviceModeRay (J := J) h0 h1 p))
      = levelAlign J μ₀ μ₁ (angleZ (M + 1) p)
        * Real.sin (levelClockRate μ₀ μ₁ (2 * J * Real.sin (angleZ (M + 1) p)) * u) := by
  unfold deviceModeRay deviceRay
  rw [arenaObs_one_kronecker_tickClockY_kick_mk, idxFreeU_deviceHam_val, norm_sq_toLp_device,
    deviceNorm_devicePacket_singleton h0 h1, Complex.one_re, div_one]
  show -2 * (deviceCoherence (deviceProp (L := M + 1) J μ₀ μ₁ u
      *ᵥ devicePacket (L := M + 1) J μ₀ μ₁ {p} (fun _ => 1) 0)).im = _
  rw [deviceCoherence_single, (device_observables J μ₀ μ₁ {p} (fun _ => 1) 0).2.2,
    levelCoherence_eq J μ₀ μ₁ (distinct_singleton p), Finset.sum_singleton,
    levelWeight_unitAmp h0 h1, norm_one, one_pow, one_mul]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [← Complex.ofReal_mul, mul_comm Complex.I]
  have him : ∀ a x : ℝ, (Complex.exp ((x : ℂ) * Complex.I) * (1 / 2 * (a : ℂ))).im
      = 1 / 2 * a * Real.sin x := fun a x => by
    have h2 : ((1 / 2 : ℂ) * (a : ℂ)) = ((1 / 2 * a : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h2, Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hs : Real.sin (-levelClockRate μ₀ μ₁ (2 * J * Real.sin (angleZ (M + 1) p)) * u)
      = -Real.sin (levelClockRate μ₀ μ₁ (2 * J * Real.sin (angleZ (M + 1) p)) * u) := by
    rw [neg_mul, Real.sin_neg]
  rw [him, levelAlign, hs]
  ring

end Device

/-! ### The device as the stamp's clock -/

section DeviceInstance

variable {N M : ℕ}

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A moving device has counted less than a slower-moving one when the arrival's
record stops the count.** The arena of UD-295 with UA-12's device `deviceHam Jc μ₀ μ₁` on a
ring of `M + 1` sites as the stamp's clock, `μ₀ < μ₁ < 2 μ₀`. Two prepared starts that
differ only in the device's momentum: `p` with the rate `R(p)` and `p'` with the rate
`R(p')`, both within the stamp's range. If `R(p') t_a + 122π < R(p) t_a` there are two
open sets of starts of positive measure, one around each prepared start, such that the
stamp's stopped count from any start of the second is smaller than from any start of the
first, each count a fact of its run together with the detector's two counts. -/
theorem released_deviceClock_slower_counts_less {J K m n k : ℕ} {Jc μ₀ μ₁ : ℝ}
    (h0 : 0 < μ₀) (h01 : μ₀ < μ₁) (h12 : μ₁ < 2 * μ₀) (p p' : ℤ)
    (hA1 : 13 / 100 * levelClockRate μ₀ μ₁ (2 * Jc * Real.sin (angleZ (M + 1) p))
      ≤ levelAlign Jc μ₀ μ₁ (angleZ (M + 1) p)
        * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (hA2 : levelAlign Jc μ₀ μ₁ (angleZ (M + 1) p)
        * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ≤ 37 / 100 * levelClockRate μ₀ μ₁ (2 * Jc * Real.sin (angleZ (M + 1) p)))
    (hA1' : 13 / 100 * levelClockRate μ₀ μ₁ (2 * Jc * Real.sin (angleZ (M + 1) p'))
      ≤ levelAlign Jc μ₀ μ₁ (angleZ (M + 1) p')
        * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (hA2' : levelAlign Jc μ₀ μ₁ (angleZ (M + 1) p')
        * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ≤ 37 / 100 * levelClockRate μ₀ μ₁ (2 * Jc * Real.sin (angleZ (M + 1) p')))
    (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (hsep : levelClockRate μ₀ μ₁ (2 * Jc * Real.sin (angleZ (M + 1) p'))
          * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
        + 122 * Real.pi
      < levelClockRate μ₀ μ₁ (2 * Jc * Real.sin (angleZ (M + 1) p))
          * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
    (e : ((ZMod (J + 1) × Fin 2) × ((ZMod (M + 1) × Fin 2) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U U' : Set (TriSigma N), IsOpen U ∧ IsOpen U'
      ∧ (anyClockOneRunStart (deviceModeRay (J := Jc) h0 (h0.trans h01) p) hm hJ θ hn hK e) ∈ U
      ∧ (anyClockOneRunStart (deviceModeRay (J := Jc) h0 (h0.trans h01) p') hm hJ θ hn hK e)
        ∈ U'
      ∧ 0 < ((echoVolume N).prod (volume : Measure KTorus)) U
      ∧ 0 < ((echoVolume N).prod (volume : Measure KTorus)) U'
      ∧ ∀ z ∈ U, ∀ z' ∈ U', ∀ t t',
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t' →
        t' ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c c' : ℕ,
          z ∈ compatibleSet (anyClockReadout (deviceHam (L := M + 1) Jc μ₀ μ₁) m k hn hK
            (regionProj (farHalf (J + 1))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ z' ∈ compatibleSet (anyClockReadout (deviceHam (L := M + 1) Jc μ₀ μ₁) m k hn hK
            (regionProj (farHalf (J + 1))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t' c']
          ∧ c' < c := by
  have h1 : 0 < μ₁ := h0.trans h01
  have hq : ∀ θ' : ℝ, 0 < levelAlign Jc μ₀ μ₁ θ' := fun θ' => by
    refine lt_of_lt_of_le ?_ (levelAlign_mem (J := Jc) h0 h01.le θ').1
    have hx : (μ₁ - μ₀) / μ₀ < 1 := by
      rw [div_lt_one h0]
      linarith
    have hx0 : 0 ≤ (μ₁ - μ₀) / μ₀ := div_nonneg (by linarith) h0.le
    nlinarith
  exact released_anyClock_slower_counts_less (deviceHam_isHermitian (L := M + 1) Jc μ₀ μ₁)
    (deviceModeRay h0 h1 p) (deviceModeRay h0 h1 p')
    (levelClockRate_pos h0 h01 _) (hq _)
    (fun u => arenaObs_quadrature_deviceModeRay_run h0 h1 p u) hA1 hA2
    (levelClockRate_pos h0 h01 _) (hq _)
    (fun u => arenaObs_quadrature_deviceModeRay_run h0 h1 p' u) hA1' hA2'
    hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 hsep e

end DeviceInstance

/-! ### A device at rest and the same device with momentum -/

section Example

/-- `√((4a)² + (3a)²) = 5a`. -/
theorem dispE_four_three {a : ℝ} (ha : 0 ≤ a) : dispE (4 * a) (3 * a) = 5 * a := by
  rw [dispE, show (4 * a) ^ 2 + (3 * a) ^ 2 = (5 * a) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- ★★ **The two rates of the example.** Rest energies `4a` and `4a + Δ` with `0 < Δ ≤ a`: at
rest the rate is `Δ`; at the momentum term `3a`, where the lower level's energy is `5a`, it
is between `(4/5) Δ` and `(43/50) Δ`. The factor `4/5` is `μ₀/E₀ = √(1 − (3/5)²)`, with
`3/5` the momentum term over the energy (`div_dispE_eq_sqrt`). -/
theorem movingClock_rates {a Δ : ℝ} (hΔ : 0 < Δ) (ha : Δ ≤ a) :
    levelClockRate (4 * a) (4 * a + Δ) 0 = Δ
      ∧ 4 / 5 * Δ ≤ levelClockRate (4 * a) (4 * a + Δ) (3 * a)
      ∧ levelClockRate (4 * a) (4 * a + Δ) (3 * a) ≤ 43 / 50 * Δ := by
  have ha0 : 0 < a := hΔ.trans_le ha
  have h0 : (0 : ℝ) < 4 * a := by positivity
  obtain ⟨hlo, hhi⟩ := clockRate_mem h0 (by linarith : 4 * a ≤ 4 * a + Δ) (3 * a)
  refine ⟨?_, ?_, ?_⟩
  · rw [clockRate_zero h0.le (by linarith)]
    ring
  · rw [dispE_four_three ha0.le] at hlo
    have e : (4 * a + Δ - 4 * a) * (4 * a / (5 * a)) = 4 / 5 * Δ := by
      field_simp
      ring
    rw [e] at hlo
    exact hlo
  · have hE := dispE_pos (by linarith : 0 < 4 * a + Δ) (3 * a)
    have hle : (4 * a + Δ) / dispE (4 * a + Δ) (3 * a) ≤ 43 / 50 := by
      rw [div_le_iff₀ hE]
      have h1 : 50 / 43 * (4 * a + Δ) ≤ dispE (4 * a + Δ) (3 * a) := by
        rw [dispE]
        refine Real.le_sqrt_of_sq_le ?_
        nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 4 * a + Δ)
          (by linarith : 4 * a + Δ ≤ 5 * a) 2, sq_nonneg a]
      linarith
    calc levelClockRate (4 * a) (4 * a + Δ) (3 * a)
        ≤ (4 * a + Δ - 4 * a) * ((4 * a + Δ) / dispE (4 * a + Δ) (3 * a)) := hhi
      _ ≤ (4 * a + Δ - 4 * a) * (43 / 50) := mul_le_mul_of_nonneg_left hle (by linarith)
      _ = 43 / 50 * Δ := by ring

/-- ★ **The counts of the example differ by more than the two errors.** For `κ ≥ 700` and
`a ≤ b`: a rate at most `43/50` of `Δ = κ/(250 (a + b))` gives, over the flow time
`t_a = 1250 (a + b)(π/2 − 1/κ) − θ`, a phase smaller than that of `Δ` by more than `122π`. -/
theorem movingClock_separation {a b κ θ R' : ℝ} (ha : 0 < a) (hab : a ≤ b) (hκ : 700 ≤ κ)
    (hθ : θ ≤ 1250 * a * (Real.pi / 2 - 1 / κ))
    (hR' : R' ≤ 43 / 50 * (κ / (250 * (a + b)))) :
    R' * (1250 * (a + b) * (Real.pi / 2 - 1 / κ) - θ) + 122 * Real.pi
      < κ / (250 * (a + b)) * (1250 * (a + b) * (Real.pi / 2 - 1 / κ) - θ) := by
  have hκ0 : 0 < κ := by linarith
  have hS : 0 < a + b := by linarith
  have hπ := Real.pi_gt_three
  have h1k : 1 / κ ≤ 1 / 700 := one_div_le_one_div_of_le (by norm_num) hκ
  have hκx : κ * (Real.pi / 2 - 1 / κ) = κ * Real.pi / 2 - 1 := by
    field_simp
  have hx0 : 0 < Real.pi / 2 - 1 / κ := by linarith
  have hta : 1250 * b * (Real.pi / 2 - 1 / κ)
      ≤ 1250 * (a + b) * (Real.pi / 2 - 1 / κ) - θ := by linarith
  have hta0 : 0 ≤ 1250 * (a + b) * (Real.pi / 2 - 1 / κ) - θ :=
    le_trans (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hx0.le) hta
  have hD0 : 0 < κ / (250 * (a + b)) := by positivity
  have hb : 1 / 2 ≤ b / (a + b) := by
    rw [le_div_iff₀ hS]
    linarith
  have hDb : 5 / 2 * (κ * (Real.pi / 2 - 1 / κ))
      ≤ κ / (250 * (a + b)) * (1250 * b * (Real.pi / 2 - 1 / κ)) := by
    have e : κ / (250 * (a + b)) * (1250 * b * (Real.pi / 2 - 1 / κ))
        = 5 * (κ * (Real.pi / 2 - 1 / κ)) * (b / (a + b)) := by
      field_simp
      ring
    rw [e]
    nlinarith [mul_nonneg hκ0.le hx0.le]
  have h2 := mul_le_mul_of_nonneg_left hta hD0.le
  have h3 := mul_le_mul_of_nonneg_right hR' hta0
  have h4 : 700 * Real.pi ≤ κ * Real.pi := mul_le_mul_of_nonneg_right hκ Real.pi_pos.le
  rw [hκx] at hDb
  linarith

end Example

section DeviceExample

variable {N : ℕ}

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A device with momentum has counted less than the same device at rest when the
arrival's record stops the count.** The arena of UD-295 with UA-12's device as the stamp's
clock, on a ring of twelve sites with the hop `3a` and the rest energies `4a` and `4a + Δ`,
`Δ = k/(250 (m² + n²)) ≤ a`, for `k ≥ 700` and `m ≤ n`. Two prepared starts that differ only
in the device's momentum: `0`, where its rate is `Δ`, and one step `2π/12`, where the
momentum term is `3a`, the lower level's energy `5a`, and the rate between `(4/5) Δ` and
`(43/50) Δ`. There are two open sets of starts of positive measure, one around each, such
that for every start `z` of the first and `z'` of the second and all flow times `t`, `t'` of
`[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, the stamp has counted `c`
at `t` in the run from `z` and `c'` at `t'` in the run from `z'`, each a fact of its run
together with the detector's counts `0` and `1`, and `c' < c`. Every hypothesis is on the
sizes of the arena; none is on a rate or an amplitude (`h0` and `h1` follow from `ha` and are
arguments so that the statement can name the two rays). -/
theorem released_deviceClock_moving_counts_less {J K m n k : ℕ} {a : ℝ}
    (hk : 700 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (ha : (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) ≤ a)
    (h0 : (0 : ℝ) < 4 * a)
    (h1 : (0 : ℝ) < 4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
    (e : ((ZMod (J + 1) × Fin 2) × ((ZMod (11 + 1) × Fin 2) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U U' : Set (TriSigma N), IsOpen U ∧ IsOpen U'
      ∧ (anyClockOneRunStart (deviceModeRay (M := 11) (J := 3 * a) h0 h1 0)
        hm hJ θ hn hK e) ∈ U
      ∧ (anyClockOneRunStart (deviceModeRay (M := 11) (J := 3 * a) h0 h1 1)
        hm hJ θ hn hK e) ∈ U'
      ∧ 0 < ((echoVolume N).prod (volume : Measure KTorus)) U
      ∧ 0 < ((echoVolume N).prod (volume : Measure KTorus)) U'
      ∧ ∀ z ∈ U, ∀ z' ∈ U', ∀ t t',
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t' →
        t' ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c c' : ℕ,
          z ∈ compatibleSet (anyClockReadout (deviceHam (L := 11 + 1) (3 * a) (4 * a)
              (4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) m k hn hK
            (regionProj (farHalf (J + 1))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ z' ∈ compatibleSet (anyClockReadout (deviceHam (L := 11 + 1) (3 * a) (4 * a)
              (4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) m k hn hK
            (regionProj (farHalf (J + 1))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t' c']
          ∧ c' < c := by
  have hk5 : 5 ≤ k := by omega
  have hkr : (700 : ℝ) ≤ k := by exact_mod_cast hk
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hab : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ hmr.le (by exact_mod_cast hmn') 2
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hΔ : (0 : ℝ) < (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    have : (0 : ℝ) < k := by linarith
    positivity
  have ha0 : 0 < a := hΔ.trans_le ha
  have hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2 := by
    have h2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hmn' 2
    have h3 : 5 * n ^ 2 ≤ k * n ^ 2 := Nat.mul_le_mul_right _ hk5
    nlinarith
  obtain ⟨r0, r1, r2⟩ := movingClock_rates hΔ ha
  have es0 : 2 * (3 * a) * Real.sin (angleZ (11 + 1) 0) = 0 := by
    simp [angleZ]
  have es1 : 2 * (3 * a) * Real.sin (angleZ (11 + 1) 1) = 3 * a := by
    have h2 : angleZ (11 + 1) 1 = Real.pi / 6 := by
      unfold angleZ
      push_cast
      ring
    rw [h2, Real.sin_pi_div_six]
    ring
  have hq : ∀ θ' : ℝ, 15 / 16 ≤ levelAlign (3 * a) (4 * a)
        (4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) θ'
      ∧ levelAlign (3 * a) (4 * a)
        (4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) θ' ≤ 1 := fun θ' => by
    obtain ⟨l1, l2⟩ := levelAlign_mem (J := 3 * a) h0
      (by linarith : 4 * a ≤ 4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) θ'
    refine ⟨le_trans ?_ l1, l2⟩
    have hr1 : (4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) - 4 * a) / (4 * a)
        ≤ 1 / 4 := by
      rw [div_le_iff₀ h0]
      linarith
    have hr0 : 0 ≤ (4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) - 4 * a) / (4 * a) :=
      div_nonneg (by linarith) h0.le
    nlinarith
  have eρ : (k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
      = (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) / 4 := by
    field_simp
    ring
  have key : ∀ q R : ℝ, 15 / 16 ≤ q → q ≤ 1
      → 4 / 5 * ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) ≤ R
      → R ≤ (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
      → 13 / 100 * R ≤ q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ∧ q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) ≤ 37 / 100 * R := by
    intro q R q1 q2 R1 R2
    rw [eρ]
    have p1 := mul_le_mul_of_nonneg_right q1 hΔ.le
    have p2 := mul_le_mul_of_nonneg_right q2 hΔ.le
    constructor <;> linarith
  refine released_deviceClock_slower_counts_less (M := 11) (Jc := 3 * a) h0
    (by linarith) (by linarith) 0 1 ?_ ?_ ?_ ?_ hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 ?_ e
  · rw [es0]
    exact (key _ _ (hq _).1 (hq _).2 (by rw [r0]; linarith) r0.le).1
  · rw [es0]
    exact (key _ _ (hq _).1 (hq _).2 (by rw [r0]; linarith) r0.le).2
  · rw [es1]
    exact (key _ _ (hq _).1 (hq _).2 r1 (by linarith)).1
  · rw [es1]
    exact (key _ _ (hq _).1 (hq _).2 r1 (by linarith)).2
  · rw [es0, es1, r0]
    exact movingClock_separation ha2 hab hkr hθ1 r2

end DeviceExample

end CSD.RecordLayer

end
