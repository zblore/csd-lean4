/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedReading
public import CsdLean4.RecordLayer.UnifiedTriCarrier
public import CsdLean4.RecordLayer.UnifiedGateRegions

/-!
# The released return: a clock with a place reads the arrival

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22 (d); link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4,
condition R7; route (γ8b) of the task plans).

In UD-288 the clock is a bare two-level system and the gate of its pointer is
`(1 ⊗ Y) ⊗ (1 − Q)`: the term joins the clock to the return carrier wherever the clock is.
Here the clock is a carrier with a place. It lives on the sites of the return carrier's
ring, has two levels at each site and no hopping, and is prepared on one site `s₀`. The
pointer's gate is the coincidence gate of UA-18 (c): the coincidence projector of the
clock's site and the return carrier's site, for the complement of "within the angle `π/2`
of each other", times the clock's quadrature. So the pointer ticks while the return carrier
is not within a quarter of the ring of the clock, and stops when it is.

* `oneSiteRay`, `arenaObs_diagonal_oneSiteRay` — a carrier on one site;
* ★ `ringNear_half_iff_mem_farHalf` — on a ring of `2H` sites, "within the angle `π/2` of
  the site `H`" is "on the far half";
* `placedClockH`, `placedClockRay`, `placedGate` — the clock on a site and its gate;
* ★★ `arenaObs_placedGate` — on a product ray with the clock on `s₀`, the gate reads the
  clock's quadrature times the return carrier's weight on the sites related to `s₀`;
* `farFromClock`, `sum_farFromClock_half`, ★★ `arenaObs_placedGate_run` — along the
  released run the gate reads `sin(R u)(1 − w(u))`, `w` the return carrier's occupancy
  of the far half;
* ★★★ `released_placedClock_reading_instance` — **the instance**: the reading of UD-288
  with the clock on the site `H` of the return carrier's ring and the coincidence gate,
  `|2π c − R (625π (m² + n²) − θ)| ≤ 32π`;
* ★★★ `released_placedClock_reading_idle_instance` — its control.

## Honest scope

⚠️ **The clock does not hop.** Its Hamiltonian is `1 ⊗ diag(0, R)` on site and level: it
stays on its site exactly. It is not UA-12's device, whose carrier has a hop and a mass.

⚠️ **The width of the gate is a quarter of the ring.** "Within the angle `π/2`" of a clock at
the middle of the far half is the whole far half. The gate is a coincidence projector in
form; it is as wide as the detector's region was.

⚠️ **The ring has an even number of sites**, so that a site sits at the angle `π`.

⚠️ **The clock is with the event carrier in the energy.** It is a factor of the first
carrier's index, `H_a ⊗ 1 + 1 ⊗ H_c`, with no term to the event carrier. Its place is the
site index of its own factor, which the gate compares with the return carrier's site.

⚠️ **The rest as UD-288**: one fibre of the added pointer and a product ray, the count not
computed, the clock's pointer in the detector's place, the window in flow time, the
speeds and `c = 1` supplied.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-12,
UA-17 (c), UA-18 (c) (e), UA-22 (d), UO-26, UD-145, UD-288, UD-289; §9.4, R7);
`specs/unified-records-spacetime-task-plans.md` (§9, route (γ8b));
`RecordLayer/UnifiedCoincidence.lean` (`coincProj`, `siteSel`, `arenaObs_gateOp_prodRay`);
`RecordLayer/UnifiedTriCarrier.lean` (`gateOpL`, `arenaObs_gateOpL_prodRay`);
`RecordLayer/UnifiedGateRegions.lean` (`ringNear`); `RecordLayer/DiracArrival.lean`
(`farHalf`, `angle_farHalf`); `RecordLayer/UnifiedReleasedReading.lean`
(`released_obs_gated_count`, `released_obs_idle_count`, `tickClockH`, `tickClockY`,
`arenaObs_tickClockY`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### A carrier on one site -/

section Site

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [Fintype S] in
theorem single_one_ne_zero (s₀ : S) : (EuclideanSpace.single s₀ (1 : ℂ)) ≠ 0 := fun h => by
  have := congrArg (fun v : EuclideanSpace ℂ S => v s₀) h
  simp at this

/-- **The ray of a carrier on the one site `s₀`.** -/
def oneSiteRay (s₀ : S) : GenArena S :=
  Projectivization.mk ℂ (EuclideanSpace.single s₀ (1 : ℂ)) (single_one_ne_zero s₀)

/-- A real diagonal observable read on the site `s₀` is its entry there. -/
theorem arenaObs_diagonal_oneSiteRay (d : S → ℝ) (s₀ : S) :
    arenaObs (Matrix.diagonal fun x => ((d x : ℝ) : ℂ)) (oneSiteRay s₀) = d s₀ := by
  rw [arenaObs_diagonal_ofReal, oneSiteRay]
  simp only [momentMap_mk]
  rw [Finset.sum_eq_single s₀]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

end Site

/-! ### Within a quarter of the ring of the middle of the far half -/

section Near

/-- ★ **On a ring of `2H` sites, a site is within the angle `π/2` of the site `H` exactly when
it is on the far half.** -/
theorem ringNear_half_iff_mem_farHalf {L H : ℕ} [NeZero L] (h64 : 640000 ≤ L)
    (hL : L = 2 * H) (k : ZMod L) :
    ringNear L (Real.pi / 2) k ((H : ℕ) : ZMod L) ↔ k ∈ farHalf L := by
  have hπ := Real.pi_pos
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hHL : H < L := by omega
  have hLr : (L : ℝ) = 2 * H := by exact_mod_cast hL
  have hH0 : (0 : ℝ) < H := by
    have : 0 < H := by omega
    exact_mod_cast this
  have hval : (((H : ℕ) : ZMod L)).val = H := ZMod.val_natCast_of_lt hHL
  have hang : 2 * Real.pi * ((((H : ℕ) : ZMod L)).val : ℝ) / L = Real.pi := by
    rw [hval, hLr]
    field_simp
  unfold ringNear
  rw [hang, Real.cos_pi_div_two, Real.cos_sub_pi]
  obtain ⟨h1, h2⟩ := angle_farHalf (L := L) h64 k
  constructor
  · intro hc
    by_contra hk
    rcases h2 hk with ⟨a, b⟩ | ⟨a, b⟩
    · have := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi * k.val / L) ⟨by linarith, b⟩
      linarith
    · have := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi * k.val / L - 2 * Real.pi)
        ⟨by linarith, by linarith⟩
      rw [Real.cos_sub_two_pi] at this
      linarith
  · intro hk
    obtain ⟨a, b⟩ := h1 hk
    have := Real.cos_nonpos_of_pi_div_two_le_of_le a (by linarith)
    linarith

end Near

/-! ### The clock on a site and its coincidence gate -/

section Placed

variable {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Fintype κ] [DecidableEq κ]

/-- **The Hamiltonian of a clock that does not hop**: two levels `0`, `R` at every site. -/
def placedClockH (S : Type*) [DecidableEq S] (R : ℝ) : Matrix (S × Fin 2) (S × Fin 2) ℂ :=
  (1 : Matrix S S ℂ) ⊗ₖ tickClockH R

omit [Fintype S] in
theorem placedClockH_isHermitian (R : ℝ) : (placedClockH S R).IsHermitian :=
  kronecker_isHermitian Matrix.isHermitian_one (tickClockH_isHermitian R)

/-- **The clock on the site `s₀`**, its levels in the equal superposition. -/
def placedClockRay (s₀ : S) : GenArena (S × Fin 2) :=
  prodRay (oneSiteRay s₀) (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)

/-- The clock stays on its site; its levels run. -/
theorem arenaKick_placedClockRay (R u : ℝ) (s₀ : S) :
    arenaKick (idxFreeU (placedClockH_isHermitian (S := S) R) u) (placedClockRay s₀)
      = prodRay (oneSiteRay s₀) (arenaKick (idxFreeU (tickClockH_isHermitian R) u)
        (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)) :=
  arenaKick_idxFreeU_one_kronecker_prodRay (tickClockH_isHermitian R) u _ _

/-- **The coincidence gate of a clock beside the event carrier**: the coincidence projector
of the clock's site and the return carrier's site for the relation `rel`, times the clock's
quadrature. The first carrier is the event carrier with the clock; the second is the return
carrier, with the site map `β`. -/
def placedGate (ι : Type*) [Fintype ι] [DecidableEq ι] (β : κ → S) (rel : S → S → Prop)
    [DecidableRel rel] :
    Matrix ((ι × (S × Fin 2)) × κ) ((ι × (S × Fin 2)) × κ) ℂ :=
  gateOpL (fun x : ι × (S × Fin 2) => x.2.1) β rel
    ((1 : Matrix ι ι ℂ) ⊗ₖ ((1 : Matrix S S ℂ) ⊗ₖ tickClockY))

/-- The clock's site projector times its quadrature, beside the event carrier. -/
theorem siteSel_mul_placedY (s' : S) :
    siteSel (fun x : ι × (S × Fin 2) => x.2.1) s'
        * ((1 : Matrix ι ι ℂ) ⊗ₖ ((1 : Matrix S S ℂ) ⊗ₖ tickClockY))
      = (1 : Matrix ι ι ℂ) ⊗ₖ
        ((Matrix.diagonal fun c : S => (((if c = s' then 1 else 0 : ℝ)) : ℂ))
          ⊗ₖ tickClockY) := by
  have e : siteSel (fun x : ι × (S × Fin 2) => x.2.1) s'
      = (1 : Matrix ι ι ℂ) ⊗ₖ
        ((Matrix.diagonal fun c : S => (((if c = s' then 1 else 0 : ℝ)) : ℂ))
          ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [siteSel, ← Matrix.diagonal_one (n := Fin 2), Matrix.diagonal_kronecker_diagonal,
      ← Matrix.diagonal_one (n := ι), Matrix.diagonal_kronecker_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  rw [e, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, one_mul]

/-- ★★ **The gate on a product ray with the clock on `s₀`**: the clock's quadrature times the
return carrier's weight on the sites related to `s₀`. -/
theorem arenaObs_placedGate (β : κ → S) (rel : S → S → Prop) [DecidableRel rel]
    (pa : GenArena ι) (s₀ : S) (q₂ : GenArena (Fin 2)) (r : GenArena κ) :
    arenaObs (placedGate ι β rel) (prodRay (prodRay pa (prodRay (oneSiteRay s₀) q₂)) r)
      = arenaObs tickClockY q₂
        * ∑ s, if rel s₀ s then arenaObs (siteSel β s) r else 0 := by
  have hD : ∀ s' : S, (Matrix.diagonal fun c : S =>
      (((if c = s' then 1 else 0 : ℝ)) : ℂ)).IsHermitian := fun s' =>
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by
      funext c
      simp [Pi.star_apply])
  have hterm : ∀ s' : S, arenaObs (siteSel (fun x : ι × (S × Fin 2) => x.2.1) s'
        * ((1 : Matrix ι ι ℂ) ⊗ₖ ((1 : Matrix S S ℂ) ⊗ₖ tickClockY)))
      (prodRay pa (prodRay (oneSiteRay s₀) q₂))
      = (if s₀ = s' then 1 else 0) * arenaObs tickClockY q₂ := fun s' => by
    rw [siteSel_mul_placedY, arenaObs_one_kronecker, arenaObs_kronecker (hD s'),
      arenaObs_diagonal_oneSiteRay]
  rw [placedGate, arenaObs_gateOpL_prodRay, arenaObs_gateOp_prodRay, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [hterm]
  rw [Finset.sum_eq_single s₀]
  · simp only [ite_true, one_mul]
    split_ifs <;> simp [mul_comm]
  · intro s' _ hs'
    have : ¬ s₀ = s' := fun h => hs' h.symm
    simp [this]
  · simp

end Placed

/-! ### The gate along the released run -/

/-- **The relation of the clock's gate**: the return carrier's site `s` is not within the
angle `π/2` of the clock's site `s'`. -/
def farFromClock (L : ℕ) (s' s : ZMod L) : Prop := ¬ ringNear L (Real.pi / 2) s s'

noncomputable instance farFromClock.instDecidableRel (L : ℕ) :
    DecidableRel (farFromClock L) := fun _ _ => Classical.propDecidable _

section Run

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ha P : Matrix ι ι ℂ} {f : ℝ → ℝ}

/-- The return carrier's weight on the sites far from a clock on the site `H`, on a ring of
`2H` sites, is one minus its occupancy of the far half. -/
theorem sum_farFromClock_half {M H : ℕ} (h64 : 640000 ≤ M + 1) (hL : M + 1 = 2 * H)
    (r : GenArena (ZMod (M + 1) × Fin 2)) :
    (∑ s : ZMod (M + 1), if farFromClock (M + 1) ((H : ℕ) : ZMod (M + 1)) s
        then arenaObs (siteSel (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1)) s) r else 0)
      = 1 - arenaObs (regionProj (farHalf (M + 1))) r := by
  have h1 := sum_arenaObs_siteSel (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1)) r
  have h2 : arenaObs (regionProj (farHalf (M + 1))) r
      = ∑ s : ZMod (M + 1), if s ∈ farHalf (M + 1)
        then arenaObs (siteSel (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1)) s) r else 0 := by
    rw [arenaObs_regionProj, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ => rfl
    ext k
    simp
  rw [h2, ← h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ farHalf (M + 1)
  · have hn : ¬ farFromClock (M + 1) ((H : ℕ) : ZMod (M + 1)) s :=
      not_not.2 ((ringNear_half_iff_mem_farHalf h64 hL s).2 hs)
    simp [hn, hs]
  · have hn : farFromClock (M + 1) ((H : ℕ) : ZMod (M + 1)) s := fun h =>
      hs ((ringNear_half_iff_mem_farHalf h64 hL s).1 h)
    simp [hn, hs]

/-- ★★ **The coincidence gate along the released run.** The clock is on the site `H` of the
return carrier's ring of `2H` sites, beside the event carrier. Along the released run from
a product ray the gate reads `sin(R u)(1 − w(u))`, `w` the return carrier's occupancy of the
far half at the released clock. -/
theorem arenaObs_placedGate_run {K H : ℕ} (h64 : 640000 ≤ K + 1) (hH : K + 1 = 2 * H)
    (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    {HR : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ} (hHR : HR.IsHermitian)
    (hf : Function.Periodic f 1) (b : ℝ → ℝ) (c R : ℝ) (pa : GenArena ι)
    (r : GenArena (ZMod (K + 1) × Fin 2)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (u : ℝ) :
    arenaObs (placedGate ι (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1))
        (farFromClock (K + 1)))
      (prodRay (arenaKick (idxCarrierU
          (kronecker_add_isHermitian hHa (placedClockH_isHermitian (S := ZMod (K + 1)) R))
          (kronecker_isHermitian hP (Matrix.isHermitian_one :
            (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian)) hf φ u)
          (prodRay pa (placedClockRay ((H : ℕ) : ZMod (K + 1)))))
        (arenaKick (idxFreeU hHR (returnClock
          (kronecker_add_isHermitian hHa (placedClockH_isHermitian (S := ZMod (K + 1)) R))
          (kronecker_isHermitian hP (Matrix.isHermitian_one :
            (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian)) hf b c
          (prodRay pa (placedClockRay ((H : ℕ) : ZMod (K + 1)))) a₀ φ u)) r))
      = Real.sin (R * u) * (1 - arenaObs (regionProj (farHalf (K + 1)))
        (arenaKick (idxFreeU hHR (returnClock
          (kronecker_add_isHermitian hHa (placedClockH_isHermitian (S := ZMod (K + 1)) R))
          (kronecker_isHermitian hP (Matrix.isHermitian_one :
            (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian)) hf b c
          (prodRay pa (placedClockRay ((H : ℕ) : ZMod (K + 1)))) a₀ φ u)) r)) := by
  rw [arenaKick_idxCarrierU_kronecker_add_prodRay hHa hP
    (placedClockH_isHermitian (S := ZMod (K + 1)) R), arenaKick_placedClockRay,
    arenaObs_placedGate, arenaObs_tickClockY, sum_farFromClock_half h64 hH]

end Run

/-! ### The instance: a clock on a site of the receiver's ring reads the arrival -/

section Instance

variable {N : ℕ}

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A clock with a place reads the arrival of the released return.** The arena of
UD-288, with the two-level clock on the site `H` of the return carrier's ring of
`K + 1 = 2H` sites, not hopping, and the added pointer coupled to the coincidence gate
`placedGate`: it ticks while the return carrier is not within the angle `π/2` of the clock.
For `k ≥ 2`, `m, n ≥ 100 k³`, `7 (m² + n²) ≤ 3 k n²` and `0 ≤ θ ≤ 1250 m² (π/2 − 1/k)`: at
every flow time `t` of the window from `1250 (m² + n²)(π/2 + 2/k) − θ` to
`1250 m² (π/2 − 1/k) + 1250 n² (3π/2 − 1/k) − θ` there is a number `c` such that "the
clock's pointer has counted `c` at `t`" is a recorded fact of the run, and
`|2π c − R (625π (m² + n²) − θ)| ≤ 32π`, `R = k/(250 (m² + n²))`. -/
theorem released_placedClock_reading_instance {J K H m n k : ℕ}
    (hH : K + 1 = 2 * H) (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ) ≤ t →
      t ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      ∃ c : ℕ, (((idxArenaEquiv e (prodRay (prodRay
            (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
            (placedClockRay ((H : ℕ) : ZMod (K + 1))))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
        ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) :
        KSigma (N + 1) × KTorus)
          ∈ compatibleSet (releasedObsReadout e
          (diracHam (L := J + 1) (fineHop m (J + 1)) 3
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
            + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
              ⊗ₖ placedClockH (ZMod (K + 1)) ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (regionProj (farHalf (J + 1))
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
          (placedGate (ZMod (J + 1) × Fin 2)
            (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) (farFromClock (K + 1)))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) p₀).semantics
            [TickReadout.startFact true t c]
        ∧ |(c : ℝ) * (2 * Real.pi)
            - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
              * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
          ≤ 32 * Real.pi := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h2k : (0 : ℝ) < 2 / (k : ℝ) := by positivity
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hR : (0 : ℝ) < (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρ0 : (0 : ℝ) < (k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hrep : rep ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ))) = 1 / 12 :=
    rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  have h64 : 640000 ≤ K + 1 := fine_sites (L := K + 1) hn hK
  obtain ⟨n1, n2, n4, n6, n7, n8⟩ := releasedReading_numbers ha hb hkr hmnr
  obtain ⟨V1, -, -, V4⟩ := releasedReading_times ha hb hkr hmnr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, c1, c2, c3, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  obtain ⟨hwε, hwq⟩ := released_shifted_return_occupancy hk hm hn hmk hnk hmn hJ hK hθ0 hθ1
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hPh := regionProj_isHermitian (farHalf (J + 1))
  have hHc := placedClockH_isHermitian (S := ZMod (K + 1))
    ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hta : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
    sub_nonneg.2 (hθ1.trans o6)
  have hab : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ) :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left
      (by linarith [one_div_pos.2 hk0, h2k]) (by positivity)) θ
  have hbt : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ)
      ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) := sub_le_sub_right V1 θ
  have hcount := released_obs_gated_count e
    (kronecker_add_isHermitian hH' hHc)
    (kronecker_isHermitian hPh (Matrix.isHermitian_one :
      (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
    (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) (contDiff_scaledTrainF _) 1
    (placedGate (ZMod (J + 1) × Fin 2)
      (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) (farFromClock (K + 1)))
    (regionProj (farHalf (K + 1))) (arenaObs_regionProj_nonneg _)
    (arenaObs_regionProj_le_one _)
    (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
      (placedClockRay ((H : ℕ) : ZMod (K + 1))))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
    (0 : AddCircle (1 : ℝ))
    (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) hR
    (by dsimp only; rw [hρe]; exact hρ0)
    (fun u => arenaObs_placedGate_run h64 hH hH' hPh _ _ _ 1 _ _ _ _ _ u)
    (ε' := 1 / (100 * (k : ℝ))) (q' := 1 - 1 / (100 * (k : ℝ))) (δ := 1 / 50)
    hta hab hbt
    (fun u h1 h2 => by rw [returnClock_kronecker_add hH' hPh hHc]; exact hwε u h1 h2)
    (fun u h1 h2 => by rw [returnClock_kronecker_add hH' hPh hHc]; exact hwq u h1 h2)
    (by
      dsimp only
      rw [hρe]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0.le).trans n1)
    (by dsimp only; rw [hrep]; norm_num)
    (by dsimp only; rw [hrep]; norm_num)
    (by dsimp only; rw [hrep, hρe, n2]; norm_num)
    (by dsimp only; rw [hrep, hρe, n2]; norm_num)
    (by dsimp only; rw [hρe, sub_sub_sub_cancel_right]; exact n4)
  intro t h1 h2
  obtain ⟨c, hc, hbd⟩ := hcount t h1 h2
  refine ⟨c, ?_, ?_⟩
  · refine (releasedObsReadout e _ _ _ _ _ _ _ _ _ 1 _ _ p₀).mem_compatibleSet_startFacts
      [(true, t, c)] _ fun r' hr' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl
    exact hc
  · dsimp only at hbd
    have eR : ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
        = ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ) - 5 := by
      rw [mul_sub, n8]
      ring
    rw [hρe, sub_sub_sub_cancel_right, n7, eR] at hbd
    have hA := abs_le.1 hbd
    rw [abs_le]
    constructor <;> linarith [hA.1, hA.2]

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control: with no event the placed clock is still read.** The same arena, clock
and start, with the event pointer coupled to nothing (`P = 0`). At every flow time `t` up to
`1250 m² (π/2 − 1/k) + 1250 n² (3π/2 − 1/k) − θ` there is a number `c` such that "the
clock's pointer has counted `c` at `t`" is a recorded fact of the run, and
`|2π c − R t| ≤ 2π`. -/
theorem released_placedClock_reading_idle_instance {J K H m n k : ℕ}
    (hH : K + 1 = 2 * H) (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    ∀ t, 0 ≤ t →
      t ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      ∃ c : ℕ, (((idxArenaEquiv e (prodRay (prodRay
            (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
            (placedClockRay ((H : ℕ) : ZMod (K + 1))))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
        ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) :
        KSigma (N + 1) × KTorus)
          ∈ compatibleSet (releasedObsReadout e
          (diracHam (L := J + 1) (fineHop m (J + 1)) 3
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
            + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
              ⊗ₖ placedClockH (ZMod (K + 1)) ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ((0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
          (placedGate (ZMod (J + 1) × Fin 2)
            (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) (farFromClock (K + 1)))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) p₀).semantics
            [TickReadout.startFact true t c]
        ∧ |(c : ℝ) * (2 * Real.pi)
            - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
          ≤ 2 * Real.pi := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h2k : (0 : ℝ) < 2 / (k : ℝ) := by positivity
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hR : (0 : ℝ) < (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρ0 : (0 : ℝ) < (k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hrep : rep ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ))) = 1 / 12 :=
    rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  have h64 : 640000 ≤ K + 1 := fine_sites (L := K + 1) hn hK
  obtain ⟨n1, n2, n4, n6, n7, n8⟩ := releasedReading_numbers ha hb hkr hmnr
  obtain ⟨V1, -, -, V4⟩ := releasedReading_times ha hb hkr hmnr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, c1, c2, c3, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have hκ0 : (0 : ℝ) ≤ 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hκe : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hπ1 := Real.pi_gt_d2
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have hτ0 : 0 ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) :=
    mul_nonneg (by positivity) (by linarith)
  have hH' := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hP0 : (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian :=
    Matrix.isHermitian_zero
  have hHc := placedClockH_isHermitian (S := ZMod (K + 1))
    ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  obtain ⟨w0, w1, w2, w3, -, -, -⟩ := releasedLate_gate ha hb hkr
  have hT : 0 ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) := sub_nonneg.2 (hθ1.trans V4)
  have hwε := released_return_idle_occupancy hH' hP0
    (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)).continuous
    (c := 1) (by norm_num) (Q := regionProj (farHalf (K + 1)))
    (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))
    (a₀ := 1 / 6) (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _)
    (gateWindow_eq_zero w0 w1 w2 w3 le_rfl (by linarith))
    (φ := 0) (by rw [hκe]; exact hκ0)
    (t := (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ))
    (ε' := 1 / (100 * (k : ℝ)))
    (fun s _ _ => arenaObs_zero' _)
    (arenaObs_farHalf_finePacket_le hn hK (by omega) hnk le_rfl hτ0)
  have hcount := released_obs_idle_count e
    (kronecker_add_isHermitian hH' hHc)
    (kronecker_isHermitian hP0 (Matrix.isHermitian_one :
      (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
    (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) (contDiff_scaledTrainF _) 1
    (placedGate (ZMod (J + 1) × Fin 2)
      (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) (farFromClock (K + 1)))
    (regionProj (farHalf (K + 1))) (arenaObs_regionProj_nonneg _)
    (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
      (placedClockRay ((H : ℕ) : ZMod (K + 1))))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
    (0 : AddCircle (1 : ℝ))
    (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) hR
    (by dsimp only; rw [hρe]; exact hρ0)
    (fun u => arenaObs_placedGate_run h64 hH hH' hP0 _ _ _ 1 _ _ _ _ _ u)
    (ε' := 1 / (100 * (k : ℝ))) (δ := 3 / 50) hT
    (fun u h1 h2 => by rw [returnClock_kronecker_add hH' hP0 hHc]; exact hwε u h1 h2)
    (by
      dsimp only
      rw [hρe]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0.le).trans n6)
    (by dsimp only; rw [hrep]; norm_num)
    (by dsimp only; rw [hrep]; norm_num)
    (by dsimp only; rw [hrep, hρe, n2]; norm_num)
    (by dsimp only; rw [hrep, hρe, n2]; norm_num)
  intro t h1 h2
  obtain ⟨c, hc, hbd⟩ := hcount t h1 h2
  refine ⟨c, ?_, hbd⟩
  refine (releasedObsReadout e _ _ _ _ _ _ _ _ _ 1 _ _ p₀).mem_compatibleSet_startFacts
    [(true, t, c)] _ fun r' hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl
  exact hc

end Instance

end CSD.RecordLayer

end
