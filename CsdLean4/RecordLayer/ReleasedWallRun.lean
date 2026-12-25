/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ReleasedCascade
public import CsdLean4.RecordLayer.PathGateHistory
public import CsdLean4.RecordLayer.TwoSiteRelay
public import CsdLean4.RecordLayer.UnifiedReleasedClock

/-!
# The released wall arena: which carriers each pointer reads

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8, stage 2 of the link owed after
UD-403, third brick. Assumption UA-22 (the release). Plan row UD-406 of
`specs/unified-record-spacetime-plan.md`; the route is `specs/future-work.md` §9.6, criterion 2.

The arena of `RecordLayer/ReleasedCascade.lean` with the earlier carriers a messenger and two
clocks, and a return carrier. The event pointer reads a coincidence of the messenger and the
first clock, and its window releases the return carrier. The first further pointer is gated
between the messenger and the first clock and coupled to that clock; the second is gated
between the second clock and the return carrier and coupled to the second clock. Here each
pointer's displacement is reduced to the two carriers it concerns.

* ★★ `arenaObs_gateOpL_nested` — a gate between the last carrier and one clock of the earlier
  carriers reads, on a product ray, as the two-carrier gate between them;
* `arenaObs_coincProj_fst`, `relWallDrive`, `relRay_wall`;
* ★★ `relWall_first_shift` — the first further pointer's displacement is the two-carrier gate
  displacement `coincShift` of #393, so `wall_relay_history` applies to it as it stands;
* ★★ `relWall_second_shift` — the second further pointer's displacement is the `pathShift` of
  `RecordLayer/PathGateHistory.lean` along the return carrier **read at the released clock** and
  the second clock on its own orbit, so `isGatedHistory_pathShift` applies to it;
* `relWall_event_obs` — the event pointer reads the messenger and the first clock.

## Exact scope

* **Identities of displacements, on the event pointer's fibre where its profile vanishes.** No
  history, no count and no values here. Owed: the released clock of the encounter (zero until
  the messenger enters the first clock's zone, then the flow time less a delay inside the
  passage), the weights of the gate between the return carrier at that clock and the moving
  clock, the family's values, and the comparison of the two counts.

References: `specs/BACKLOG.md` #447 (RS8); `specs/unified-record-spacetime-plan.md` (UA-22,
UD-404, UD-405); `RecordLayer/ReleasedCascade.lean` (`relCascade_flow`, `relRay`, `relClock`);
`RecordLayer/PathGateHistory.lean` (`pathShift`, `isGatedHistory_pathShift`);
`RecordLayer/UnifiedTriCarrier.lean` (`arenaObs_gateOp_fst`, `arenaObs_gateOpL_prodRay`,
`siteSel_snd`); `RecordLayer/UnifiedWallRelay.lean` (`wall_relay_history`);
`RecordLayer/UnifiedReleasedClock.lean` (`releasedClock_eq_zero_of_obs_le`,
`le_releasedClock_of_dwell`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.SigmaLayer CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### Gates on a nested product ray -/

section Reduce

variable {ι κ κa κb S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κa] [DecidableEq κa] [Fintype κb] [DecidableEq κb] [Fintype S] [DecidableEq S]

/-- ★★ **A gate between the last carrier and one clock of the earlier carriers, on a product
ray.** The earlier carriers are a messenger and two clocks; the gate relates the site of the
second clock to the site of the last carrier and is coupled to the second clock's operator
`Y`. On a product ray its reading is that of the two-carrier gate between the last carrier and
that clock. -/
theorem arenaObs_gateOpL_nested (β : κb → S) (σ : κ → S) (r : S → S → Prop) [DecidableRel r]
    (Y : Matrix κb κb ℂ) (m : GenArena ι) (qa : GenArena κa) (qb : GenArena κb)
    (q : GenArena κ) :
    arenaObs (gateOpL (fun k : ι × (κa × κb) => β k.2.2) σ r
        ((1 : Matrix ι ι ℂ) ⊗ₖ ((1 : Matrix κa κa ℂ) ⊗ₖ Y)))
        (prodRay (prodRay m (prodRay qa qb)) q)
      = arenaObs (gateOp σ β (fun s s' => r s' s) Y) (prodRay q qb) := by
  rw [arenaObs_gateOpL_prodRay, arenaObs_gateOp_prodRay, arenaObs_gateOp_prodRay]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  have e : siteSel (fun k : ι × (κa × κb) => β k.2.2) s'
        * ((1 : Matrix ι ι ℂ) ⊗ₖ ((1 : Matrix κa κa ℂ) ⊗ₖ Y))
      = (1 : Matrix ι ι ℂ) ⊗ₖ ((1 : Matrix κa κa ℂ) ⊗ₖ (siteSel β s' * Y)) := by
    rw [siteSel_snd (κa := ι) (fun k : κa × κb => β k.2) s', siteSel_snd (κa := κa) β s',
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, one_mul]
  rw [e, arenaObs_one_kronecker, arenaObs_one_kronecker]

end Reduce

/-! ### The released wall arena: which pair each pointer reads -/

section Arena

variable {ιm κa κb κr S : Type*} [Fintype ιm] [DecidableEq ιm] [Fintype κa] [DecidableEq κa]
  [Fintype κb] [DecidableEq κb] [Fintype κr] [DecidableEq κr] [Fintype S] [DecidableEq S]
  {M₀ : Matrix ιm ιm ℂ} {A₀ : Matrix κa κa ℂ} {B₀ : Matrix κb κb ℂ} {HR : Matrix κr κr ℂ}
  (σ : ιm → S) (α : κa → S) (β : κb → S) (ρ : κr → S)
  (rE r₁ r₂ : S → S → Prop) [DecidableRel rE] [DecidableRel r₁] [DecidableRel r₂]

/-- A coincidence between the first carrier and the first member of a composite reads that
member only, on a product ray. -/
theorem arenaObs_coincProj_fst (p : GenArena ιm) (qa : GenArena κa) (qb : GenArena κb) :
    arenaObs (coincProj σ (fun k : κa × κb => α k.1) rE) (prodRay p (prodRay qa qb))
      = arenaObs (coincProj σ α rE) (prodRay p qa) := by
  rw [arenaObs_coincProj_prodRay, arenaObs_coincProj_prodRay]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [siteSel_fst, arenaObs_kronecker_one]

/-- **The further pointers' observables.** Pointer `1` is gated by `r₁` between the messenger
and the first clock and coupled to that clock's operator `Ya` with the strength `gA`. Pointer
`2` is gated by `r₂` between the second clock and the return carrier and coupled to the second
clock's operator `Yb` with the strength `gB`. -/
def relWallDrive (Ya : Matrix κa κa ℂ) (Yb : Matrix κb κb ℂ) (gA gB : ℝ) :
    ℕ → Matrix ((ιm × (κa × κb)) × κr) ((ιm × (κa × κb)) × κr) ℂ
  | 0 => (gA • gateOp σ (fun k : κa × κb => α k.1) r₁ (Ya ⊗ₖ (1 : Matrix κb κb ℂ)))
      ⊗ₖ (1 : Matrix κr κr ℂ)
  | 1 => gB • gateOpL (fun k : ιm × (κa × κb) => β k.2.2) ρ r₂
      ((1 : Matrix ιm ιm ℂ) ⊗ₖ ((1 : Matrix κa κa ℂ) ⊗ₖ Yb))
  | _ + 2 => 0

variable (hM : M₀.IsHermitian) (hA : A₀.IsHermitian) (hB : B₀.IsHermitian)
  (hHR : HR.IsHermitian) {f b : ℝ → ℝ} (hf : Function.Periodic f 1)

omit [Fintype S] [DecidableEq S] in
/-- **The carriers along the run, on the event pointer's fibre where its profile vanishes**:
the messenger and the two clocks on their own free orbits, the return carrier on its free orbit
read at the released clock. -/
theorem relRay_wall {φ : AddCircle (1 : ℝ)} (hφ : hf.lift φ = 0) (c : ℝ) (m : GenArena ιm)
    (qa : GenArena κa) (qb : GenArena κb) (q : GenArena κr) (a₀ t : ℝ) :
    relRay (compositeH_isHermitian hM (compositeH_isHermitian hA hB))
        (coincProj_isHermitian σ (fun k : κa × κb => α k.1) rE) hHR hf b c
        (prodRay m (prodRay qa qb)) q a₀ φ t
      = prodRay (prodRay (arenaKick (idxFreeU hM t) m)
            (prodRay (arenaKick (idxFreeU hA t) qa) (arenaKick (idxFreeU hB t) qb)))
          (arenaKick (idxFreeU hHR
            (relClock (compositeH_isHermitian hM (compositeH_isHermitian hA hB))
              (coincProj_isHermitian σ (fun k : κa × κb => α k.1) rE) hf b c
              (prodRay m (prodRay qa qb)) a₀ φ t)) q) := by
  unfold relRay
  rw [idxCarrierU_of_lift_eq_zero _ _ hf hφ,
    arenaKick_idxFreeU_composite hM (compositeH_isHermitian hA hB),
    arenaKick_idxFreeU_composite hA hB]

/-- ★★ **The first further pointer reads the messenger and the first clock**, as in the wall
run: its displacement is the two-carrier gate displacement of #393. -/
theorem relWall_first_shift {φ : AddCircle (1 : ℝ)} (hφ : hf.lift φ = 0) (c : ℝ)
    (Ya : Matrix κa κa ℂ) (Yb : Matrix κb κb ℂ) (gA gB z : ℝ) (m : GenArena ιm)
    (qa : GenArena κa) (qb : GenArena κb) (q : GenArena κr) (a₀ t : ℝ) :
    z * ∫ u in (0 : ℝ)..t, -2 * arenaObs (relWallDrive σ α β ρ r₁ r₂ Ya Yb gA gB 0)
        (relRay (compositeH_isHermitian hM (compositeH_isHermitian hA hB))
          (coincProj_isHermitian σ (fun k : κa × κb => α k.1) rE) hHR hf b c
          (prodRay m (prodRay qa qb)) q a₀ φ u)
      = coincShift hM hA (gateOp σ α r₁ Ya) (z * gA) m qa t := by
  unfold coincShift
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show z * (-2 * arenaObs ((gA • gateOp σ (fun k : κa × κb => α k.1) r₁
      (Ya ⊗ₖ (1 : Matrix κb κb ℂ))) ⊗ₖ (1 : Matrix κr κr ℂ)) _) = _
  rw [relRay_wall σ α rE hM hA hB hHR hf hφ, arenaObs_kronecker_right _ Matrix.isHermitian_one,
    arenaObs_one, mul_one, arenaObs_smul_real, arenaObs_gateOp_fst]
  ring

/-- ★★ **The second further pointer reads the return carrier, at the released clock, and the
second clock.** -/
theorem relWall_second_shift {φ : AddCircle (1 : ℝ)} (hφ : hf.lift φ = 0) (c : ℝ)
    (Ya : Matrix κa κa ℂ) (Yb : Matrix κb κb ℂ) (gA gB z : ℝ) (m : GenArena ιm)
    (qa : GenArena κa) (qb : GenArena κb) (q : GenArena κr) (a₀ t : ℝ) :
    z * ∫ u in (0 : ℝ)..t, -2 * arenaObs (relWallDrive σ α β ρ r₁ r₂ Ya Yb gA gB 1)
        (relRay (compositeH_isHermitian hM (compositeH_isHermitian hA hB))
          (coincProj_isHermitian σ (fun k : κa × κb => α k.1) rE) hHR hf b c
          (prodRay m (prodRay qa qb)) q a₀ φ u)
      = pathShift (gateOp ρ β (fun s s' => r₂ s' s) Yb) (z * gB)
          (fun s => prodRay (arenaKick (idxFreeU hHR
              (relClock (compositeH_isHermitian hM (compositeH_isHermitian hA hB))
                (coincProj_isHermitian σ (fun k : κa × κb => α k.1) rE) hf b c
                (prodRay m (prodRay qa qb)) a₀ φ s)) q)
            (arenaKick (idxFreeU hB s) qb)) t := by
  unfold pathShift
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show z * (-2 * arenaObs (gB • gateOpL (fun k : ιm × (κa × κb) => β k.2.2) ρ r₂
      ((1 : Matrix ιm ιm ℂ) ⊗ₖ ((1 : Matrix κa κa ℂ) ⊗ₖ Yb))) _) = _
  rw [relRay_wall σ α rE hM hA hB hHR hf hφ, arenaObs_smul_real, arenaObs_gateOpL_nested]
  ring

/-- **The event pointer reads the messenger and the first clock**, on its fibre where its
profile vanishes. -/
theorem relWall_event_obs {φ : AddCircle (1 : ℝ)} (hφ : hf.lift φ = 0) (m : GenArena ιm)
    (qa : GenArena κa) (qb : GenArena κb) (s : ℝ) :
    arenaObs (coincProj σ (fun k : κa × κb => α k.1) rE)
        (arenaKick (idxCarrierU (compositeH_isHermitian hM (compositeH_isHermitian hA hB))
          (coincProj_isHermitian σ (fun k : κa × κb => α k.1) rE) hf φ s)
          (prodRay m (prodRay qa qb)))
      = arenaObs (coincProj σ α rE)
          (prodRay (arenaKick (idxFreeU hM s) m) (arenaKick (idxFreeU hA s) qa)) := by
  rw [idxCarrierU_of_lift_eq_zero _ _ hf hφ,
    arenaKick_idxFreeU_composite hM (compositeH_isHermitian hA hB),
    arenaKick_idxFreeU_composite hA hB, arenaObs_coincProj_fst]

end Arena

end CSD.RecordLayer

end
