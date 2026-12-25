/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ReleasedWallRun

/-!
# The released radar arena: five carriers, an event pointer and nine further pointers

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8: the far wall's clock in the
released arena, the arena's bricks. Assumptions UA-18 and UA-22. Plan row UD-409 of
`specs/unified-record-spacetime-plan.md`; the route is `specs/future-work.md` §9.6, criteria 1
and 5.

The released wall arena (`RecordLayer/ReleasedWallRun.lean`) has a messenger, a mid clock, the
moving clock and a return carrier. The wall run (#423) has a messenger, a clock at the far
wall and the moving clock. Here the two are one arena: the wall run's three carriers, then the
mid clock, then the return carrier, under one energy, with the event pointer and nine further
pointers (the last two, UD-414, read the moving clock's passing of the mid clock). On the fibres
    where the profiles vanish each further pointer's displacement is a
two-carrier gate displacement that the earlier modules already read.

* `arenaObs_gateOp_tri_fst`, `arenaObs_coincProj_tri_fst`, `arenaObs_gateOpL_tri` — gates
  between a member of the first three carriers and a later carrier, on product rays;
* `relRadarDrive` — the seven further pointers' observables;
* `relRay_radar` — the five carriers along the run;
* ★★ `relRadar_shift_mid`, `relRadar_shift_ret`, `relRadar_shift_emit`,
  `relRadar_shift_back`, `relRadar_shift_meetB`, `relRadar_shift_relay`,
  `relRadar_shift_meetF`, `relRadar_shift_passB`, `relRadar_shift_passA` — **each further
  pointer's displacement**: the mid clock's and the five
  of the wall run are `coincShift`s of two carriers; the moving clock's pointer for the return
  carrier is the `pathShift` along the return carrier read at the released clock;
* `relRadar_event_obs`, `relClock_congr` — the event pointer reads the messenger and the mid
  clock, and two arenas whose events have the same occupancy have the same released clock.

## Exact scope

* **Fibres where the profiles vanish.** The reductions hold on the event pointer's fibre where
  its profile vanishes; `relCascade_flow` asks the same of the further pointers.
* **No carrier is substituted here**, and no history is proved. The family is
  `RecordLayer/ReleasedRadarFamily.lean`.
* The pointers do not act on one another and, on these fibres, do not act on the carriers: two
  pointers coupled to the same clock read it independently.

References: `specs/BACKLOG.md` #447 (RS8); `specs/unified-record-spacetime-plan.md` (UA-18, UA-22,
§9.6, UD-406); `RecordLayer/ReleasedWallRun.lean` (`relWall_first_shift`,
`relWall_second_shift`, `arenaObs_gateOpL_nested`); `RecordLayer/ReleasedCascade.lean`
(`relCascade_flow`, `relRay`, `relClock`); `RecordLayer/UnifiedTriCarrier.lean` (`triRun`,
`arenaObs_gateOp_snd`, `arenaObs_gateOp_fst`, `arenaObs_gateOpL_prodRay`);
`RecordLayer/PathGateHistory.lean` (`pathShift`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.SigmaLayer CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

section Reduce

variable {ιm κf κb κa κr S : Type*} [Fintype ιm] [DecidableEq ιm] [Fintype κf]
  [DecidableEq κf] [Fintype κb] [DecidableEq κb] [Fintype κa] [DecidableEq κa] [Fintype κr]
  [DecidableEq κr] [Fintype S] [DecidableEq S]
  (σ : ιm → S) (φf : κf → S) (β : κb → S) (α : κa → S) (ρ : κr → S)
  (r : S → S → Prop) [DecidableRel r]

/-- A gate between the first of three carriers and a fourth reads those two only, on a product
ray. -/
theorem arenaObs_gateOp_tri_fst (Y : Matrix κa κa ℂ) (m : GenArena ιm) (qf : GenArena κf)
    (qb : GenArena κb) (qa : GenArena κa) :
    arenaObs (gateOp (fun k : ιm × (κf × κb) => σ k.1) α r Y)
        (prodRay (prodRay m (prodRay qf qb)) qa)
      = arenaObs (gateOp σ α r Y) (prodRay m qa) := by
  rw [arenaObs_gateOp_prodRay, arenaObs_gateOp_prodRay]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [siteSel_fst, arenaObs_kronecker_one]

/-- A coincidence between the first of three carriers and a fourth reads those two only, on a
product ray. -/
theorem arenaObs_coincProj_tri_fst (m : GenArena ιm) (qf : GenArena κf) (qb : GenArena κb)
    (qa : GenArena κa) :
    arenaObs (coincProj (fun k : ιm × (κf × κb) => σ k.1) α r)
        (prodRay (prodRay m (prodRay qf qb)) qa)
      = arenaObs (coincProj σ α r) (prodRay m qa) := by
  rw [arenaObs_coincProj_prodRay, arenaObs_coincProj_prodRay]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [siteSel_fst, arenaObs_kronecker_one]

/-- ★★ **A gate between the last carrier and the third of the first three, on a product ray.**
The gate relates the site of the third carrier to the site of the last and is coupled to the
third carrier's operator `Y`. Its reading is that of the two-carrier gate between the last
carrier and the third. -/
theorem arenaObs_gateOpL_tri (Y : Matrix κb κb ℂ) (m : GenArena ιm) (qf : GenArena κf)
    (qb : GenArena κb) (qa : GenArena κa) (q : GenArena κr) :
    arenaObs (gateOpL (fun k : (ιm × (κf × κb)) × κa => β k.1.2.2) ρ r
        (((1 : Matrix ιm ιm ℂ) ⊗ₖ ((1 : Matrix κf κf ℂ) ⊗ₖ Y)) ⊗ₖ (1 : Matrix κa κa ℂ)))
        (prodRay (prodRay (prodRay m (prodRay qf qb)) qa) q)
      = arenaObs (gateOp ρ β (fun s s' => r s' s) Y) (prodRay q qb) := by
  rw [arenaObs_gateOpL_prodRay, arenaObs_gateOp_prodRay, arenaObs_gateOp_prodRay]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  have e : siteSel (fun k : (ιm × (κf × κb)) × κa => β k.1.2.2) s'
        * (((1 : Matrix ιm ιm ℂ) ⊗ₖ ((1 : Matrix κf κf ℂ) ⊗ₖ Y)) ⊗ₖ (1 : Matrix κa κa ℂ))
      = ((1 : Matrix ιm ιm ℂ) ⊗ₖ ((1 : Matrix κf κf ℂ) ⊗ₖ (siteSel β s' * Y)))
        ⊗ₖ (1 : Matrix κa κa ℂ) := by
    rw [siteSel_fst (κb := κa) (fun w : ιm × (κf × κb) => β w.2.2) s',
      siteSel_snd (κa := ιm) (fun x : κf × κb => β x.2) s', siteSel_snd (κa := κf) β s',
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      one_mul, one_mul, one_mul]
  rw [e, arenaObs_kronecker_one, arenaObs_one_kronecker, arenaObs_one_kronecker]

/-- A gate between the third of three carriers and a fourth, coupled to the fourth, reads those
two only, on a product ray. -/
theorem arenaObs_gateOp_tri_thd (Y : Matrix κa κa ℂ) (m : GenArena ιm) (qf : GenArena κf)
    (qb : GenArena κb) (qa : GenArena κa) :
    arenaObs (gateOp (fun w : ιm × (κf × κb) => β w.2.2) α r Y)
        (prodRay (prodRay m (prodRay qf qb)) qa)
      = arenaObs (gateOp β α r Y) (prodRay qb qa) := by
  rw [arenaObs_gateOp_prodRay, arenaObs_gateOp_prodRay]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [siteSel_snd (κa := ιm) (fun x : κf × κb => β x.2) s, siteSel_snd (κa := κf) β s,
    arenaObs_one_kronecker, arenaObs_one_kronecker]

/-- A gate between the third of three carriers and a fourth, coupled to the third, reads those
two only, on a product ray. -/
theorem arenaObs_gateOpL_tri_thd (Y : Matrix κb κb ℂ) (m : GenArena ιm) (qf : GenArena κf)
    (qb : GenArena κb) (qa : GenArena κa) :
    arenaObs (gateOpL (fun w : ιm × (κf × κb) => β w.2.2) α r
        ((1 : Matrix ιm ιm ℂ) ⊗ₖ ((1 : Matrix κf κf ℂ) ⊗ₖ Y)))
        (prodRay (prodRay m (prodRay qf qb)) qa)
      = arenaObs (gateOp α β (fun s s' => r s' s) Y) (prodRay qa qb) := by
  rw [arenaObs_gateOpL_prodRay]
  exact (arenaObs_gateOp_snd α (fun x : κf × κb => β x.2) (fun s s' => r s' s)
    ((1 : Matrix κf κf ℂ) ⊗ₖ Y) qa m (prodRay qf qb)).trans
    (arenaObs_gateOp_snd α β (fun s s' => r s' s) Y qa qf qb)

end Reduce

/-! ### The released radar arena -/

section Arena

variable {ιm κf κb κa κr S : Type*} [Fintype ιm] [DecidableEq ιm] [Fintype κf]
  [DecidableEq κf] [Fintype κb] [DecidableEq κb] [Fintype κa] [DecidableEq κa] [Fintype κr]
  [DecidableEq κr] [Fintype S] [DecidableEq S]
  {M₀ : Matrix ιm ιm ℂ} {F₀ : Matrix κf κf ℂ} {B₀ : Matrix κb κb ℂ} {A₀ : Matrix κa κa ℂ}
  {HR : Matrix κr κr ℂ}
  (σ : ιm → S) (φf : κf → S) (β : κb → S) (α : κa → S) (ρ : κr → S)
  (rE r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ : S → S → Prop) [DecidableRel rE] [DecidableRel r₁]
  [DecidableRel r₂] [DecidableRel r₃] [DecidableRel r₄] [DecidableRel r₅] [DecidableRel r₆]
  [DecidableRel r₇] [DecidableRel r₈] [DecidableRel r₉]

/-- **The nine further pointers' observables.** The carriers are the messenger, the far clock,
the moving clock, then the mid clock, then the return carrier.

* `0`: gated by `r₁` between the messenger and the mid clock, coupled to the mid clock's `Ya`;
* `1`: gated by `r₂` between the moving clock and the return carrier, coupled to the moving
  clock's `Yb`;
* `2`, `3`: gated by `r₃`, `r₄` between the messenger and the moving clock, coupled to `Yb`;
* `4`: gated by `r₅` between the far clock and the moving clock, coupled to `Yb`;
* `5`: gated by `r₆` between the messenger and the far clock, coupled to the far clock's `Yf`;
* `6`: gated by `r₇` between the far clock and the moving clock, coupled to `Yf`;
* `7`: gated by `r₈` between the moving clock and the mid clock, coupled to `Yb`;
* `8`: gated by `r₉` between the moving clock and the mid clock, coupled to `Ya`.

The last five are the five gates of `triRun` (#423). -/
def relRadarDrive (Yf : Matrix κf κf ℂ) (Yb : Matrix κb κb ℂ) (Ya : Matrix κa κa ℂ)
    (gA gC gW gF gV gP : ℝ) :
    ℕ → Matrix (((ιm × (κf × κb)) × κa) × κr) (((ιm × (κf × κb)) × κa) × κr) ℂ
  | 0 => (gA • gateOp (fun k : ιm × (κf × κb) => σ k.1) α r₁ Ya) ⊗ₖ (1 : Matrix κr κr ℂ)
  | 1 => gC • gateOpL (fun k : (ιm × (κf × κb)) × κa => β k.1.2.2) ρ r₂
      (((1 : Matrix ιm ιm ℂ) ⊗ₖ ((1 : Matrix κf κf ℂ) ⊗ₖ Yb)) ⊗ₖ (1 : Matrix κa κa ℂ))
  | 2 => ((gW • gateOp σ (fun k : κf × κb => β k.2) r₃ ((1 : Matrix κf κf ℂ) ⊗ₖ Yb))
      ⊗ₖ (1 : Matrix κa κa ℂ)) ⊗ₖ (1 : Matrix κr κr ℂ)
  | 3 => ((gW • gateOp σ (fun k : κf × κb => β k.2) r₄ ((1 : Matrix κf κf ℂ) ⊗ₖ Yb))
      ⊗ₖ (1 : Matrix κa κa ℂ)) ⊗ₖ (1 : Matrix κr κr ℂ)
  | 4 => ((gW • ((1 : Matrix ιm ιm ℂ) ⊗ₖ gateOp φf β r₅ Yb))
      ⊗ₖ (1 : Matrix κa κa ℂ)) ⊗ₖ (1 : Matrix κr κr ℂ)
  | 5 => ((gF • gateOp σ (fun k : κf × κb => φf k.1) r₆ (Yf ⊗ₖ (1 : Matrix κb κb ℂ)))
      ⊗ₖ (1 : Matrix κa κa ℂ)) ⊗ₖ (1 : Matrix κr κr ℂ)
  | 6 => ((gF • ((1 : Matrix ιm ιm ℂ) ⊗ₖ gateOpL φf β r₇ Yf))
      ⊗ₖ (1 : Matrix κa κa ℂ)) ⊗ₖ (1 : Matrix κr κr ℂ)
  | 7 => (gV • gateOpL (fun w : ιm × (κf × κb) => β w.2.2) α r₈
      ((1 : Matrix ιm ιm ℂ) ⊗ₖ ((1 : Matrix κf κf ℂ) ⊗ₖ Yb))) ⊗ₖ (1 : Matrix κr κr ℂ)
  | 8 => (gP • gateOp (fun w : ιm × (κf × κb) => β w.2.2) α r₉ Ya) ⊗ₖ (1 : Matrix κr κr ℂ)
  | _ + 9 => 0

variable (hM : M₀.IsHermitian) (hF : F₀.IsHermitian) (hB : B₀.IsHermitian)
  (hA : A₀.IsHermitian) (hHR : HR.IsHermitian) {f b : ℝ → ℝ} (hf : Function.Periodic f 1)

omit [Fintype S] [DecidableEq S] in
/-- **The five carriers along the run, on the event pointer's fibre where its profile
vanishes**: the messenger and the three clocks on their own free orbits, the return carrier on
its free orbit read at the released clock. -/
theorem relRay_radar {φ : AddCircle (1 : ℝ)} (hφ : hf.lift φ = 0) (c : ℝ) (m : GenArena ιm)
    (qf : GenArena κf) (qb : GenArena κb) (qa : GenArena κa) (q : GenArena κr) (a₀ t : ℝ) :
    relRay (compositeH_isHermitian
          (compositeH_isHermitian hM (compositeH_isHermitian hF hB)) hA)
        (coincProj_isHermitian (fun k : ιm × (κf × κb) => σ k.1) α rE) hHR hf b c
        (prodRay (prodRay m (prodRay qf qb)) qa) q a₀ φ t
      = prodRay (prodRay (prodRay (arenaKick (idxFreeU hM t) m)
            (prodRay (arenaKick (idxFreeU hF t) qf) (arenaKick (idxFreeU hB t) qb)))
            (arenaKick (idxFreeU hA t) qa))
          (arenaKick (idxFreeU hHR
            (relClock (compositeH_isHermitian
                (compositeH_isHermitian hM (compositeH_isHermitian hF hB)) hA)
              (coincProj_isHermitian (fun k : ιm × (κf × κb) => σ k.1) α rE) hf b c
              (prodRay (prodRay m (prodRay qf qb)) qa) a₀ φ t)) q) := by
  unfold relRay
  rw [idxCarrierU_of_lift_eq_zero _ _ hf hφ,
    arenaKick_idxFreeU_composite (compositeH_isHermitian hM (compositeH_isHermitian hF hB)) hA,
    arenaKick_idxFreeU_composite hM (compositeH_isHermitian hF hB),
    arenaKick_idxFreeU_composite hF hB]

variable {φ : AddCircle (1 : ℝ)} (hφ : hf.lift φ = 0) (c : ℝ) (Yf : Matrix κf κf ℂ)
  (Yb : Matrix κb κb ℂ) (Ya : Matrix κa κa ℂ) (gA gC gW gF gV gP z : ℝ) (m : GenArena ιm)
  (qf : GenArena κf) (qb : GenArena κb) (qa : GenArena κa) (q : GenArena κr) (a₀ t : ℝ)

include hφ

/-- ★★ **Pointer `0` reads the messenger and the mid clock.** -/
theorem relRadar_shift_mid :
    z * ∫ u in (0 : ℝ)..t, -2 * arenaObs
        (relRadarDrive σ φf β α ρ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ Yf Yb Ya gA gC gW gF gV gP 0)
        (relRay (compositeH_isHermitian
            (compositeH_isHermitian hM (compositeH_isHermitian hF hB)) hA)
          (coincProj_isHermitian (fun k : ιm × (κf × κb) => σ k.1) α rE) hHR hf b c
          (prodRay (prodRay m (prodRay qf qb)) qa) q a₀ φ u)
      = coincShift hM hA (gateOp σ α r₁ Ya) (z * gA) m qa t := by
  unfold coincShift
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show z * (-2 * arenaObs ((gA • gateOp (fun k : ιm × (κf × κb) => σ k.1) α r₁ Ya)
      ⊗ₖ (1 : Matrix κr κr ℂ)) _) = _
  rw [relRay_radar σ α rE hM hF hB hA hHR hf hφ, arenaObs_kronecker_one, arenaObs_smul_real,
    arenaObs_gateOp_tri_fst]
  ring

/-- ★★ **Pointer `1` reads the return carrier, at the released clock, and the moving
clock.** -/
theorem relRadar_shift_ret :
    z * ∫ u in (0 : ℝ)..t, -2 * arenaObs
        (relRadarDrive σ φf β α ρ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ Yf Yb Ya gA gC gW gF gV gP 1)
        (relRay (compositeH_isHermitian
            (compositeH_isHermitian hM (compositeH_isHermitian hF hB)) hA)
          (coincProj_isHermitian (fun k : ιm × (κf × κb) => σ k.1) α rE) hHR hf b c
          (prodRay (prodRay m (prodRay qf qb)) qa) q a₀ φ u)
      = pathShift (gateOp ρ β (fun s s' => r₂ s' s) Yb) (z * gC)
          (fun s => prodRay (arenaKick (idxFreeU hHR
              (relClock (compositeH_isHermitian
                  (compositeH_isHermitian hM (compositeH_isHermitian hF hB)) hA)
                (coincProj_isHermitian (fun k : ιm × (κf × κb) => σ k.1) α rE) hf b c
                (prodRay (prodRay m (prodRay qf qb)) qa) a₀ φ s)) q)
            (arenaKick (idxFreeU hB s) qb)) t := by
  unfold pathShift
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show z * (-2 * arenaObs (gC • gateOpL (fun k : (ιm × (κf × κb)) × κa => β k.1.2.2) ρ r₂
      (((1 : Matrix ιm ιm ℂ) ⊗ₖ ((1 : Matrix κf κf ℂ) ⊗ₖ Yb)) ⊗ₖ (1 : Matrix κa κa ℂ))) _)
    = _
  rw [relRay_radar σ α rE hM hF hB hA hHR hf hφ, arenaObs_smul_real, arenaObs_gateOpL_tri]
  ring

/-- ★★ **Pointer `2` reads the messenger and the moving clock** (the emission's gate). -/
theorem relRadar_shift_emit :
    z * ∫ u in (0 : ℝ)..t, -2 * arenaObs
        (relRadarDrive σ φf β α ρ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ Yf Yb Ya gA gC gW gF gV gP 2)
        (relRay (compositeH_isHermitian
            (compositeH_isHermitian hM (compositeH_isHermitian hF hB)) hA)
          (coincProj_isHermitian (fun k : ιm × (κf × κb) => σ k.1) α rE) hHR hf b c
          (prodRay (prodRay m (prodRay qf qb)) qa) q a₀ φ u)
      = coincShift hM hB (gateOp σ β r₃ Yb) (z * gW) m qb t := by
  unfold coincShift
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show z * (-2 * arenaObs (((gW • gateOp σ (fun k : κf × κb => β k.2) r₃
      ((1 : Matrix κf κf ℂ) ⊗ₖ Yb)) ⊗ₖ (1 : Matrix κa κa ℂ)) ⊗ₖ (1 : Matrix κr κr ℂ)) _) = _
  rw [relRay_radar σ α rE hM hF hB hA hHR hf hφ, arenaObs_kronecker_one,
    arenaObs_kronecker_one, arenaObs_smul_real, arenaObs_gateOp_snd]
  ring

/-- ★★ **Pointer `3` reads the messenger and the moving clock** (the return's gate). -/
theorem relRadar_shift_back :
    z * ∫ u in (0 : ℝ)..t, -2 * arenaObs
        (relRadarDrive σ φf β α ρ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ Yf Yb Ya gA gC gW gF gV gP 3)
        (relRay (compositeH_isHermitian
            (compositeH_isHermitian hM (compositeH_isHermitian hF hB)) hA)
          (coincProj_isHermitian (fun k : ιm × (κf × κb) => σ k.1) α rE) hHR hf b c
          (prodRay (prodRay m (prodRay qf qb)) qa) q a₀ φ u)
      = coincShift hM hB (gateOp σ β r₄ Yb) (z * gW) m qb t := by
  unfold coincShift
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show z * (-2 * arenaObs (((gW • gateOp σ (fun k : κf × κb => β k.2) r₄
      ((1 : Matrix κf κf ℂ) ⊗ₖ Yb)) ⊗ₖ (1 : Matrix κa κa ℂ)) ⊗ₖ (1 : Matrix κr κr ℂ)) _) = _
  rw [relRay_radar σ α rE hM hF hB hA hHR hf hφ, arenaObs_kronecker_one,
    arenaObs_kronecker_one, arenaObs_smul_real, arenaObs_gateOp_snd]
  ring

omit [Fintype S] [DecidableEq S] in
/-- ★★ **Pointer `4` reads the far clock and the moving clock**, coupled to the moving
clock. -/
theorem relRadar_shift_meetB :
    z * ∫ u in (0 : ℝ)..t, -2 * arenaObs
        (relRadarDrive σ φf β α ρ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ Yf Yb Ya gA gC gW gF gV gP 4)
        (relRay (compositeH_isHermitian
            (compositeH_isHermitian hM (compositeH_isHermitian hF hB)) hA)
          (coincProj_isHermitian (fun k : ιm × (κf × κb) => σ k.1) α rE) hHR hf b c
          (prodRay (prodRay m (prodRay qf qb)) qa) q a₀ φ u)
      = coincShift hF hB (gateOp φf β r₅ Yb) (z * gW) qf qb t := by
  unfold coincShift
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show z * (-2 * arenaObs (((gW • ((1 : Matrix ιm ιm ℂ) ⊗ₖ gateOp φf β r₅ Yb))
      ⊗ₖ (1 : Matrix κa κa ℂ)) ⊗ₖ (1 : Matrix κr κr ℂ)) _) = _
  rw [relRay_radar σ α rE hM hF hB hA hHR hf hφ, arenaObs_kronecker_one,
    arenaObs_kronecker_one, arenaObs_smul_real, arenaObs_one_kronecker]
  ring

/-- ★★ **Pointer `5` reads the messenger and the far clock**, coupled to the far clock. -/
theorem relRadar_shift_relay :
    z * ∫ u in (0 : ℝ)..t, -2 * arenaObs
        (relRadarDrive σ φf β α ρ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ Yf Yb Ya gA gC gW gF gV gP 5)
        (relRay (compositeH_isHermitian
            (compositeH_isHermitian hM (compositeH_isHermitian hF hB)) hA)
          (coincProj_isHermitian (fun k : ιm × (κf × κb) => σ k.1) α rE) hHR hf b c
          (prodRay (prodRay m (prodRay qf qb)) qa) q a₀ φ u)
      = coincShift hM hF (gateOp σ φf r₆ Yf) (z * gF) m qf t := by
  unfold coincShift
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show z * (-2 * arenaObs (((gF • gateOp σ (fun k : κf × κb => φf k.1) r₆
      (Yf ⊗ₖ (1 : Matrix κb κb ℂ))) ⊗ₖ (1 : Matrix κa κa ℂ)) ⊗ₖ (1 : Matrix κr κr ℂ)) _) = _
  rw [relRay_radar σ α rE hM hF hB hA hHR hf hφ, arenaObs_kronecker_one,
    arenaObs_kronecker_one, arenaObs_smul_real, arenaObs_gateOp_fst]
  ring

/-- ★★ **Pointer `6` reads the far clock and the moving clock**, coupled to the far clock. -/
theorem relRadar_shift_meetF :
    z * ∫ u in (0 : ℝ)..t, -2 * arenaObs
        (relRadarDrive σ φf β α ρ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ Yf Yb Ya gA gC gW gF gV gP 6)
        (relRay (compositeH_isHermitian
            (compositeH_isHermitian hM (compositeH_isHermitian hF hB)) hA)
          (coincProj_isHermitian (fun k : ιm × (κf × κb) => σ k.1) α rE) hHR hf b c
          (prodRay (prodRay m (prodRay qf qb)) qa) q a₀ φ u)
      = coincShift hB hF (gateOp β φf (fun s s' => r₇ s' s) Yf) (z * gF) qb qf t := by
  unfold coincShift
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show z * (-2 * arenaObs (((gF • ((1 : Matrix ιm ιm ℂ) ⊗ₖ gateOpL φf β r₇ Yf))
      ⊗ₖ (1 : Matrix κa κa ℂ)) ⊗ₖ (1 : Matrix κr κr ℂ)) _) = _
  rw [relRay_radar σ α rE hM hF hB hA hHR hf hφ, arenaObs_kronecker_one,
    arenaObs_kronecker_one, arenaObs_smul_real, arenaObs_one_kronecker,
    arenaObs_gateOpL_prodRay]
  ring

/-- ★★ **Pointer `7` reads the mid clock and the moving clock**, coupled to the moving
clock. -/
theorem relRadar_shift_passB :
    z * ∫ u in (0 : ℝ)..t, -2 * arenaObs
        (relRadarDrive σ φf β α ρ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ Yf Yb Ya gA gC gW gF gV gP 7)
        (relRay (compositeH_isHermitian
            (compositeH_isHermitian hM (compositeH_isHermitian hF hB)) hA)
          (coincProj_isHermitian (fun k : ιm × (κf × κb) => σ k.1) α rE) hHR hf b c
          (prodRay (prodRay m (prodRay qf qb)) qa) q a₀ φ u)
      = coincShift hA hB (gateOp α β (fun s s' => r₈ s' s) Yb) (z * gV) qa qb t := by
  unfold coincShift
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show z * (-2 * arenaObs ((gV • gateOpL (fun w : ιm × (κf × κb) => β w.2.2) α r₈
      ((1 : Matrix ιm ιm ℂ) ⊗ₖ ((1 : Matrix κf κf ℂ) ⊗ₖ Yb))) ⊗ₖ (1 : Matrix κr κr ℂ)) _) = _
  rw [relRay_radar σ α rE hM hF hB hA hHR hf hφ, arenaObs_kronecker_one, arenaObs_smul_real,
    arenaObs_gateOpL_tri_thd]
  ring

/-- ★★ **Pointer `8` reads the moving clock and the mid clock**, coupled to the mid clock. -/
theorem relRadar_shift_passA :
    z * ∫ u in (0 : ℝ)..t, -2 * arenaObs
        (relRadarDrive σ φf β α ρ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ Yf Yb Ya gA gC gW gF gV gP 8)
        (relRay (compositeH_isHermitian
            (compositeH_isHermitian hM (compositeH_isHermitian hF hB)) hA)
          (coincProj_isHermitian (fun k : ιm × (κf × κb) => σ k.1) α rE) hHR hf b c
          (prodRay (prodRay m (prodRay qf qb)) qa) q a₀ φ u)
      = coincShift hB hA (gateOp β α r₉ Ya) (z * gP) qb qa t := by
  unfold coincShift
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show z * (-2 * arenaObs ((gP • gateOp (fun w : ιm × (κf × κb) => β w.2.2) α r₉ Ya)
      ⊗ₖ (1 : Matrix κr κr ℂ)) _) = _
  rw [relRay_radar σ α rE hM hF hB hA hHR hf hφ, arenaObs_kronecker_one, arenaObs_smul_real,
    arenaObs_gateOp_tri_thd]
  ring

/-- **The event pointer reads the messenger and the mid clock**, on its fibre where its profile
vanishes. -/
theorem relRadar_event_obs (s : ℝ) :
    arenaObs (coincProj (fun k : ιm × (κf × κb) => σ k.1) α rE)
        (arenaKick (idxCarrierU (compositeH_isHermitian
            (compositeH_isHermitian hM (compositeH_isHermitian hF hB)) hA)
          (coincProj_isHermitian (fun k : ιm × (κf × κb) => σ k.1) α rE) hf φ s)
          (prodRay (prodRay m (prodRay qf qb)) qa))
      = arenaObs (coincProj σ α rE)
          (prodRay (arenaKick (idxFreeU hM s) m) (arenaKick (idxFreeU hA s) qa)) := by
  rw [idxCarrierU_of_lift_eq_zero _ _ hf hφ,
    arenaKick_idxFreeU_composite (compositeH_isHermitian hM (compositeH_isHermitian hF hB)) hA,
    arenaKick_idxFreeU_composite hM (compositeH_isHermitian hF hB),
    arenaKick_idxFreeU_composite hF hB, arenaObs_coincProj_tri_fst]

end Arena

/-! ### Two arenas with the same event -/

section Congr

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {A₀ B₀ : Matrix ι ι ℂ} {A₁ B₁ : Matrix ι' ι' ℂ} {f : ℝ → ℝ}

/-- ★★ **The released clock depends on the event's occupancy only.** Two arenas whose event
observables have the same expectation along their orbits, at every time, have the same
released clock. -/
theorem relClock_congr (hA : A₀.IsHermitian) (hB : B₀.IsHermitian) (hA' : A₁.IsHermitian)
    (hB' : B₁.IsHermitian) (hf : Function.Periodic f 1) (b : ℝ → ℝ) (c : ℝ) {p : GenArena ι}
    {p' : GenArena ι'} (a₀ : ℝ) (φ : AddCircle (1 : ℝ))
    (h : ∀ s, arenaObs B₀ (arenaKick (idxCarrierU hA hB hf φ s) p)
      = arenaObs B₁ (arenaKick (idxCarrierU hA' hB' hf φ s) p')) (t : ℝ) :
    relClock hA hB hf b c p a₀ φ t = relClock hA' hB' hf b c p' a₀ φ t := by
  unfold relClock idxPointerShift
  simp only [h]

end Congr

end CSD.RecordLayer

end
