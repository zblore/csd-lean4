/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ReleasedCascade
public import CsdLean4.RecordLayer.PathGateHistory
public import CsdLean4.RecordLayer.TwoSiteRelay
public import CsdLean4.RecordLayer.UnifiedReleasedArrival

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
* `relWall_event_obs` — the event pointer reads the messenger and the first clock;
* ★★ `relClock_bounds` — **the released clock of an encounter**: zero until the event's
  occupancy has driven the pointer past the window's threshold, then the flow time less a delay
  that lies inside the passage; `relClock_eq_zero_of_obs_le` (UD-408) — no encounter, no
  release: the clock is `0` while the leak stays below the threshold;
* `continuous_gate_released` — a gate's reading along the released carrier is continuous;
* ★★ `wall_released_gate_weight_at` — the wall gate's two weights between a light packet and
  the moving clock, each at its own packet time;
* ★★ `zone_relay_conditions`, ★★ `released_apart`, ★★ `released_near` — the angle conditions;
* `gatedErr_div_le_wide`, `arrival_ratio_le` — arithmetic for the family.

## Exact scope

* **Identities, bounds and conditions, on the event pointer's fibre where its profile
  vanishes.** No count and no values here; the statement for the family is
  `RecordLayer/ReleasedWallFamily.lean`.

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

/-! ### The released clock of an encounter -/

section Clock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f b : ℝ → ℝ} {A₀ B₀ : Matrix ι ι ℂ}

/-- ★★ **The released clock of an encounter.** The window is shut for a displacement up to
`η₀` and open between `lo` and `hi`. The event's occupancy is in `[0, 1]`, at most `ε` up to
`t_a` and at least `q` on `[t_b, t₀]`, with the leak `ρ ε t_a ≤ η₀`, the dwell
`lo ≤ ρ q (t₀ − t_b)` and `ρ T ≤ hi`, `ρ = −2 f'(φ) ≥ 0`. Then the released clock is `0` up to
`t_a`, and from `t₀` to `T` it is the flow time less a delay between `t_a` and `t₀`. -/
theorem relClock_bounds (hA : A₀.IsHermitian) (hB : B₀.IsHermitian)
    (hf : Function.Periodic f 1) {φ : AddCircle (1 : ℝ)}
    (hκ : 0 ≤ -2 * hf.deriv_periodic.lift φ) (hbc : Continuous b) (hb0 : ∀ x, 0 ≤ b x)
    (hb1 : ∀ x, b x ≤ 1) {a₀ η₀ lo hi : ℝ} (hbz : ∀ x, a₀ ≤ x → x ≤ a₀ + η₀ → b x = 0)
    (hbo : ∀ x, a₀ + lo ≤ x → x ≤ a₀ + hi → b x = 1) {p : GenArena ι} {ta tb t₀ T ε q : ℝ}
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hb0' : tb ≤ t₀) (h0T : t₀ ≤ T)
    (h0 : ∀ s, 0 ≤ s → s ≤ T → 0 ≤ arenaObs B₀ (arenaKick (idxCarrierU hA hB hf φ s) p))
    (h1 : ∀ s, 0 ≤ s → s ≤ T → arenaObs B₀ (arenaKick (idxCarrierU hA hB hf φ s) p) ≤ 1)
    (hε : ∀ s, 0 ≤ s → s ≤ ta → arenaObs B₀ (arenaKick (idxCarrierU hA hB hf φ s) p) ≤ ε)
    (hq : ∀ s, tb ≤ s → s ≤ t₀ → q ≤ arenaObs B₀ (arenaKick (idxCarrierU hA hB hf φ s) p))
    (hleak : -2 * hf.deriv_periodic.lift φ * (ε * ta) ≤ η₀)
    (hlo : lo ≤ -2 * hf.deriv_periodic.lift φ * (q * (t₀ - tb)))
    (hhi : -2 * hf.deriv_periodic.lift φ * T ≤ hi) :
    (∀ t, 0 ≤ t → t ≤ ta → relClock hA hB hf b 1 p a₀ φ t = 0)
      ∧ (∀ t, t₀ ≤ t → t ≤ T → t - t₀ ≤ relClock hA hB hf b 1 p a₀ φ t)
      ∧ ∀ t, ta ≤ t →
        0 ≤ relClock hA hB hf b 1 p a₀ φ t ∧ relClock hA hB hf b 1 p a₀ φ t ≤ t - ta := by
  have hT0 : 0 ≤ T := ((hta.trans hab).trans hb0').trans h0T
  have hε0 : 0 ≤ ε := (h0 0 le_rfl hT0).trans (hε 0 le_rfl hta)
  have hzero : ∀ t, 0 ≤ t → t ≤ ta → relClock hA hB hf b 1 p a₀ φ t = 0 := fun t ht0 ht => by
    unfold relClock
    refine releasedClock_eq_zero_of_obs_le hA hB hf hκ 1 hbz ht0
      (fun s hs0 hs => h0 s hs0 ((hs.trans ht).trans ((hab.trans hb0').trans h0T)))
      (fun s hs0 hs => hε s hs0 (hs.trans ht)) ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hε0) hκ
    linarith
  refine ⟨hzero, fun t ht0 htT => ?_, fun t hat => ⟨?_, ?_⟩⟩
  · have h := le_releasedClock_of_dwell hA hB hf hκ hbc hb0 (c := 1) zero_le_one hbo
      (p := p) (t₂ := tb) (t₀ := t₀) (t := t) (q := q) (hta.trans hab) hb0' ht0
      (fun s hs0 hs => h0 s hs0 (hs.trans htT)) (fun s hs0 hs => h1 s hs0 (hs.trans htT)) hq hlo
      ((mul_le_mul_of_nonneg_left htT hκ).trans hhi)
    unfold relClock
    linarith
  · exact returnClock_nonneg hA hB hf hb0 zero_le_one p a₀ φ (hta.trans hat)
  · have hcont : Continuous fun u : ℝ => b (a₀ + idxPointerShift hA hB hf φ p u) :=
      hbc.comp (continuous_const.add (continuous_idxPointerShift hA hB hf φ p))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 ta) (hcont.intervalIntegrable (μ := volume) ta t)
    have hz := hzero ta hta le_rfl
    unfold relClock at hz ⊢
    have hB' := intervalIntegral.integral_mono_on hat (hcont.intervalIntegrable ta t)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) fun u _ => hb1 _
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hB'
    linarith

/-- **No encounter, no release.** With the window shut for a displacement up to `η₀`, the
event's occupancy between `0` and `ε` up to `t₁` and the leak `ρ ε t₁ ≤ η₀`, the released clock
is `0` at `t₁`. -/
theorem relClock_eq_zero_of_obs_le (hA : A₀.IsHermitian) (hB : B₀.IsHermitian)
    (hf : Function.Periodic f 1) {φ : AddCircle (1 : ℝ)}
    (hκ : 0 ≤ -2 * hf.deriv_periodic.lift φ) {a₀ η₀ : ℝ}
    (hbz : ∀ x, a₀ ≤ x → x ≤ a₀ + η₀ → b x = 0) {p : GenArena ι} {t₁ ε : ℝ} (ht : 0 ≤ t₁)
    (h0 : ∀ s, 0 ≤ s → s ≤ t₁ → 0 ≤ arenaObs B₀ (arenaKick (idxCarrierU hA hB hf φ s) p))
    (hε : ∀ s, 0 ≤ s → s ≤ t₁ → arenaObs B₀ (arenaKick (idxCarrierU hA hB hf φ s) p) ≤ ε)
    (hleak : -2 * hf.deriv_periodic.lift φ * (ε * t₁) ≤ η₀) :
    relClock hA hB hf b 1 p a₀ φ t₁ = 0 := by
  unfold relClock
  exact releasedClock_eq_zero_of_obs_le hA hB hf hκ 1 hbz ht h0 hε hleak

end Clock

/-! ### Continuity of a gate's reading along the released carrier -/

section Continuity

variable {ι κr κb S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κr] [DecidableEq κr]
  [Fintype κb] [DecidableEq κb] [Fintype S] [DecidableEq S] {f b : ℝ → ℝ}
  {A₀ B₀ : Matrix ι ι ℂ} {HR : Matrix κr κr ℂ} {C₀ : Matrix κb κb ℂ}

/-- A gate's reading, between the return carrier at the released clock and a clock on its own
orbit, is continuous in the flow time. -/
theorem continuous_gate_released (hA : A₀.IsHermitian) (hB : B₀.IsHermitian)
    (hf : Function.Periodic f 1) (hbc : Continuous b) (c : ℝ) (hHR : HR.IsHermitian)
    (hC : C₀.IsHermitian) (ρ : κr → S) (β : κb → S) (r : S → S → Prop) [DecidableRel r]
    (Y : Matrix κb κb ℂ) (p : GenArena ι) (q : GenArena κr) (qb : GenArena κb) (a₀ : ℝ)
    (φ : AddCircle (1 : ℝ)) :
    Continuous fun s : ℝ => arenaObs (gateOp ρ β r Y)
      (prodRay (arenaKick (idxFreeU hHR (relClock hA hB hf b c p a₀ φ s)) q)
        (arenaKick (idxFreeU hC s) qb)) := by
  simp only [arenaObs_gateOp_prodRay]
  refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun s' _ => ?_
  by_cases h : r s s'
  · simp only [h, ↓reduceIte]
    exact ((continuous_arenaObs_idxFreeU hHR _ q).comp
      (continuous_returnClock hA hB hf hbc c p a₀ φ)).mul (continuous_arenaObs_idxFreeU hC _ qb)
  · simp only [h, ↓reduceIte]
    exact continuous_const

end Continuity

/-! ### The gate between a light packet and the moving clock, at two packet times -/

section Weights

variable {n N M : ℕ}

/-- ★★ **The wall gate between a light packet and the moving clock, each at its own time.** The
light packet's wall state moved for `σ₁` and the moving clock moved for `σ₂`, with the gate's
budget at most `ε (1 − cos δ)`: if the packet's predicted angle is more than `w + 2δ` from both
levels of the clock and from their mirror images, the weight inside `wallNear w` is at most
`ε`; if it is within `w − 2δ` of both levels' mirror images, the weight outside is at most
`ε`. `wall_observer_gate_weights` is the case `σ₁ = σ₂`. -/
theorem wall_released_gate_weight_at (hn : 0 < n) (hN : 0 < N)
    (hM : 210000 * n ^ 2 * N ≤ M) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {Δ : ℝ}
    (hΔ0 : 0 < Δ) {lo : ℤ} (hlo : 0 < lo) (hhi : 2 * (lo + N) ≤ M)
    {p₀ : ℝ} (hp₀ : |p₀| ≤ 1 / 2)
    (hWD : ∀ m ∈ Finset.Ico lo (lo + N),
      |2 * Real.pi * m / ringLen (1200 * n * N) - p₀| ≤ 1 / (600 * n)) (t₀ t₁ : ℝ)
    (hψ : oddWall (L := M + 1) 1 μ (ringLen (1200 * n * N)) (Finset.Ico lo (lo + N))
      (flatAmpN N) t₀ ≠ 0)
    (hΨ : devicePacket (L := M + 1) (ringHop (1200 * n * N) M) 1 (1 + Δ)
      (flatWindow n N ∪ negWin (flatWindow n N)) (oddExt (flatWindow n N) (flatAmpN N))
      t₁ ≠ 0) {w δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ : Real.cos δ < 1) (hw : 2 * δ ≤ w)
    (hwπ : w + 2 * δ ≤ Real.pi) (σ₁ σ₂ : ℝ)
    (hbudget : 4 * lightBudget n N μ (t₀ + σ₁) + 4 * lightBudget n N 1 (t₁ + σ₂)
      ≤ ε * (1 - Real.cos δ)) :
    ((Real.cos (wallAngle n N μ p₀ (t₀ + σ₁) - wallAngle n N 1 (1 / 2) (t₁ + σ₂))
          < Real.cos (w + 2 * δ)
        ∧ Real.cos (wallAngle n N μ p₀ (t₀ + σ₁) + wallAngle n N 1 (1 / 2) (t₁ + σ₂))
          < Real.cos (w + 2 * δ)
        ∧ Real.cos (wallAngle n N μ p₀ (t₀ + σ₁) - wallAngle n N (1 + Δ) (1 / 2) (t₁ + σ₂))
          < Real.cos (w + 2 * δ)
        ∧ Real.cos (wallAngle n N μ p₀ (t₀ + σ₁) + wallAngle n N (1 + Δ) (1 / 2) (t₁ + σ₂))
          < Real.cos (w + 2 * δ)) →
      arenaObs (coincProj (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
          (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (wallNear (M + 1) w))
        (prodRay
          (arenaKick (idxFreeU (diracHam_isHermitian (L := M + 1)
            (ringHop (1200 * n * N) M) μ) σ₁) (chainRay _ hψ))
          (arenaKick (idxFreeU (deviceHam_isHermitian (L := M + 1)
            (ringHop (1200 * n * N) M) 1 (1 + Δ)) σ₂) (deviceRay _ hΨ))) ≤ ε)
    ∧ ((Real.cos (w - 2 * δ) ≤ Real.cos (wallAngle n N μ p₀ (t₀ + σ₁)
            + wallAngle n N 1 (1 / 2) (t₁ + σ₂))
        ∧ Real.cos (w - 2 * δ) ≤ Real.cos (wallAngle n N μ p₀ (t₀ + σ₁)
            + wallAngle n N (1 + Δ) (1 / 2) (t₁ + σ₂))) →
      arenaObs (coincProj (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
          (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
          fun k k' => ¬ wallNear (M + 1) w k k')
        (prodRay
          (arenaKick (idxFreeU (diracHam_isHermitian (L := M + 1)
            (ringHop (1200 * n * N) M) μ) σ₁) (chainRay _ hψ))
          (arenaKick (idxFreeU (deviceHam_isHermitian (L := M + 1)
            (ringHop (1200 * n * N) M) 1 (1 + Δ)) σ₂) (deviceRay _ hΨ))) ≤ ε) := by
  have hK : 0 < 1200 * n * N := by positivity
  have hcos : 0 < 1 - Real.cos δ := by linarith only [hδ]
  have hMz : (210000 : ℤ) * n ^ 2 * N ≤ M := by exact_mod_cast hM
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have hnN : (0 : ℤ) ≤ n * N := by positivity
  have hsq : (n : ℤ) * N ≤ n ^ 2 * N := by nlinarith only [hn1, hN1, hnN]
  have hNle : (N : ℤ) ≤ n * N := by nlinarith only [hn1, hN1]
  have hlc : (0 : ℤ) < 600 * (n : ℤ) * N := by nlinarith only [hn1, hN1]
  have hhc : 2 * (600 * (n : ℤ) * N + N) ≤ M := by linarith only [hMz, hsq, hNle, hnN]
  have hWDc : ∀ m ∈ Finset.Ico (600 * (n : ℤ) * N) (600 * (n : ℤ) * N + N),
      |2 * Real.pi * m / ringLen (1200 * n * N) - 1 / 2| ≤ 1 / (600 * n) := by
    intro m hm
    have hK' : (0 : ℝ) < ((1200 * n * N : ℕ) : ℝ) := by exact_mod_cast hK
    have hπ := Real.pi_pos
    have e : 2 * Real.pi * (m : ℝ) / ringLen (1200 * n * N)
        = (m : ℝ) / ((1200 * n * N : ℕ) : ℝ) := by
      rw [ringLen]
      field_simp
    rw [e]
    exact flatWindow_width hn hN m hm
  have a := one_sub_sum_arenaObs_wallArc_lightWall_le hn hN hM hμ0 hμ1 hlo hhi hp₀ hWD t₀
    hψ hδ σ₁
  have b := one_sub_sum_arenaObs_wallArcs_icoDevice_time_le (lo := 600 * (n : ℤ) * N)
    (p₀ := 1 / 2) hn hN hM hΔ0 hlc hhc (by rw [abs_of_pos (by norm_num)]) hWDc t₁ hΨ hδ σ₂
  have hout := (add_le_add a b).trans hbudget
  rw [← add_mul] at hout
  unfold wallAngle
  refine ⟨fun hap => ?_, fun hne => ?_⟩
  · exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_right
      (wallGate_le hδ0 (by linarith only [hw, hδ0]) hwπ hap.1 hap.2.1 hap.2.2.1 hap.2.2.2 _ _)
      hcos.le).trans hout) hcos
  · exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_right
      (wallGate_not_le_mirror hδ0 hw (by linarith only [hw, hwπ, hδ0]) hne.1 hne.2 _ _)
      hcos.le).trans hout) hcos

end Weights

/-! ### Angle conditions -/

/-- ★★ **A messenger in straight motion and a zone of half-width `w` about a site.** The
messenger's angle is `φ₀ + a s`, the site's is `d ≤ π`. Up to `(d − w − 3δ − φ₀)/a` the two are
more than `w + 2δ` apart both ways round; from `(d − w + 2δ − φ₀)/a` to `(d + w − 2δ − φ₀)/a`
they are within `w − 2δ`. -/
theorem zone_relay_conditions {a φ₀ d δ w : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hw : 2 * δ ≤ w)
    (hφ : 0 ≤ φ₀) (hd : d ≤ Real.pi) (hwd : w + 3 * δ ≤ d) :
    (∀ s, 0 ≤ s → s ≤ (d - w - 3 * δ - φ₀) / a →
        Real.cos (φ₀ + a * s - d) < Real.cos (w + 2 * δ)
          ∧ Real.cos (φ₀ + a * s + d) < Real.cos (w + 2 * δ))
      ∧ ∀ s, (d - w + 2 * δ - φ₀) / a ≤ s → s ≤ (d + w - 2 * δ - φ₀) / a →
        Real.cos (w - 2 * δ) ≤ Real.cos (φ₀ + a * s - d) := by
  have hπ := Real.pi_pos
  constructor
  · intro s hs0 hs
    have h1 : a * s ≤ d - w - 3 * δ - φ₀ := by
      have := (le_div_iff₀ ha).1 hs
      linarith only [this, mul_comm s a]
    have h0 : 0 ≤ a * s := mul_nonneg ha.le hs0
    constructor
    · rw [← Real.cos_neg]
      exact cos_lt_cos_of_between (by linarith only [hδ, hw]) (by linarith only [h1, hδ])
        (by linarith only [h0, hφ, hd, hwd, hδ, hπ, hw])
    · exact cos_lt_cos_of_between (by linarith only [hδ, hw])
        (by linarith only [h0, hφ, hwd, hδ]) (by linarith only [h1, hd, hδ])
  · intro s hs1 hs2
    have h1 : d - w + 2 * δ - φ₀ ≤ a * s := by
      have := (div_le_iff₀ ha).1 hs1
      linarith only [this, mul_comm s a]
    have h2 : a * s ≤ d + w - 2 * δ - φ₀ := by
      have := (le_div_iff₀ ha).1 hs2
      linarith only [this, mul_comm s a]
    exact cos_le_cos_of_abs_le (abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩)
      (by linarith only [hwd, hd, hδ])

/-- ★★ **The return carrier is apart from the moving clock until it has nearly reached it.**
With the return carrier's angle `−π/2 + A_κ` and the clock's two levels at `B₁ − F` and
`B₂ − F₂`: the four apart conditions for the gate width `3000 δ`. -/
theorem released_apart {Ak B1 B2 F F2 δ : ℝ} (hδ : 0 < δ)
    (hAk : 0 ≤ Ak) (hB2 : 0 ≤ B2) (hB21 : B2 ≤ B1) (hF2 : 0 ≤ F2)
    (hF21 : F2 ≤ F) (hFd : F - F2 ≤ δ / 2)
    (hmain : Ak + B1 ≤ Real.pi / 2 - 3997 * δ + F)
    (hz2 : Ak - B2 + F2 ≤ Real.pi / 2 - 3004 * δ) :
    Real.cos (-(Real.pi / 2) + Ak - (B1 - F)) < Real.cos (3000 * δ + 2 * δ)
      ∧ Real.cos (-(Real.pi / 2) + Ak + (B1 - F)) < Real.cos (3000 * δ + 2 * δ)
      ∧ Real.cos (-(Real.pi / 2) + Ak - (B2 - F2)) < Real.cos (3000 * δ + 2 * δ)
      ∧ Real.cos (-(Real.pi / 2) + Ak + (B2 - F2)) < Real.cos (3000 * δ + 2 * δ) := by
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  have hF0 : 0 ≤ F := hF2.trans hF21
  have hB10 : 0 ≤ B1 := hB2.trans hB21
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← Real.cos_neg] <;>
    refine cos_lt_cos_of_between (by linarith only [hδ]) ?_ ?_ <;>
    linarith only [hδ, hAk, hB2, hB21, hF2, hF21, hFd, hmain, hz2, hπ3, hπ4, hF0, hB10]

/-- ★★ **The return carrier is near the moving clock around their meeting.** -/
theorem released_near {As Ak B1 B2 F F2 δ : ℝ} (hδ : 0 < δ) (hδs : 6000 * δ ≤ 1 / 10)
    (hFd : F - F2 ≤ δ / 2) (hF21 : F2 ≤ F) (hBd : B1 - B2 ≤ δ / 2) (hB21 : B2 ≤ B1)
    (h1 : Real.pi - 2000 * δ ≤ As + B1) (h2 : As + B1 ≤ Real.pi + 1000 * δ)
    (hk1 : As - (Real.pi / 2 - F) ≤ Ak) (hk2 : Ak ≤ As - (Real.pi / 2 - 1003 * δ - F)) :
    Real.cos (3000 * δ - 2 * δ) ≤ Real.cos (-(Real.pi / 2) + Ak + (B1 - F))
      ∧ Real.cos (3000 * δ - 2 * δ) ≤ Real.cos (-(Real.pi / 2) + Ak + (B2 - F2)) := by
  have hπ3 := Real.pi_gt_three
  constructor
  · exact cos_le_cos_of_abs_le (abs_le.2 ⟨by linarith only [h1, hk1, hδ],
      by linarith only [h2, hk2, hδ]⟩) (by linarith only [hδs, hπ3, hδ])
  · exact cos_le_cos_of_abs_le (abs_le.2 ⟨by linarith only [h1, hk1, hδ, hBd, hF21],
      by linarith only [h2, hk2, hδ, hB21, hFd]⟩) (by linarith only [hδs, hπ3, hδ])

/-- A gated count's error against the rest rate, for a closing gap up to `K/(10 X)`: at most
`23 K/X`. -/
theorem gatedErr_div_le_wide {K X Δ g t tb : ℝ} (hK : 0 < K) (hX : 100 ≤ X) (hΔ : Δ * K = X)
    (hg0 : 0 ≤ g) (hg : g ≤ Δ / 5) (htb : t ≤ tb) (e : tb - t ≤ K / (10 * X)) :
    gatedErr (2 * g) t tb / Δ ≤ 23 * (K / X) := by
  have hX0 : 0 < X := by linarith only [hX]
  have hΔ0 : 0 < Δ := by
    by_contra h
    rw [not_lt] at h
    nlinarith only [mul_nonneg (neg_nonneg.2 h) hK.le, hΔ, hX0]
  have hΔq : Δ * (K / X) = 1 := by
    rw [← mul_div_assoc, hΔ, div_self hX0.ne']
  have e' : K / (10 * X) = K / X / 10 := by
    field_simp
  have hd0 : 0 ≤ tb - t := sub_nonneg.2 htb
  have hu0 : 0 ≤ g * (tb - t) := mul_nonneg hg0 hd0
  have hu : g * (tb - t) ≤ Δ / 5 * (K / (10 * X)) := mul_le_mul hg e hd0 (by linarith only [hΔ0])
  have hu' : g * (tb - t) ≤ 1 / 50 := by
    have e2 : Δ / 5 * (K / (10 * X)) = 1 / 50 * (Δ * (K / X)) := by
      rw [e']
      ring
    rw [e2, hΔq, mul_one] at hu
    exact hu
  have hπ := Real.pi_lt_d2
  have s1 : 2 * Real.pi * (6 * (g * (tb - t)) + 7 / 2) ≤ 6.3 * (6 * (g * (tb - t)) + 7 / 2) :=
    mul_le_mul_of_nonneg_right (by linarith only [hπ]) (by linarith only [hu0])
  rw [div_le_iff₀ hΔ0, gatedErr]
  have e3 : 23 * (K / X) * Δ = 23 * (Δ * (K / X)) := by ring
  rw [e3, hΔq]
  have e4 : 2 * Real.pi * (3 * (2 * g) * (tb - t) + 7 / 2)
      = 2 * Real.pi * (6 * (g * (tb - t)) + 7 / 2) := by ring
  rw [e4]
  norm_num at hu' s1 ⊢
  linarith only [hu', s1]

/-- The two arrival times compared: with `A = a K` in `[1 − 2q, 1]`, `2/5 ≤ v ≤ 9/20` and
numerators within `g` of one another, `P₁/(A + v)` is within `g + 3q` of `P₂/(A (1 + v))`. -/
theorem arrival_ratio_le {A v P₁ P₂ g q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 10000)
    (hA1 : 1 - 2 * q ≤ A) (hA2 : A ≤ 1) (hv1 : 2 / 5 ≤ v) (hv2 : v ≤ 9 / 20)
    (hP0 : 0 ≤ P₁) (hP : P₁ ≤ 63 / 20) (hg : |P₁ - P₂| ≤ g) :
    |P₁ / (A + v) - P₂ / (A * (1 + v))| ≤ g + 3 * q := by
  have hA0 : 0 < A := by linarith only [hA1, hq]
  have hAv : 0 < A + v := by linarith only [hA0, hv1]
  have h1v : 0 < 1 + v := by linarith only [hv1]
  have hd1 : 1 ≤ A * (1 + v) := by nlinarith only [hA1, hq, hv1]
  have hd2 : 1 ≤ (A + v) * (A * (1 + v)) := by nlinarith only [hA1, hq, hv1, hd1]
  have e : P₁ / (A + v) - P₂ / (A * (1 + v))
      = (P₁ - P₂) * (1 / (A * (1 + v)))
        - v * P₁ * (1 - A) * (1 / ((A + v) * (A * (1 + v)))) := by
    field_simp
    ring
  have i1 : 1 / (A * (1 + v)) ≤ 1 := by
    rw [div_le_one (by linarith only [hd1])]
    exact hd1
  have i2 : 1 / ((A + v) * (A * (1 + v))) ≤ 1 := by
    rw [div_le_one (by linarith only [hd2])]
    exact hd2
  have j1 : (0 : ℝ) ≤ 1 / (A * (1 + v)) := by positivity
  have j2 : (0 : ℝ) ≤ 1 / ((A + v) * (A * (1 + v))) := by positivity
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  have t1 : |(P₁ - P₂) * (1 / (A * (1 + v)))| ≤ g := by
    rw [abs_mul, abs_of_nonneg j1]
    nlinarith only [hg, i1, j1, abs_nonneg (P₁ - P₂)]
  have hn0 : 0 ≤ v * P₁ * (1 - A) :=
    mul_nonneg (mul_nonneg (by linarith only [hv1]) hP0) (by linarith only [hA2])
  have hn1 : v * P₁ * (1 - A) ≤ 3 * q := by
    have h1 : v * P₁ ≤ 9 / 20 * (63 / 20) :=
      mul_le_mul hv2 hP hP0 (by norm_num)
    nlinarith only [h1, hA1, hq0, mul_nonneg (by linarith only [hv1] : (0 : ℝ) ≤ v) hP0]
  have t2 : |v * P₁ * (1 - A) * (1 / ((A + v) * (A * (1 + v))))| ≤ 3 * q := by
    rw [abs_mul, abs_of_nonneg hn0, abs_of_nonneg j2]
    nlinarith only [hn0, hn1, i2, j2]
  rw [e]
  exact (abs_sub _ _).trans (by linarith only [t1, t2])

end CSD.RecordLayer

end
