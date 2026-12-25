/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedRadarGeometry

/-!
# Two clocks of the rest group read one messenger at two sites, on one run

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8 ("Operational reconstruction of
coordinates"), the first stage of the link owed after UD-403: a run with packets that holds two
events at two places of one group. Obligations UO-27, UO-30 and UO-32. No new assumption beyond
UA-18. Plan row UD-404 of `specs/unified-record-spacetime-plan.md`; the route is
`specs/future-work.md` §9.6, criteria 1, 5 and 6.

The wall run has one clock at rest, at the far wall, and its one relay event. Here the second
clock of the three-carrier run is also at rest, at the quarter turn of the chain. The light
messenger passes it and then reaches the far wall. Each clock's pointer is gated by "the
messenger is not near this clock", so each reads the flow time of the messenger's arrival at
its own site. The two events are at two places of the rest group, in one run.

* ★★★ `tri_two_relay_counts` — on the three-carrier run, from a product ray on the fibre where
  the profiles vanish: if the second and the fourth pointers have gated histories, both have
  tick counts of the one run in their reading windows, each within `gatedErr` of its rate
  times its gate's closing time;
* ★★ `site_relay_conditions` — a messenger in straight motion is apart from a site until it
  arrives and near it around its arrival: the angle conditions of `wall_relay_history` for a
  site at any angle `d ≤ π`;
* `midTR`, `midTbR`, `midTcR` — the mid clock's gate times;
* ★★★ `two_site_relay_histories` (UD-412) — the two relay pointers' displacements are gated
  histories at the family's gate times, with their margins, and any two counts within their
  errors plus a slack `σ ≤ 1` satisfy the comparison below within `(50 + 2σ) K/k`. The
  displacements do not mention an arena; `RecordLayer/TwoSiteRelayOpen.lean` reads them from an
  open set of pointer angles;
* ★★★ `two_site_relay_family` — **for every `k ≥ 100` and every ring with `4Q` sites: the two
  pointers have tick counts `N_b`, `N_a` of one run at every choice of flow times in the two
  reading windows, and `|(N_a − N_b) · 2π/Δ − (π/2) K| ≤ 50 K/k`.** The difference of the two
  clocks' readings is the quarter chain over the speed `1`; against that distance the error is
  `100/(π k)`, which tends to `0`.

## Exact scope

* **The two clocks are set alike by their preparation**, both a quarter turn early. The
  difference of their readings is a one-way time, and a one-way time depends on how the two
  clocks are set. Here that is supplied by the preparation and is not read from records.
* **The distance `(π/2) K` is the lattice's**: the two sites are a quarter turn apart. It
  enters the statement as the quantity compared with, not as an input to the counts.
* **No moving observer.** The run's second clock is the mid clock, so this run has no clock in
  relative motion and no radar. The stage that follows has the encounter at the mid clock
  release a return carrier to a moving clock; it is owed.
* **One start**: the five pointers at `(1/12, 0)`, on the fibres where the profiles vanish, and
  product rays. No open set of pointer angles is treated here.
* **The reading windows are short**: each gate is closed only while the messenger is beside its
  clock, and the mid clock's gate opens again once the messenger has passed.
* **The other three pointers of the arena are not read.** The mid clock's pointer is the one the
  wall run uses for the return.
* The strengths exist and are not given by a formula; `1 + 1` dimensions.

References: `specs/BACKLOG.md` #447 (RS8), #421, #423; `specs/unified-record-spacetime-plan.md`
(UO-27, UO-30, UO-32, §9.6, UD-191, UD-201 to UD-205, UD-403);
`RecordLayer/UnifiedWallRelay.lean` (`wall_relay_history`); `RecordLayer/UnifiedRingShift.lean`
(`far_wall_clock_swing_fine`); `RecordLayer/UnifiedTriCarrier.lean` (`triRun`);
`RecordLayer/UnifiedPentaRun.lean` (`pentaRun_eq`); `RecordLayer/UnifiedRadarFamily.lean`
(`radar_family_rates`, `radar_family_all_conditions`); `RecordLayer/UnifiedWallValues.lean`
(`wall_values`); `RecordLayer/UnifiedRadarRun.lean` (`gatedErr_div_le`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### Two clocks, each reading the messenger's arrival, on the three-carrier run -/

section TwoRelay

variable {ι κa κb S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κa] [DecidableEq κa]
  [Fintype κb] [DecidableEq κb] [Fintype S] [DecidableEq S] {N : ℕ}
  {e : ι × (κa × κb) ≃ Fin (N + 1)} {M₀ : Matrix ι ι ℂ} {A₀ : Matrix κa κa ℂ}
  {B₀ : Matrix κb κb ℂ} {σ : ι → S} {α : κa → S} {β : κb → S}
  {r₁ r₂ r₃ r₄ r₅ : S → S → Prop} [DecidableRel r₁] [DecidableRel r₂] [DecidableRel r₃]
  [DecidableRel r₄] [DecidableRel r₅] {Ya : Matrix κa κa ℂ} {Yb : Matrix κb κb ℂ}
  {f g k l r : ℝ → ℝ}

/-- ★★★ **Two arrival readings of one run.** The run `triRun` of the messenger and two clocks,
from a product ray on the fibre where the five profiles vanish. If the displacement of the
second pointer (gated by `r₂` between the messenger and clock `B`) and that of the fourth
(gated by `r₄` between the messenger and clock `A`) are gated histories, then at every choice
of flow times in the two reading windows the two pointers have tick counts `N_B`, `N_A`, each a
count of the one run, with `2π N_B` within `gatedErr` of `R_B t_a^B` and `2π N_A` within
`gatedErr` of `R_A t_a^A`. -/
theorem tri_two_relay_counts (hM : M₀.IsHermitian) (hA : A₀.IsHermitian) (hB : B₀.IsHermitian)
    (hYb : Yb.IsHermitian) (hYbs : ∀ i j, β i ≠ β j → Yb i j = 0)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hk : Function.Periodic k 1) (hl : Function.Periodic l 1) (hr : Function.Periodic r 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (hck : ContDiff ℝ ∞ k)
    (hcl : ContDiff ℝ ∞ l) (hcr : ContDiff ℝ ∞ r) (p : GenArena ι) (qa : GenArena κa)
    (qb : GenArena κb) {θ ψ χ ξ ζ : KTorus}
    (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0) (hχ : hk.lift χ.2 = 0)
    (hξ : hl.lift ξ.2 = 0) (hζ : hr.lift ζ.2 = 0)
    (hψ1 : rep ψ.1 = 1 / 12) (hξ1 : rep ξ.1 = 1 / 12)
    {RB RA δb vb tab tbb tcb δa va taa tba tca : ℝ}
    (Hb : IsGatedHistory (coincShift hM hB (gateOp σ β r₂ Yb) (hg.deriv_periodic.lift ψ.2) p qb)
      RB δb vb tab tbb tcb)
    (Ha : IsGatedHistory (coincShift hM hA (gateOp σ α r₄ Ya) (hl.deriv_periodic.lift ξ.2) p qa)
      RA δa va taa tba tca) :
    ∀ sb, tbb ≤ sb → sb ≤ tcb → ∀ sa, tba ≤ sa → sa ≤ tca →
      ∃ Nb Na : ℕ,
        IsTickCount {x : PentaSigma N | x.1.1.1.2 ∈ readyArc 2}
            {x : PentaSigma N | x.1.1.1.2 ∈ displayArc}
            (triRun e M₀ A₀ B₀ σ α β r₁ r₂ r₃ r₄ r₅ Ya Yb hf hg hk hl hr hc hcg hck hcl hcr
              p qa qb θ ψ χ ξ ζ) sb Nb
        ∧ IsTickCount {x : PentaSigma N | x.1.2 ∈ readyArc 2}
            {x : PentaSigma N | x.1.2 ∈ displayArc}
            (triRun e M₀ A₀ B₀ σ α β r₁ r₂ r₃ r₄ r₅ Ya Yb hf hg hk hl hr hc hcg hck hcl hcr
              p qa qb θ ψ χ ξ ζ) sa Na
        ∧ |(Nb : ℝ) * (2 * Real.pi) - RB * tab| ≤ gatedErr vb tab tbb
        ∧ |(Na : ℝ) * (2 * Real.pi) - RA * taa| ≤ gatedErr va taa tba := by
  have hAB := compositeH_isHermitian hA hB
  have hH := compositeH_isHermitian hM hAB
  have e2 : ∀ z : ℝ,
      freeShift hH (gateOp σ (fun k : κa × κb => β k.2) r₂ ((1 : Matrix κa κa ℂ) ⊗ₖ Yb)) z
          (prodRay p (prodRay qa qb))
        = coincShift hM hB (gateOp σ β r₂ Yb) z p qb := fun z =>
    funext fun t => by rw [freeShift_prodRay hM hAB, coincShift_gate_snd σ β r₂ hM hA hB]
  have e4 : ∀ z : ℝ,
      freeShift hH (gateOp σ (fun k : κa × κb => α k.1) r₄ (Ya ⊗ₖ (1 : Matrix κb κb ℂ))) z
          (prodRay p (prodRay qa qb))
        = coincShift hM hA (gateOp σ α r₄ Ya) z p qa := fun z =>
    funext fun t => by rw [freeShift_prodRay hM hAB, coincShift_gate_fst σ α r₄ hM hA hB]
  rw [← e2] at Hb
  rw [← e4] at Ha
  have key := pentaRun_eq (G₃ := ((1 : Matrix ι ι ℂ) ⊗ₖ gateOp α β r₃ Yb))
    (G₄ := (gateOp σ (fun k : κa × κb => α k.1) r₄ (Ya ⊗ₖ (1 : Matrix κb κb ℂ))))
    (G₅ := ((1 : Matrix ι ι ℂ) ⊗ₖ gateOpL α β r₅ Ya)) e hH
    (gateOp_snd_isHermitian σ β r₁ hYb hYbs) (gateOp_snd_isHermitian σ β r₂ hYb hYbs)
    hf hg hk hl hr hc hcg hck hcl hcr (prodRay p (prodRay qa qb)) hθ hψ hχ hξ hζ
  intro sb h1 h2 sa h3 h4
  obtain ⟨Nb, hNb, eb⟩ := Hb.exists_count (X := PentaSigma N) (π := fun x => x.1.1.1.2)
    (γ := (fun t => fiveCoupledFlow (Matrix.reindex e e (compositeH M₀ (compositeH A₀ B₀)))
      (Matrix.reindex e e (gateOp σ (fun k : κa × κb => β k.2) r₁ ((1 : Matrix κa κa ℂ) ⊗ₖ Yb)))
      (Matrix.reindex e e (gateOp σ (fun k : κa × κb => β k.2) r₂ ((1 : Matrix κa κa ℂ) ⊗ₖ Yb)))
      (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ gateOp α β r₃ Yb))
      (Matrix.reindex e e (gateOp σ (fun k : κa × κb => α k.1) r₄ (Ya ⊗ₖ (1 : Matrix κb κb ℂ))))
      (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ gateOpL α β r₅ Ya))
      hf hg hk hl hr hc hcg hck hcl hcr t
      (((((idxArenaEquiv e (prodRay p (prodRay qa qb)), θ), ψ), χ), ξ), ζ))) hψ1
    (fun t _ _ => by
      show (fiveCoupledFlow _ _ _ _ _ _ hf hg hk hl hr hc hcg hck hcl hcr t _).1.1.1.2 = _
      rw [key t]) sb h1 h2
  obtain ⟨Na, hNa, ea⟩ := Ha.exists_count (X := PentaSigma N) (π := fun x => x.1.2)
    (γ := (fun t => fiveCoupledFlow (Matrix.reindex e e (compositeH M₀ (compositeH A₀ B₀)))
      (Matrix.reindex e e (gateOp σ (fun k : κa × κb => β k.2) r₁ ((1 : Matrix κa κa ℂ) ⊗ₖ Yb)))
      (Matrix.reindex e e (gateOp σ (fun k : κa × κb => β k.2) r₂ ((1 : Matrix κa κa ℂ) ⊗ₖ Yb)))
      (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ gateOp α β r₃ Yb))
      (Matrix.reindex e e (gateOp σ (fun k : κa × κb => α k.1) r₄ (Ya ⊗ₖ (1 : Matrix κb κb ℂ))))
      (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ gateOpL α β r₅ Ya))
      hf hg hk hl hr hc hcg hck hcl hcr t
      (((((idxArenaEquiv e (prodRay p (prodRay qa qb)), θ), ψ), χ), ξ), ζ))) hξ1
    (fun t _ _ => by
      show (fiveCoupledFlow _ _ _ _ _ _ hf hg hk hl hr hc hcg hck hcl hcr t _).1.2 = _
      rw [key t]) sa h3 h4
  exact ⟨Nb, Na, hNb, hNa, eb, ea⟩

end TwoRelay

/-! ### The angle conditions for a clock at a site -/

/-- ★★ **A messenger that moves straight is apart from a site until it arrives and near it
around its arrival.** The messenger's angle is `φ₀ + a s`, the site's is `d ≤ π`, with
`6δ ≤ d − φ₀` and the gate width `3δ`. Up to `(d − 6δ − φ₀)/a` the two are more than `5δ`
apart both ways round; from `(d − δ − φ₀)/a` to `(d + δ − φ₀)/a` they are within `δ`. -/
theorem site_relay_conditions {a φ₀ d δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hφ : 0 ≤ φ₀)
    (h6 : 6 * δ ≤ d - φ₀) (hd : d ≤ Real.pi) :
    (∀ s, 0 ≤ s → s ≤ (d - 6 * δ - φ₀) / a →
        Real.cos (φ₀ + a * s - d) < Real.cos (3 * δ + 2 * δ)
          ∧ Real.cos (φ₀ + a * s + d) < Real.cos (3 * δ + 2 * δ))
      ∧ ∀ s, (d - δ - φ₀) / a ≤ s → s ≤ (d + δ - φ₀) / a →
        Real.cos (3 * δ - 2 * δ) ≤ Real.cos (φ₀ + a * s - d) := by
  have hπ := Real.pi_pos
  constructor
  · intro s hs0 hs
    have h1 : a * s ≤ d - 6 * δ - φ₀ := by
      have := (le_div_iff₀ ha).1 hs
      linarith only [this, mul_comm s a]
    have h0 : 0 ≤ a * s := mul_nonneg ha.le hs0
    constructor
    · rw [← Real.cos_neg]
      exact cos_lt_cos_of_between (by linarith only [hδ]) (by linarith only [h1, hδ])
        (by linarith only [h0, hφ, hd, h6, hδ, hπ])
    · exact cos_lt_cos_of_between (by linarith only [hδ]) (by linarith only [h0, hφ, h6, hδ])
        (by linarith only [h1, hd, hδ])
  · intro s hs1 hs2
    have h1 : d - δ - φ₀ ≤ a * s := by
      have := (div_le_iff₀ ha).1 hs1
      linarith only [this, mul_comm s a]
    have h2 : a * s ≤ d + δ - φ₀ := by
      have := (le_div_iff₀ ha).1 hs2
      linarith only [this, mul_comm s a]
    exact cos_le_cos_of_abs_le (abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩)
      (by linarith only [h6, hd, hφ, hδ])

/-! ### The family: a clock at the quarter turn and a clock at the far wall -/

/-- **The mid clock's gate begins to close.** -/
def midTR (k M : ℕ) : ℝ :=
  (Real.pi / 2 - 6 * wallDelta k - radarRateB k * radarTau k M) / radarRateA k

/-- **The mid clock's reading window opens.** -/
def midTbR (k M : ℕ) : ℝ :=
  (Real.pi / 2 - wallDelta k - radarRateB k * radarTau k M) / radarRateA k

/-- **The mid clock's reading window closes.** -/
def midTcR (k M : ℕ) : ℝ :=
  (Real.pi / 2 + wallDelta k - radarRateB k * radarTau k M) / radarRateA k

set_option maxHeartbeats 3200000 in
set_option maxHeartbeats 1600000 in
/-- ★★★ **The histories of the two rest clocks' relay pointers, and the arithmetic of their
counts.** For every `k ≥ 100` and every ring with `M + 1 = 4Q` sites, `M ≥ 210000 N³`: there are
strengths, at most a fifth of the gap, such that the far clock's and the mid clock's gate
displacements with the messenger are gated histories at the family's gate times; the reading
windows end by `8K`; the histories' errors are at most `1/100` and each displacement moves by
at most `1/100` while its gate is closed; and any two counts within the gated errors of
`R₀ · famTR` and `R₀ · midTR` plus a slack `σ ≤ 1` satisfy
`|(N_a − N_b) · 2π/Δ − (π/2) K| ≤ (50 + 2σ) K/k`. The displacements do not mention an arena. -/
theorem two_site_relay_histories {k : ℕ} (hk : 100 ≤ k) {M Q : ℕ}
    (hM : 210000 * wallN k ^ 2 * wallN k ≤ M) (hQ : M + 1 = 4 * Q) :
    ∃ (hψ : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (radarRateB k * radarTau k M / radarRateA k) ≠ 0)
      (gA gB : ℝ)
      (hΨA : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (wallWindow (wallN k) ∪ negWin (wallWindow (wallN k)))
        (oddExt (wallWindow (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) ≠ 0)
      (hΨB : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (wallWindow (wallN k) ∪ negWin (wallWindow (wallN k)))
        (oddExt (wallWindow (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) ≠ 0),
      0 < gA ∧ gA ≤ wallGap k / 5 ∧ 0 < gB ∧ gB ≤ wallGap k / 5
      ∧ IsGatedHistory
          (coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'') (levelSwap (ZMod (M +
                  1) × Fin 2))) (-gA) (chainRay _ hψ)
            (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨA)))
          (ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))
          (1 / (24 * (k : ℝ)) + 2 * gA * (1 / (500 * (k : ℝ))) * famTR k M) (2 * gA)
          (famTR k M) (famTbR k M) (famTcR k M)
      ∧ IsGatedHistory
          (coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'') (levelSwap (ZMod (M +
                  1) × Fin 2))) (-gB) (chainRay _ hψ)
            (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB)))
          (ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))
          (1 / (24 * (k : ℝ)) + 2 * gB * (1 / (500 * (k : ℝ))) * midTR k M) (2 * gB)
          (midTR k M) (midTbR k M) (midTcR k M)
      ∧ famTcR k M ≤ 8 * wallK k ∧ midTcR k M ≤ famTcR k M
      ∧ 1 / (24 * (k : ℝ)) + 2 * gA * (1 / (500 * (k : ℝ))) * famTR k M ≤ 1 / 100
      ∧ 1 / (24 * (k : ℝ)) + 2 * gB * (1 / (500 * (k : ℝ))) * midTR k M ≤ 1 / 100
      ∧ (∀ s t, famTbR k M ≤ s → s ≤ t → t ≤ famTcR k M →
          |coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'') (levelSwap (ZMod (M +
                  1) × Fin 2))) (-gA) (chainRay _ hψ)
            (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨA)) t
            - coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k)
                M) (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'') (levelSwap (ZMod (M +
                  1) × Fin 2))) (-gA) (chainRay _ hψ)
            (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                hΨA)) s| ≤ 1 / 100)
      ∧ (∀ s t, midTbR k M ≤ s → s ≤ t → t ≤ midTcR k M →
          |coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'') (levelSwap (ZMod (M +
                  1) × Fin 2))) (-gB) (chainRay _ hψ)
            (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB)) t
            - coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k)
                M) (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'') (levelSwap (ZMod (M +
                  1) × Fin 2))) (-gB) (chainRay _ hψ)
            (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB)) s|
                ≤ 1 / 100)
      ∧ ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ Nb Na : ℕ,
          |(Nb : ℝ) * (2 * Real.pi) - ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) * midTR
              k M|
              ≤ gatedErr (2 * gB) (midTR k M) (midTbR k M) + σ →
          |(Na : ℝ) * (2 * Real.pi) - ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) * famTR
              k M|
              ≤ gatedErr (2 * gA) (famTR k M) (famTbR k M) + σ →
          |((Na : ℝ) - Nb) * (2 * Real.pi) / wallGap k - Real.pi / 2 * wallK k|
              ≤ (50 + 2 * σ) * (wallK k / k) := by
  have hk1 : 1 ≤ k := by omega
  have hX : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have hX0 : (0 : ℝ) < k := by linarith only [hX]
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  obtain ⟨hK0, hKX, hΔK, ha1, ha2, hb1, hb2, hb3, hb4, hR1, hR2⟩ := radar_family_rates hk M
  obtain ⟨c_b₂, c_21, c_2a, c_fast, c_τ, c_δ, c_δπ, c_start, c_η, c_lev⟩ :=
    radar_family_gate_conditions hk M
  obtain ⟨s5, sR, sM, sτ, st₀, sHB, sHA, sclB, sclA, sband⟩ := radar_family_all_conditions hk M
  have hb₁0 : 0 < radarRateB k := c_b₂.trans_le c_21
  have ha0 : 0 < radarRateA k := by linarith only [c_2a, hb₁0]
  have hφ0 : 0 ≤ radarRateB k * radarTau k M := mul_nonneg hb₁0.le c_τ
  have ht₀ : radarRateA k * (radarRateB k * radarTau k M / radarRateA k)
      = radarRateB k * radarTau k M := mul_div_cancel₀ _ ha0.ne'
  have ht₀0 : 0 ≤ radarRateB k * radarTau k M / radarRateA k := div_nonneg hφ0 ha0.le
  -- the carriers
  have hNpos : 0 < wallN k := by
    rw [wallN]
    positivity
  have hkN : k ≤ wallN k := by
    rw [wallN]
    calc k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
      _ ≤ 10 ^ 16 * k ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨-, -, -, -, ⟨hμ0, hμ1⟩, ⟨hΔ0, hΔ12⟩⟩ := wall_values hk1 (t := 0) (t' := 0)
    (by rw [abs_zero]; linarith only [hK0]) (by rw [abs_zero]; linarith only [hK0])
  have hMz : (210000 : ℤ) * (wallN k : ℤ) ^ 2 * wallN k ≤ M := by exact_mod_cast hM
  have hn1 : (1 : ℤ) ≤ wallN k := by exact_mod_cast hNpos
  have hnN : (0 : ℤ) ≤ (wallN k : ℤ) * wallN k := by positivity
  have hsq : (wallN k : ℤ) * wallN k ≤ (wallN k : ℤ) ^ 2 * wallN k := by
    nlinarith only [hn1, hnN]
  have hNle : (wallN k : ℤ) ≤ (wallN k : ℤ) * wallN k := by nlinarith only [hn1]
  have hlo : (0 : ℤ) < 600 * (wallN k : ℤ) * wallN k := by nlinarith only [hn1]
  have hhi : 2 * (600 * (wallN k : ℤ) * wallN k + wallN k) ≤ M := by
    linarith only [hMz, hsq, hNle, hnN]
  have hp₀ : |(1 / 2 : ℝ)| ≤ 1 / 2 := by rw [abs_of_pos (by norm_num)]
  have hWD : ∀ m ∈ Finset.Ico (600 * (wallN k : ℤ) * wallN k)
      (600 * (wallN k : ℤ) * wallN k + wallN k),
      |2 * Real.pi * m / ringLen (1200 * wallN k * wallN k) - 1 / 2|
        ≤ 1 / (600 * (wallN k : ℕ)) := by
    intro m hm
    have hK' : (0 : ℝ) < ((1200 * wallN k * wallN k : ℕ) : ℝ) := by
      exact_mod_cast (by positivity : 0 < 1200 * wallN k * wallN k)
    have e : 2 * Real.pi * (m : ℝ) / ringLen (1200 * wallN k * wallN k)
        = (m : ℝ) / ((1200 * wallN k * wallN k : ℕ) : ℝ) := by
      rw [ringLen]
      field_simp
    rw [e]
    exact flatWindow_width hNpos hNpos m hm
  have hψ : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
      (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
      (flatAmpN (wallN k)) (radarRateB k * radarTau k M / radarRateA k) ≠ 0 := by
    have hnorm := chainInner_icoWall (M := M) hNpos hNpos hμ0 hlo hhi hp₀ hWD
      (radarRateB k * radarTau k M / radarRateA k)
    intro h0
    rw [h0] at hnorm
    simp [chainInner] at hnorm
  -- the two sites
  have hQpos : 0 < Q := by omega
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hφA : (0 : ℝ) + 2 * Real.pi * (ZMod.val (((2 * Q : ℕ) : ZMod (M + 1))))
      / ((M + 1 : ℕ) : ℝ) = Real.pi := by
    rw [ZMod.val_natCast_of_lt (by omega), hQ]
    push_cast
    field_simp
    ring
  have hφB : (0 : ℝ) + 2 * Real.pi * (ZMod.val (((Q : ℕ) : ZMod (M + 1))))
      / ((M + 1 : ℕ) : ℝ) = Real.pi / 2 := by
    rw [ZMod.val_natCast_of_lt (by omega), hQ]
    push_cast
    field_simp
    ring
  -- sizes
  have hRA : ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) = wallGap k :=
    ringRate_zero _ _ hΔ0.le
  have hcos : Real.cos (wallDelta k) < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by linarith only [c_δπ, c_δ] : wallDelta k ≤ Real.pi) c_δ
    rw [Real.cos_zero] at h
    exact h
  have h24 : 1 / (24 * (k : ℝ)) ≤ 1 / 2400 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hX]
  have hτA0 : 0 ≤ Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)) := by
    rw [hRA]
    exact div_nonneg Real.pi_pos.le (by linarith only [hΔ0])
  have hτAK : Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))
      ≤ wallK k := by
    rw [hRA, div_le_iff₀ (by linarith only [hΔ0])]
    nlinarith only [hΔK, hX, Real.pi_lt_four]
  have hbud : ∀ s, 0 ≤ s → s ≤ 8 * wallK k →
      4 * lightBudget (wallN k) (wallN k) (wallMu k)
          (radarRateB k * radarTau k M / radarRateA k + s)
        + 4 * lightBudget (wallN k) (wallN k) 1
          (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))) + s)
        ≤ 1 / (500 * (k : ℝ)) * (1 - Real.cos (wallDelta k)) := by
    intro s hs0 hs
    have b1 : |radarRateB k * radarTau k M / radarRateA k + s| ≤ 10 * wallK k := by
      rw [abs_of_nonneg (by linarith only [ht₀0, hs0])]
      linarith only [st₀, hs, hK0]
    have b2 : |-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))) + s|
        ≤ 10 * wallK k := by
      rw [abs_le]
      constructor <;> linarith only [hτA0, hτAK, hs0, hs, hK0]
    have v := (wall_values hk1 b1 b2).1
    have hc0 : 0 ≤ 1 - Real.cos (wallDelta k) := by linarith only [hcos]
    have hle : 1 / (1000 * (k : ℝ)) ≤ 1 / (500 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hX0]
    exact v.trans (mul_le_mul_of_nonneg_right hle hc0)
  -- the times
  have hstart : 6 * wallDelta k ≤ Real.pi / 2 - radarRateB k * radarTau k M := by
    linarith only [c_start, c_δ, hφ0]
  have hstartA : 6 * wallDelta k ≤ Real.pi - radarRateB k * radarTau k M := by
    linarith only [hstart, Real.pi_pos]
  obtain ⟨apB, nrB⟩ := site_relay_conditions (d := Real.pi / 2) ha0 c_δ hφ0 hstart
    (by linarith only [Real.pi_pos])
  obtain ⟨apA, nrA⟩ := site_relay_conditions (d := Real.pi) ha0 c_δ hφ0 hstartA le_rfl
  have hang : ∀ s : ℝ, wallAngle (wallN k) (wallN k) (wallMu k) (1 / 2)
      (radarRateB k * radarTau k M / radarRateA k + s)
      = radarRateB k * radarTau k M + radarRateA k * s := fun s => by
    show radarRateA k * (radarRateB k * radarTau k M / radarRateA k + s) = _
    rw [mul_add, ht₀]
  have tB0 : 0 ≤ midTR k M := by
    unfold midTR
    exact div_nonneg (by linarith only [hstart]) ha0.le
  have tBab : midTR k M ≤ midTbR k M := by
    unfold midTR midTbR
    exact div_le_div_of_nonneg_right (by linarith only [c_δ]) ha0.le
  have tBbc : midTbR k M ≤ midTcR k M := by
    unfold midTbR midTcR
    exact div_le_div_of_nonneg_right (by linarith only [c_δ]) ha0.le
  have tBA : midTcR k M ≤ famTcR k M := by
    unfold midTcR famTcR
    exact div_le_div_of_nonneg_right (by linarith only [Real.pi_pos]) ha0.le
  have tA0 : 0 ≤ famTR k M := by
    unfold famTR
    exact div_nonneg (by linarith only [hstartA]) ha0.le
  have tAab : famTR k M ≤ famTbR k M := by
    unfold famTR famTbR
    exact div_le_div_of_nonneg_right (by linarith only [c_δ]) ha0.le
  have tAbc : famTbR k M ≤ famTcR k M := by
    unfold famTbR famTcR
    exact div_le_div_of_nonneg_right (by linarith only [c_δ]) ha0.le
  have sR' : famTcR k M ≤ 8 * wallK k := sR
  obtain ⟨gA, hΨA, hgA0, hgA5, hswA⟩ := far_wall_clock_swing_fine (j := k) (M := M) (by omega)
    hkN hNpos hM hΔ0 hΔ12 (((2 * Q : ℕ) : ZMod (M + 1)))
  obtain ⟨gB, hΨB, hgB0, hgB5, hswB⟩ := far_wall_clock_swing_fine (j := k) (M := M) (by omega)
    hkN hNpos hM hΔ0 hΔ12 (((Q : ℕ) : ZMod (M + 1)))
  have HA := wall_relay_history (j := k) hNpos hNpos hM hμ0 hμ1 hΔ0 hlo hhi hp₀ hWD
    (radarRateB k * radarTau k M / radarRateA k) (((2 * Q : ℕ) : ZMod (M + 1))) hψ
    (w := 3 * wallDelta k) (δ := wallDelta k) (ε := 1 / (500 * (k : ℝ)))
    (ta := famTR k M) (tb := famTbR k M) (tc := famTcR k M) c_δ.le hcos
    (by linarith only [c_δ]) (by linarith only [c_δπ, c_δ]) (by positivity) tA0 tAab tAbc
    ((tAab.trans tAbc).trans (sR'.trans sHA))
    (fun s h0 h1 => hbud s h0 (h1.trans sR'))
    (fun s h0 h1 => by
      rw [hφA, hang]
      exact apA s h0 h1)
    (fun s h0 h1 => by
      rw [hφA, hang]
      exact nrA s h0 h1)
    (by
      have := sclA _ ((tAab.trans tAbc).trans sR')
      linarith only [this, h24])
    ((sclA _ (by linarith only [sR', tA0, tAab])).trans (by norm_num)) hgA0 hgA5 hΨA hswA
  have HB := wall_relay_history (j := k) hNpos hNpos hM hμ0 hμ1 hΔ0 hlo hhi hp₀ hWD
    (radarRateB k * radarTau k M / radarRateA k) (((Q : ℕ) : ZMod (M + 1))) hψ
    (w := 3 * wallDelta k) (δ := wallDelta k) (ε := 1 / (500 * (k : ℝ)))
    (ta := midTR k M) (tb := midTbR k M) (tc := midTcR k M) c_δ.le hcos
    (by linarith only [c_δ]) (by linarith only [c_δπ, c_δ]) (by positivity) tB0 tBab tBbc
    ((tBab.trans tBbc).trans ((tBA.trans sR').trans sHA))
    (fun s h0 h1 => hbud s h0 (h1.trans (tBA.trans sR')))
    (fun s h0 h1 => by
      rw [hφB, hang]
      exact apB s h0 h1)
    (fun s h0 h1 => by
      rw [hφB, hang]
      exact nrB s h0 h1)
    (by
      have := sclA _ ((tBab.trans tBbc).trans (tBA.trans sR'))
      linarith only [this, h24])
    ((sclA _ (by linarith only [sR', tBA, tB0, tBab])).trans (by norm_num)) hgB0 hgB5 hΨB hswB
  have hε0 : (0 : ℝ) ≤ 1 / (500 * (k : ℝ)) := by positivity
  have hw1 : 2 * wallDelta k ≤ 3 * wallDelta k := by linarith only [c_δ]
  have hw2 : 3 * wallDelta k + 2 * wallDelta k ≤ Real.pi := by linarith only [c_δπ, c_δ]
  have hYs : ∀ s' (q : GenArena ((ZMod (M + 1) × Fin 2) × Fin 2)),
      |arenaObs (siteSel (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) s' * levelSwap (ZMod
          (M + 1) × Fin 2)) q|
        ≤ arenaObs (siteSel (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) s') q :=
    fun s' q => abs_arenaObs_siteSel_mul_levelSwap_le (fun x : ZMod (M + 1) × Fin 2 => x.1) s' q
  have mA : 1 / (24 * (k : ℝ)) + 2 * gA * (1 / (500 * (k : ℝ))) * famTR k M ≤ 1 / 100 := by
    have h1 := sclA (famTR k M) ((tAab.trans tAbc).trans sR')
    have h2 : 2 * gA * (1 / (500 * (k : ℝ))) * famTR k M ≤ 2 * (ringRate (1200 * wallN k * wallN
        k) M 0 (wallGap k) / 5) * (1 / (500 * (k : ℝ))) * famTR k M := by
      have : 0 ≤ (1 / (500 * (k : ℝ))) * famTR k M := mul_nonneg hε0 tA0
      nlinarith only [this, hgA5]
    linarith only [h1, h2, h24]
  have mB : 1 / (24 * (k : ℝ)) + 2 * gB * (1 / (500 * (k : ℝ))) * midTR k M ≤ 1 / 100 := by
    have h1 := sclA (midTR k M) ((tBab.trans tBbc).trans (tBA.trans sR'))
    have h2 : 2 * gB * (1 / (500 * (k : ℝ))) * midTR k M ≤ 2 * (ringRate (1200 * wallN k * wallN
        k) M 0 (wallGap k) / 5) * (1 / (500 * (k : ℝ))) * midTR k M := by
      have : 0 ≤ (1 / (500 * (k : ℝ))) * midTR k M := mul_nonneg hε0 tB0
      nlinarith only [this, hgB5]
    linarith only [h1, h2, h24]
  obtain ⟨-, wA⟩ := wall_relay_gate_weights (ε := 1 / (500 * (k : ℝ))) hNpos hNpos hM hμ0 hμ1
    hΔ0 hlo hhi hp₀ hWD (radarRateB k * radarTau k M / radarRateA k)
    (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) (((2 * Q : ℕ) : ZMod
        (M + 1))) hψ hΨA c_δ.le hcos hw1 hw2
    tA0 tAab tAbc (fun s h0 h1 => hbud s h0 (h1.trans sR'))
    (fun s h0 h1 => by
      rw [hφA, hang]
      exact apA s h0 h1)
    (fun s h0 h1 => by
      rw [hφA, hang]
      exact nrA s h0 h1)
  obtain ⟨-, wB⟩ := wall_relay_gate_weights (ε := 1 / (500 * (k : ℝ))) hNpos hNpos hM hμ0 hμ1
    hΔ0 hlo hhi hp₀ hWD (radarRateB k * radarTau k M / radarRateA k)
    (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) (((Q : ℕ) : ZMod (M
        + 1))) hψ hΨB c_δ.le hcos hw1 hw2
    tB0 tBab tBbc (fun s h0 h1 => hbud s h0 (h1.trans (tBA.trans sR')))
    (fun s h0 h1 => by
      rw [hφB, hang]
      exact apB s h0 h1)
    (fun s h0 h1 => by
      rw [hφB, hang]
      exact nrB s h0 h1)
  have clA : ∀ s t, famTbR k M ≤ s → s ≤ t → t ≤ famTcR k M →
      |coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
          (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'') (levelSwap (ZMod (M +
                  1) × Fin 2))) (-gA) (chainRay _ hψ)
            (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨA)) t
        - coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
            (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'') (levelSwap (ZMod (M +
                  1) × Fin 2))) (-gA) (chainRay _ hψ)
            (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                hΨA)) s| ≤ 1 / 100 := by
    intro s t hs hst ht
    have h := coincShift_closed_le (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
      (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1) (3 *
          wallDelta k) k' k'')
      (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) (wallMu k))
      (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap
          k)) hYs (-gA) (chainRay _ hψ)
      (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨA)) hε0
          wA s t hs hst ht
    rw [abs_neg, abs_of_pos hgA0] at h
    have h1 := sclA (famTcR k M - famTbR k M) (by linarith only [sR', tA0, tAab])
    have h2 : 2 * gA * (1 / (500 * (k : ℝ))) * (famTcR k M - famTbR k M)
        ≤ 2 * (ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) / 5) * (1 / (500 * (k : ℝ))) *
            (famTcR k M - famTbR k M) := by
      have : 0 ≤ (1 / (500 * (k : ℝ))) * (famTcR k M - famTbR k M) := mul_nonneg hε0
          (sub_nonneg.2 tAbc)
      nlinarith only [this, hgA5]
    linarith only [h, h1, h2]
  have clB : ∀ s t, midTbR k M ≤ s → s ≤ t → t ≤ midTcR k M →
      |coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
          (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'') (levelSwap (ZMod (M +
                  1) × Fin 2))) (-gB) (chainRay _ hψ)
            (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB)) t
        - coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
            (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'') (levelSwap (ZMod (M +
                  1) × Fin 2))) (-gB) (chainRay _ hψ)
            (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB)) s|
                ≤ 1 / 100 := by
    intro s t hs hst ht
    have h := coincShift_closed_le (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
      (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1) (3 *
          wallDelta k) k' k'')
      (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) (wallMu k))
      (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap
          k)) hYs (-gB) (chainRay _ hψ)
      (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB)) hε0 wB s
          t hs hst ht
    rw [abs_neg, abs_of_pos hgB0] at h
    have h1 := sclA (midTcR k M - midTbR k M) (by linarith only [sR', tBA, tB0, tBab])
    have h2 : 2 * gB * (1 / (500 * (k : ℝ))) * (midTcR k M - midTbR k M)
        ≤ 2 * (ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) / 5) * (1 / (500 * (k : ℝ))) *
            (midTcR k M - midTbR k M) := by
      have : 0 ≤ (1 / (500 * (k : ℝ))) * (midTcR k M - midTbR k M) := mul_nonneg hε0
          (sub_nonneg.2 tBbc)
      nlinarith only [this, hgB5]
    linarith only [h, h1, h2]
  refine ⟨hψ, gA, gB, hΨA, hΨB, hgA0, by linarith only [hgA5, hRA], hgB0,
    by linarith only [hgB5, hRA], HA, HB, sR', tBA, mA, mB, clA, clB,
    fun σ hσ0 hσ1 Nb Na eb ea => ?_⟩
  rw [hRA] at ea eb hgA5 hgB5
  have hσq : σ / wallGap k = σ * (wallK k / k) := by
    have hK0' := hK0.ne'
    have hΔ0' := hΔ0.ne'
    rw [← hΔK]
    field_simp
  have hσk : 0 ≤ σ * (wallK k / k) := mul_nonneg hσ0 (by positivity)
  -- the closing gaps
  have hq : wallK k / (k : ℝ) ≤ wallK k / 100 := div_le_div_of_nonneg_left hK0.le (by norm_num) hX
  have hinv2 : (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hX]
  have hinv0 : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
  have haK : 1 - 2 * (1 / (k : ℝ) ^ 2) ≤ radarRateA k * wallK k := by
    have := (div_le_iff₀ hK0).1 ha1
    have e : (2 : ℝ) / (k : ℝ) ^ 2 = 2 * (1 / (k : ℝ) ^ 2) := by ring
    rw [e] at this
    exact this
  have haK1 : radarRateA k * wallK k ≤ 1 := by
    have := (le_div_iff₀ hK0).1 ha2
    exact this
  have hinvA1 : wallK k ≤ 1 / radarRateA k := by
    rw [le_div_iff₀ ha0]
    linarith only [haK1, mul_comm (wallK k) (radarRateA k)]
  have hinvA2 : 1 / radarRateA k ≤ wallK k * (1 + 3 * (1 / (k : ℝ) ^ 2)) := by
    rw [div_le_iff₀ ha0]
    have e : wallK k * (1 + 3 * (1 / (k : ℝ) ^ 2)) * radarRateA k
        = radarRateA k * wallK k * (1 + 3 * (1 / (k : ℝ) ^ 2)) := by ring
    rw [e]
    nlinarith only [haK, hinv2, hinv0]
  have hgapA : famTbR k M - famTR k M ≤ 18 * (wallK k / (10 ^ 5 * (k : ℝ))) := by
    have e : famTbR k M - famTR k M = 5 * wallDelta k * (1 / radarRateA k) := by
      unfold famTbR famTR
      field_simp
      ring
    have e2 : 18 * (wallK k / (10 ^ 5 * (k : ℝ))) = 18 * wallDelta k * wallK k := by
      unfold wallDelta
      field_simp
    rw [e, e2]
    nlinarith only [hinvA2, hinv2, hinv0, c_δ, hK0, mul_pos c_δ hK0]
  have hgapB : midTbR k M - midTR k M ≤ 18 * (wallK k / (10 ^ 5 * (k : ℝ))) := by
    have e : midTbR k M - midTR k M = famTbR k M - famTR k M := by
      unfold midTbR midTR famTbR famTR
      field_simp
      ring
    rw [e]
    exact hgapA
  have gA' := gatedErr_div_le hK0 hX hΔK hgA0.le hgA5 tAab hgapA
  have gB' := gatedErr_div_le hK0 hX hΔK hgB0.le hgB5 tBab hgapB
  have hdiff : famTR k M - midTR k M = Real.pi / 2 * (1 / radarRateA k) := by
    unfold famTR midTR
    field_simp
    ring
  have ea' : |(Na : ℝ) * (2 * Real.pi) / wallGap k - famTR k M|
      ≤ gatedErr (2 * gA) (famTR k M) (famTbR k M) / wallGap k + σ * (wallK k / k) := by
    have e : (Na : ℝ) * (2 * Real.pi) / wallGap k - famTR k M
        = ((Na : ℝ) * (2 * Real.pi) - wallGap k * famTR k M) / wallGap k := by
      field_simp
    rw [e, abs_div, abs_of_pos hΔ0]
    have h1 := div_le_div_of_nonneg_right ea hΔ0.le
    rw [add_div, hσq] at h1
    exact h1
  have eb' : |(Nb : ℝ) * (2 * Real.pi) / wallGap k - midTR k M|
      ≤ gatedErr (2 * gB) (midTR k M) (midTbR k M) / wallGap k + σ * (wallK k / k) := by
    have e : (Nb : ℝ) * (2 * Real.pi) / wallGap k - midTR k M
        = ((Nb : ℝ) * (2 * Real.pi) - wallGap k * midTR k M) / wallGap k := by
      field_simp
    rw [e, abs_div, abs_of_pos hΔ0]
    have h1 := div_le_div_of_nonneg_right eb hΔ0.le
    rw [add_div, hσq] at h1
    exact h1
  have hfin : ((Na : ℝ) - Nb) * (2 * Real.pi) / wallGap k - Real.pi / 2 * wallK k
      = ((Na : ℝ) * (2 * Real.pi) / wallGap k - famTR k M)
        - ((Nb : ℝ) * (2 * Real.pi) / wallGap k - midTR k M)
        + Real.pi / 2 * (1 / radarRateA k - wallK k) := by
    have : famTR k M = midTR k M + Real.pi / 2 * (1 / radarRateA k) := by
      linarith only [hdiff]
    rw [this]
    ring
  rw [hfin]
  have a1 := abs_le.1 (ea'.trans (add_le_add_left gA' _))
  have a2 := abs_le.1 (eb'.trans (add_le_add_left gB' _))
  have hsp0 : 0 ≤ 1 / radarRateA k - wallK k := by linarith only [hinvA1]
  have hsp1 : 1 / radarRateA k - wallK k ≤ wallK k * (3 * (1 / (k : ℝ) ^ 2)) := by
    linarith only [hinvA2]
  have hsp2 : wallK k * (3 * (1 / (k : ℝ) ^ 2)) ≤ wallK k / k := by
    have e : wallK k * (3 * (1 / (k : ℝ) ^ 2)) = wallK k / k * (3 / k) := by
      field_simp
    rw [e]
    have h3 : (3 : ℝ) / k ≤ 1 := by
      rw [div_le_one hX0]
      linarith only [hX]
    exact mul_le_of_le_one_right (by positivity) h3
  have hq0 : 0 ≤ wallK k / (k : ℝ) := by positivity
  rw [abs_le]
  constructor <;> nlinarith only [a1.1, a1.2, a2.1, a2.2, hsp0, hsp1, hsp2, hq0, hπ3, hπ4, hσk,
    mul_nonneg hsp0 Real.pi_pos.le,
    mul_le_mul_of_nonneg_right (show Real.pi / 2 ≤ 2 by linarith only [hπ4]) hsp0]

/-- ★★★ **Two clocks of the rest group read one messenger at two sites, on one run.** For every
`k ≥ 100` and every ring with `M + 1 = 4Q` sites, `M ≥ 210000 N³`, `N = 10¹⁶ k⁴`: the light
messenger's wall state of the wall family, a clock at rest at the far wall (the half turn) and
a clock of the same construction at rest at the quarter turn, both prepared a quarter turn
early, on the three-carrier run with the five wall gates. There are strengths such that, from
the start `(1/12, 0)` of every pointer, at every choice of flow times in the two reading
windows the pointer of the mid clock and the pointer of the far clock have tick counts
`N_b`, `N_a` of that one run, and

`|(N_a − N_b) · 2π/Δ − (π/2) K| ≤ 50 K/k`:

the difference of the two clocks' readings of the messenger's arrival, in the unit `2π/Δ` of
either clock, is the quarter chain `(π/2) K` over the speed `1`, within `50 K/k`. -/
theorem two_site_relay_family {k : ℕ} (hk : 100 ≤ k) {M Q : ℕ}
    (hM : 210000 * wallN k ^ 2 * wallN k ≤ M) (hQ : M + 1 = 4 * Q) :
    ∃ (hψ : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (radarRateB k * radarTau k M / radarRateA k) ≠ 0)
      (gA gB : ℝ)
      (hΨA : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (wallWindow (wallN k) ∪ negWin (wallWindow (wallN k)))
        (oddExt (wallWindow (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) ≠ 0)
      (hΨB : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (wallWindow (wallN k) ∪ negWin (wallWindow (wallN k)))
        (oddExt (wallWindow (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) ≠ 0),
      0 < gA ∧ 0 < gB
      ∧ ∀ (D : ℕ) (e : (ZMod (M + 1) × Fin 2) × (((ZMod (M + 1) × Fin 2) × Fin 2)
          × ((ZMod (M + 1) × Fin 2) × Fin 2)) ≃ Fin (D + 1)),
        ∀ sb, midTbR k M ≤ sb → sb ≤ midTcR k M → ∀ sa, famTbR k M ≤ sa → sa ≤ famTcR k M →
        ∃ Nb Na : ℕ,
          IsTickCount {x : PentaSigma D | x.1.1.1.2 ∈ readyArc 2}
              {x : PentaSigma D | x.1.1.1.2 ∈ displayArc}
              (wallRunAt (wallN k) (wallN k) M (wallMu k) (wallGap k) (3 * wallDelta k) gA gB e
                (chainRay _ hψ)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _)
                  (deviceShift_ne_zero _ hΨA))
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                  (deviceShift_ne_zero _ hΨB))
                ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
                ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
                ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
                ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
                ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) sb Nb
          ∧ IsTickCount {x : PentaSigma D | x.1.2 ∈ readyArc 2}
              {x : PentaSigma D | x.1.2 ∈ displayArc}
              (wallRunAt (wallN k) (wallN k) M (wallMu k) (wallGap k) (3 * wallDelta k) gA gB e
                (chainRay _ hψ)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _)
                  (deviceShift_ne_zero _ hΨA))
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                  (deviceShift_ne_zero _ hΨB))
                ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
                ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
                ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
                ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))
                ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) sa Na
          ∧ |((Na : ℝ) - Nb) * (2 * Real.pi) / wallGap k - Real.pi / 2 * wallK k|
              ≤ 50 * (wallK k / k) := by
  obtain ⟨hψ, gA, gB, hΨA, hΨB, hgA0, -, hgB0, -, HA, HB, -, -, -, -, -, -, Har⟩ :=
    two_site_relay_histories hk hM hQ
  refine ⟨hψ, gA, gB, hΨA, hΨB, hgA0, hgB0, fun D e sb hb1' hb2' sa ha1' ha2' => ?_⟩
  have hrep : rep (((1 / 12 : ℝ) : CircleFibre)) = 1 / 12 :=
    rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  rw [← scaledTrainF_deriv_lift_zero gA] at HA
  rw [← scaledTrainF_deriv_lift_zero gB] at HB
  obtain ⟨Nb, Na, cb, ca, eb, ea⟩ := tri_two_relay_counts (e := e)
    (θ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (χ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ξ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ζ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (r₁ := wallNear (M + 1) (3 * wallDelta k))
    (r₃ := fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'')
    (r₅ := fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'')
    (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) (wallMu k))
    (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
      (1 + wallGap k))
    (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
      (1 + wallGap k))
    (levelSwap_isHermitian (ZMod (M + 1) × Fin 2)) levelSwap_apply_eq_zero_of_site_ne
    (scaledTrainF_periodic gB) (scaledTrainF_periodic gB) (scaledTrainF_periodic gB)
    (scaledTrainF_periodic gA) (scaledTrainF_periodic gA)
    (contDiff_scaledTrainF gB) (contDiff_scaledTrainF gB) (contDiff_scaledTrainF gB)
    (contDiff_scaledTrainF gA) (contDiff_scaledTrainF gA) (chainRay _ hψ)
    (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨA))
    (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
    (scaledTrainF_lift_zero gB) (scaledTrainF_lift_zero gB) (scaledTrainF_lift_zero gB)
    (scaledTrainF_lift_zero gA) (scaledTrainF_lift_zero gA) hrep hrep HB HA sb hb1' hb2' sa
    ha1' ha2'
  have m := Har 0 le_rfl zero_le_one Nb Na (by rw [add_zero]; exact eb)
    (by rw [add_zero]; exact ea)
  rw [mul_zero, add_zero] at m
  exact ⟨Nb, Na, cb, ca, m⟩

end CSD.RecordLayer

end
