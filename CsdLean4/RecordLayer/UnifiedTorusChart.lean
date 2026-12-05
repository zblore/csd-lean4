/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusPinnedClock
public import CsdLean4.RecordLayer.RadarTrilateration

/-!
# A resting group's tick counts locate a place of the torus

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, third brick: statement S1 of
[`specs/unified-m7-feasibility.md`](../../specs/unified-m7-feasibility.md) §5 (a resting
group's spatial chart from records), obligations UO-17 and UO-29, link L3 of the skeleton
for `d ≥ 2`. No new assumption beyond those of UD-313 and UD-314.

`RecordLayer/UnifiedTorusPinnedClock.lean` reads one messenger's arrival at one clock as a
count. Here several clocks each read their own messenger, all sent from the origin at the
flow time `0`, and the counts are joined by the geometry: `trilateration_stable`
(`RecordLayer/RadarTrilateration.lean`) turns the counts into a place.

* `norm_sub_add_smul`, `abs_read_distance_sub_le` — a count that is within `e` of a flow
  time `t_a`, itself at most `g` before the arrival time `T`, gives the distance `T ‖V‖`
  within `‖V‖ (e + g)` when multiplied by the speed `‖V‖`;
* ★★ `chart_of_arrival_counts` — **the join, with no arena.** Observers at `x + T i • V i`
  with the geometry constant `K`: any point whose distance to each observer is that
  observer's count times its speed lies within
  `K Σ_i (Δ_i (2 T_i ‖V_i‖ + Δ_i) + Δ₀ (2 T₀ ‖V₀‖ + Δ₀))/2` of `x`, `Δ = ‖V‖ (e + g)`;
* `groupVelVec` — the group velocity as a vector of `EuclideanSpace ℝ ι`, in sites per unit
  of flow time;
* ★★ `torus_resting_counts` — the counts of the resting group with the flow time each is
  near, before the geometry;
* ★★★ `torus_resting_chart` — **the counts of a resting group locate the origin.** For a
  finite family of observers `j`, each with the run of `torus_tickClock_aimed_time` (its own
  flat messenger packet from the origin with momentum `k₀ j`, its own clock at a site, its
  own pointer), and the observers' places `T j • V j` with geometry constant `K` about the
  observer `j₀`: at reading times `t j` in the windows there are tick counts `N j`, one of
  each flow, such that every point `y` of `EuclideanSpace ℝ ι` whose distance to each place
  is `‖V j‖ N j (2π/R j)` has `‖y‖` at most the bound above, with
  `Δ j = ‖V j‖ ((3π/2)(t_b − t_a) + 7π/R + (T − t_a))`.

## Exact scope

* **One flow for each observer, not one run.** `torus_resting_chart` has a flow, an arena
  and a start for each observer. The counts are records of `card O` runs from one
  preparation family, joined by the geometry. One arena that carries all the messengers,
  clocks and pointers (a flow with `m` pointers on a composite of `2m` carriers) is not
  built, so this is not yet "the records of one run".
* **What is read and what is supplied.** Read: the counts. Supplied by the arena: each
  messenger's speed `‖V j‖` (the group velocity of its prepared momentum), each clock's
  rate `R j`, the observers' places and the constant `K`. So by the test of UO-29 this is
  not that obligation: the observers' positions are among the hypotheses. It is statement
  S1, on which the author marked M7 (2026-11-18).
* **The observers' places are the aim points.** The place of observer `j` is `T j • V j`,
  the point its messenger's box reaches at `T j`. Its clock sits at a site within the
  angles `δ j i` of that point on every axis (`haim`); that difference is not in the bound.
  The places are in sites, in the plane; the torus's identification of sites `L` apart is
  not used, and each run has less than one turn on the axis `i₀ j` (`hwrap`).
* **The emission is at the flow time `0`.** Every pointer ticks from the start, so the
  counts time the trip from the common start; nothing reads the emission.
* **The clocks do not hop** (UD-314), so the group rests in the lattice's frame. **No
  values:** no lattice, windows and widths are shown to meet the hypotheses together, and
  the bound is not shown small. The lattice's direction term (UD-207) is inside
  `groupVelD`: the speeds `‖V j‖` differ with the direction and no statement here bounds
  that.
* **A point consistent with the readings is supposed.** The theorem bounds every `y` with
  the read distances; it does not show one exists.
* **The fibres where both profiles vanish, from product rays** (UA-18 (b)). All times are
  flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444, ~~#293~~;
`specs/unified-record-spacetime-plan.md` (UA-18, UO-17, UO-29, UD-313, UD-314, UD-315; §9
"the geometry joins them"); `specs/unified-m7-feasibility.md` (§5 S1);
`RecordLayer/UnifiedTorusPinnedClock.lean` (`torus_tickClock_aimed_time`);
`RecordLayer/RadarTrilateration.lean` (`trilateration_stable`, `exists_trilateration_const`,
`RadarGeneralPosition`); `CV/DiracAnisotropy.lean` (`groupVelD`, `massless_anisotropy`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The join: counts, speeds and the geometry constant -/

section Join

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The distance from `x` to the point reached from it at the velocity `V` in the time
`T ≥ 0`. -/
theorem norm_sub_add_smul (x V : E) {T : ℝ} (hT : 0 ≤ T) : ‖x - (x + T • V)‖ = T * ‖V‖ := by
  rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hT]

/-- A reading `c` within `e` of a flow time `t_a` that is at most `g` before the arrival
time `T`, times the speed, is the distance within `‖V‖ (e + g)`. -/
theorem abs_read_distance_sub_le (x V : E) {T ta c e g : ℝ} (hT : 0 ≤ T)
    (hc : |c - ta| ≤ e) (hta : ta ≤ T) (hg : T - ta ≤ g) :
    |‖V‖ * c - ‖x - (x + T • V)‖| ≤ ‖V‖ * (e + g) := by
  rw [norm_sub_add_smul x V hT, show ‖V‖ * c - T * ‖V‖ = ‖V‖ * (c - T) by ring, abs_mul,
    abs_of_nonneg (norm_nonneg V)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg V)
  have h1 : |c - T| ≤ |c - ta| + |ta - T| := abs_sub_le c ta T
  have h2 : |ta - T| = T - ta := by
    rw [abs_sub_comm, abs_of_nonneg (show (0 : ℝ) ≤ T - ta by linarith)]
  linarith

variable {P : Type*} [Fintype P]

/-- ★★ **Arrival counts locate the place the messengers left.** Observers at `x + T₀ • V₀`
and `x + T i • V i` with the geometry constant `K`. If each observer's reading `c` is within
`e` of a flow time `t_a` at most `g` before its messenger's arrival time, every point `y`
whose distance to each observer is that observer's reading times its messenger's speed lies
within `K Σ_i (Δ_i (2 T_i ‖V_i‖ + Δ_i) + Δ₀ (2 T₀ ‖V₀‖ + Δ₀))/2` of `x`,
`Δ = ‖V‖ (e + g)`. -/
theorem chart_of_arrival_counts {K : ℝ} (hK0 : 0 ≤ K) {x : E} (V₀ : E) (V : P → E) {T₀ : ℝ}
    {T : P → ℝ}
    (hK : ∀ z : E, ‖z‖ ≤ K * ∑ i, |⟪z, (x + T i • V i) - (x + T₀ • V₀)⟫|)
    {c₀ ta₀ e₀ g₀ : ℝ} {c ta e g : P → ℝ} (hT₀ : 0 ≤ T₀) (hT : ∀ i, 0 ≤ T i)
    (hc₀ : |c₀ - ta₀| ≤ e₀) (hc : ∀ i, |c i - ta i| ≤ e i) (hta₀ : ta₀ ≤ T₀)
    (hta : ∀ i, ta i ≤ T i) (hg₀ : T₀ - ta₀ ≤ g₀) (hg : ∀ i, T i - ta i ≤ g i) {y : E}
    (hy₀ : ‖y - (x + T₀ • V₀)‖ = ‖V₀‖ * c₀)
    (hy : ∀ i, ‖y - (x + T i • V i)‖ = ‖V i‖ * c i) :
    ‖y - x‖ ≤ K * ∑ i, (‖V i‖ * (e i + g i) * (2 * (T i * ‖V i‖) + ‖V i‖ * (e i + g i))
      + ‖V₀‖ * (e₀ + g₀) * (2 * (T₀ * ‖V₀‖) + ‖V₀‖ * (e₀ + g₀))) / 2 := by
  have H := trilateration_stable (o := x + T₀ • V₀) (p := fun i => x + T i • V i) hK0 hK
    (x := x) (y := y) (δ₀ := ‖V₀‖ * (e₀ + g₀)) (δ := fun i => ‖V i‖ * (e i + g i))
    (by rw [hy₀]; exact abs_read_distance_sub_le x V₀ hT₀ hc₀ hta₀ hg₀)
    (fun i => by rw [hy i]; exact abs_read_distance_sub_le x (V i) (hT i) (hc i) (hta i) (hg i))
  have hn : ∀ i, ‖x - (x + T i • V i)‖ = T i * ‖V i‖ := fun i =>
    norm_sub_add_smul x (V i) (hT i)
  simp only [hn, norm_sub_add_smul x V₀ hT₀] at H
  exact H

end Join

/-! ### The resting group on the torus -/

section Chart

variable {ι S O : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype O]
  {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} {a : ℕ}
  (e₁ : (ι → ZMod L) × S ≃ Fin (a + 1)) {f g : ℝ → ℝ}

/-- **The group velocity as a vector**, in sites per unit of flow time. -/
def groupVelVec (J μ : ℝ) (k : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (groupVelD J μ k)

omit [Fintype O] in
/-- ★★ **The tick counts of a resting group, with the flow time each is near.** The runs of
`torus_resting_chart`, before the geometry: for reading times `t j` in the windows there are
tick counts `N j`, each of its own flow, with
`|N j (2π/R j) − t_a j| ≤ (3π/2)(t_b j − t_a j) + 7π/R j`. -/
theorem torus_resting_counts (h : IsCliffordFamily α β) {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀)
    (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ)
    {G₁ : O → Matrix (((ι → ZMod L) × S) × Fin 2) (((ι → ZMod L) × S) × Fin 2) ℂ}
    (hG₁ : ∀ j, (G₁ j).IsHermitian) (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g)
    (lo : O → ι → ℤ) {Nw : O → ι → ℕ} (hN : ∀ j i, 0 < Nw j i) (hNL : ∀ j i, Nw j i < L)
    (k₀ : O → ι → ℝ) {wk : O → ι → ℝ} (hwk0 : ∀ j i, 0 ≤ wk j i)
    (hwk : ∀ j, ∀ m ∈ boxWindowD (lo j) (Nw j), ∀ i, |angleZD L m i - k₀ j i| ≤ wk j i)
    (hp : ∀ j, (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD (lo j) (Nw j))
      (unitAmpD L J μ (flatAmpD (lo j) (Nw j))) 0) :
        EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    {θ ψ : O → KTorus} (hθ : ∀ j, hf.lift (θ j).2 = 0) (hψ : ∀ j, hg.lift (ψ j).2 = 0)
    {R : O → ℝ} (hR : ∀ j, 0 < R j)
    (hz : ∀ j, hg.deriv_periodic.lift (ψ j).2 = -R j / 8)
    (hψ1 : ∀ j, rep (ψ j).1 = 1 / 12) (y₀ : O → ι → ZMod L) {w δ : O → ι → ℝ}
    (hδ : ∀ j i, 0 ≤ δ j i) (hγ : ∀ j i, Real.cos (δ j i) < 1)
    (hw : ∀ j i, 2 * δ j i ≤ w j i) (hwπ : ∀ j i, w j i + 2 * δ j i ≤ Real.pi)
    {ε ta tb tc T : O → ℝ}
    (haim : ∀ j i, Real.cos (δ j i)
      < Real.cos (2 * Real.pi * (y₀ j i).val / L
          - 2 * Real.pi / L * groupVelD J μ (k₀ j) i * T j))
    (hε0 : ∀ j, 0 ≤ ε j)
    (hε : ∀ j, flatTailD L J μ (Nw j) (wk j) (fun i => Real.cos (δ j i)) (tc j) ≤ ε j)
    (hta : ∀ j, 0 ≤ ta j) (hab : ∀ j, ta j ≤ tb j) (hbT : ∀ j, tb j ≤ T j)
    (hTc : ∀ j, T j ≤ tc j) {i₀ : O → ι}
    (hfar : ∀ j, w j (i₀ j) + 2 * δ j (i₀ j)
      < |2 * Real.pi / L * groupVelD J μ (k₀ j) (i₀ j)| * (T j - ta j))
    (hwrap : ∀ j, |2 * Real.pi / L * groupVelD J μ (k₀ j) (i₀ j)| * T j
      < 2 * Real.pi - (w j (i₀ j) + 2 * δ j (i₀ j)))
    (hin : ∀ j i, |2 * Real.pi / L * groupVelD J μ (k₀ j) i| * (T j - tb j)
      ≤ w j i - 2 * δ j i)
    (hout : ∀ j i, |2 * Real.pi / L * groupVelD J μ (k₀ j) i| * (tc j - T j)
      ≤ w j i - 2 * δ j i)
    (hsmall : ∀ j, R j / 4 * ε j * (tc j - tb j) ≤ 1 / 6)
    (hη : ∀ j, R j / 4 * ε j * ta j < 1 / 12)
    (t : O → ℝ) (ht1 : ∀ j, tb j ≤ t j) (ht2 : ∀ j, t j ≤ tc j) :
    ∃ N : O → ℕ,
      ∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2)) (latticeDiracHam (L := L) α β J μ)
            (tickClockH (R j)) (G₁ j)
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) (fun _ : Fin 2 => y₀ j)
              (fun k k' => ¬ torusNear L (w j) k k') tickClockY) hf hg hc hcg s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (hp j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), θ j), ψ j))
          (t j) (N j)
        ∧ |(N j : ℝ) * (2 * Real.pi / R j) - ta j|
            ≤ 3 * Real.pi / 2 * (tb j - ta j) + 7 * Real.pi / R j := by
  have hrun := fun j => torus_tickClock_aimed_time e₁ (G₁ := G₁ j) h he hn hμ (hG₁ j) hf hg
    hc hcg (lo j) (hN j) (hNL j) (k₀ j) (hwk0 j) (hwk j) (hp j) (hθ j) (hψ j) (hR j) (hz j)
    (hψ1 j) (y₀ j) (hδ j) (hγ j) (hw j) (hwπ j) (haim j) (hε0 j) (hε j) (hta j) (hab j)
    (hbT j) (hTc j) (hfar j) (hwrap j) (hin j) (hout j) (hsmall j) (hη j) (t j) (ht1 j)
    (ht2 j)
  choose N hN using hrun
  exact ⟨N, hN⟩

/-- ★★★ **The tick counts of a resting group locate the origin.** A finite family of
observers `j`. Each has the run of `torus_tickClock_aimed_time`: a flat messenger packet of
the lattice Dirac field with `μ > 0` from the origin, with momentum `k₀ j` and velocity
`V j = groupVelVec J μ (k₀ j)`; a two-level clock of rate `R j` at a site within `δ j i` of
the angles the messenger's box reaches at `T j`; a pointer coupled to the gate "not near"
times the clock's quadrature. The observers' places are `T j • V j`, with the geometry
constant `K` about the observer `j₀`. Then for reading times `t j` in the windows there are
tick counts `N j`, each of its own flow, such that every point `y` whose distance to each
place is `‖V j‖ N j (2π/R j)` lies within
`K Σ_j (Δ_j (2 T_j ‖V_j‖ + Δ_j) + Δ_{j₀} (2 T_{j₀} ‖V_{j₀}‖ + Δ_{j₀}))/2` of the origin,
`Δ_j = ‖V j‖ ((3π/2)(t_b j − t_a j) + 7π/R j + (T j − t_a j))`. -/
theorem torus_resting_chart (h : IsCliffordFamily α β) {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀)
    (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ)
    {G₁ : O → Matrix (((ι → ZMod L) × S) × Fin 2) (((ι → ZMod L) × S) × Fin 2) ℂ}
    (hG₁ : ∀ j, (G₁ j).IsHermitian) (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g)
    (lo : O → ι → ℤ) {Nw : O → ι → ℕ} (hN : ∀ j i, 0 < Nw j i) (hNL : ∀ j i, Nw j i < L)
    (k₀ : O → ι → ℝ) {wk : O → ι → ℝ} (hwk0 : ∀ j i, 0 ≤ wk j i)
    (hwk : ∀ j, ∀ m ∈ boxWindowD (lo j) (Nw j), ∀ i, |angleZD L m i - k₀ j i| ≤ wk j i)
    (hp : ∀ j, (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD (lo j) (Nw j))
      (unitAmpD L J μ (flatAmpD (lo j) (Nw j))) 0) :
        EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    {θ ψ : O → KTorus} (hθ : ∀ j, hf.lift (θ j).2 = 0) (hψ : ∀ j, hg.lift (ψ j).2 = 0)
    {R : O → ℝ} (hR : ∀ j, 0 < R j)
    (hz : ∀ j, hg.deriv_periodic.lift (ψ j).2 = -R j / 8)
    (hψ1 : ∀ j, rep (ψ j).1 = 1 / 12) (y₀ : O → ι → ZMod L) {w δ : O → ι → ℝ}
    (hδ : ∀ j i, 0 ≤ δ j i) (hγ : ∀ j i, Real.cos (δ j i) < 1)
    (hw : ∀ j i, 2 * δ j i ≤ w j i) (hwπ : ∀ j i, w j i + 2 * δ j i ≤ Real.pi)
    {ε ta tb tc T : O → ℝ}
    (haim : ∀ j i, Real.cos (δ j i)
      < Real.cos (2 * Real.pi * (y₀ j i).val / L
          - 2 * Real.pi / L * groupVelD J μ (k₀ j) i * T j))
    (hε0 : ∀ j, 0 ≤ ε j)
    (hε : ∀ j, flatTailD L J μ (Nw j) (wk j) (fun i => Real.cos (δ j i)) (tc j) ≤ ε j)
    (hta : ∀ j, 0 ≤ ta j) (hab : ∀ j, ta j ≤ tb j) (hbT : ∀ j, tb j ≤ T j)
    (hTc : ∀ j, T j ≤ tc j) {i₀ : O → ι}
    (hfar : ∀ j, w j (i₀ j) + 2 * δ j (i₀ j)
      < |2 * Real.pi / L * groupVelD J μ (k₀ j) (i₀ j)| * (T j - ta j))
    (hwrap : ∀ j, |2 * Real.pi / L * groupVelD J μ (k₀ j) (i₀ j)| * T j
      < 2 * Real.pi - (w j (i₀ j) + 2 * δ j (i₀ j)))
    (hin : ∀ j i, |2 * Real.pi / L * groupVelD J μ (k₀ j) i| * (T j - tb j)
      ≤ w j i - 2 * δ j i)
    (hout : ∀ j i, |2 * Real.pi / L * groupVelD J μ (k₀ j) i| * (tc j - T j)
      ≤ w j i - 2 * δ j i)
    (hsmall : ∀ j, R j / 4 * ε j * (tc j - tb j) ≤ 1 / 6)
    (hη : ∀ j, R j / 4 * ε j * ta j < 1 / 12) (j₀ : O) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z : EuclideanSpace ℝ ι, ‖z‖ ≤ K * ∑ j,
      |⟪z, T j • groupVelVec J μ (k₀ j) - T j₀ • groupVelVec J μ (k₀ j₀)⟫|)
    (t : O → ℝ) (ht1 : ∀ j, tb j ≤ t j) (ht2 : ∀ j, t j ≤ tc j) :
    ∃ N : O → ℕ,
      (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2)) (latticeDiracHam (L := L) α β J μ)
            (tickClockH (R j)) (G₁ j)
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) (fun _ : Fin 2 => y₀ j)
              (fun k k' => ¬ torusNear L (w j) k k') tickClockY) hf hg hc hcg s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (hp j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), θ j), ψ j))
          (t j) (N j))
      ∧ ∀ y : EuclideanSpace ℝ ι,
          (∀ j, ‖y - T j • groupVelVec J μ (k₀ j)‖
            = ‖groupVelVec J μ (k₀ j)‖ * ((N j : ℝ) * (2 * Real.pi / R j))) →
          ‖y‖ ≤ K * ∑ j,
            (‖groupVelVec J μ (k₀ j)‖
                  * (3 * Real.pi / 2 * (tb j - ta j) + 7 * Real.pi / R j + (T j - ta j))
                * (2 * (T j * ‖groupVelVec J μ (k₀ j)‖) + ‖groupVelVec J μ (k₀ j)‖
                  * (3 * Real.pi / 2 * (tb j - ta j) + 7 * Real.pi / R j + (T j - ta j)))
              + ‖groupVelVec J μ (k₀ j₀)‖
                  * (3 * Real.pi / 2 * (tb j₀ - ta j₀) + 7 * Real.pi / R j₀
                    + (T j₀ - ta j₀))
                * (2 * (T j₀ * ‖groupVelVec J μ (k₀ j₀)‖) + ‖groupVelVec J μ (k₀ j₀)‖
                  * (3 * Real.pi / 2 * (tb j₀ - ta j₀) + 7 * Real.pi / R j₀
                    + (T j₀ - ta j₀)))) / 2 := by
  have hrun := fun j => torus_tickClock_aimed_time e₁ (G₁ := G₁ j) h he hn hμ (hG₁ j) hf hg
    hc hcg (lo j) (hN j) (hNL j) (k₀ j) (hwk0 j) (hwk j) (hp j) (hθ j) (hψ j) (hR j) (hz j)
    (hψ1 j) (y₀ j) (hδ j) (hγ j) (hw j) (hwπ j) (haim j) (hε0 j) (hε j) (hta j) (hab j)
    (hbT j) (hTc j) (hfar j) (hwrap j) (hin j) (hout j) (hsmall j) (hη j) (t j) (ht1 j)
    (ht2 j)
  choose N hN' hb using hrun
  refine ⟨N, hN', fun y hy => ?_⟩
  have hT : ∀ j, 0 ≤ T j := fun j => (hta j).trans ((hab j).trans (hbT j))
  have H := chart_of_arrival_counts (x := (0 : EuclideanSpace ℝ ι)) hK0
    (groupVelVec J μ (k₀ j₀)) (fun j => groupVelVec J μ (k₀ j)) (T₀ := T j₀) (T := T)
    (fun z => by simpa only [zero_add] using hK z)
    (c₀ := (N j₀ : ℝ) * (2 * Real.pi / R j₀)) (ta₀ := ta j₀)
    (e₀ := 3 * Real.pi / 2 * (tb j₀ - ta j₀) + 7 * Real.pi / R j₀) (g₀ := T j₀ - ta j₀)
    (c := fun j => (N j : ℝ) * (2 * Real.pi / R j)) (ta := ta)
    (e := fun j => 3 * Real.pi / 2 * (tb j - ta j) + 7 * Real.pi / R j)
    (g := fun j => T j - ta j) (hT j₀) hT (hb j₀) hb ((hab j₀).trans (hbT j₀))
    (fun j => (hab j).trans (hbT j)) le_rfl (fun _ => le_rfl) (y := y)
    (by rw [zero_add]; exact hy j₀) (fun j => by rw [zero_add]; exact hy j)
  rw [sub_zero] at H
  exact H

end Chart

end CSD.RecordLayer

end
