/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedWallHistories
public import CsdLean4.RecordLayer.UnifiedGateRegions
public import CsdLean4.RecordLayer.TorusArrival
public import CsdLean4.RecordLayer.PacketOccupancy

/-!
# The gate on the torus: a messenger that arrives at an angle is read as a count

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, first brick: statement S1 of
[`specs/unified-m7-feasibility.md`](../../specs/unified-m7-feasibility.md) §5 (a resting
group's spatial chart from records), obligations UO-17 and UO-29, link L3 of the skeleton
(`specs/unified-record-spacetime-plan.md` §9.1) for `d ≥ 2`. No new assumption beyond UA-18.

On the ring the gate "within the angle `w`" is closed by a messenger that comes along the
one axis. On the torus of any number of axes the relation is "within `w i` on every axis
`i`", and a messenger comes from any direction. This module proves the two weights that the
reading of #394 needs for that relation, and applies it.

* `cos_le_cos_aimed`, `cos_aimed_lt_cos` — an angle that moves at the rate `c` and passes
  `c T` at the flow time `T` is within `a` of it while `|c| |s − T| ≤ a`, and more than `a`
  from it while `a < |c| |s − T| < 2π − a`;
* `torusNear` (two sites within `w i` on every axis), `torusArcBox` (the sites within `δ i`
  of the angle `x i` on every axis), `mem_torusArcBox`, `torusArcBox_eq_arcBoxD`,
  ★ `movedBoxD_one_eq` — the box that moves with a packet started at the origin is the box
  of arcs about the angles `(2π/L) v_i s`;
* ★★ `torusNear_of_mem_torusArcBox`, ★★ `not_torusNear_of_mem_torusArcBox` — two boxes hold
  only related pairs when their centres are within `w i − 2δ i` on **every** axis, and no
  related pair when they are more than `w i + 2δ i` apart on **one** axis;
* `sum_arenaObs_siteSel_eq_siteSetProj`, ★★ `torusGate_not_le`, ★★ `torusGate_le` — for any
  messenger ray on the torus and any ray of a second carrier with sites on the torus, the
  weight outside (inside) the relation is at most the two carriers' weights outside their
  boxes;
* ★★ `one_sub_sum_arenaObs_torusArcBox_flatPacket_le` — along its uncoupled orbit the flat
  packet of UD-222 has weight at most `flatTailD` outside the box about `(2π/L) v_i s`;
* ★★★ `torus_gate_reading` — **the reading.** A flat messenger packet on the torus and a
  second carrier that keeps all but `ε_c` of its weight in the box about `y`: if the
  messenger's predicted angle is more than `w i + 2δ i` from `y i` on some axis at every
  flow time up to `t_a`, and within `w i − 2δ i` on every axis on `[t_b, t_c]`, the pointer
  coupled to the gate "not near" has, at every flow time of `[t_b, t_c]`, a tick count `N`
  with `|2π N − R t_a| ≤ 2π (6|z| (t_b − t_a) + 7/2)`;
* ★★★ `torus_aimed_reading` — the same for a messenger aimed at the second carrier:
  `y i = (2π/L) v_i T` on every axis, with the conditions as inequalities on the times.

## Exact scope

* **One messenger and one second carrier; one pointer read.** This is one observer's reading
  of one arrival. The `d + 1` observers of S1, their run on one arena, and the position
  from the `d + 1` counts (`trilateration_stable`) are not in this module.
* **The second carrier is not exhibited.** Its swing (`hclock`) and its weight outside the
  box about `y` (`hbox`) are hypotheses, on any carrier with a site map to the torus. A
  clock packet at rest on the torus that meets them is owed: `CV/DiracClockPacketD.lean`
  has the coherence of such a packet and not its normalisation, its place or its swing.
* **No values.** The smallness conditions and the bands `h₁` to `h₄` are hypotheses, and
  no parameters are shown to meet them together.
* **The messenger starts at the origin, has rest energy `μ > 0`, and is aimed by
  hypothesis.** That the group velocity points at the second carrier is the condition
  `y i = (2π/L) v_i T`; no momentum is chosen to make it so. The lattice's direction term
  (UD-207) is inside `groupVelD` and is not bounded here.
* **The reading is of `t_a`, not of `T`.** `t_a` is the last flow time at which the boxes
  are still apart on one axis; it is before `T` by at least `(w i + 2δ i)/|c_i|` on that
  axis. The count is not shown to be a distance.
* **The window closes.** Nothing turns the messenger, so it passes the second carrier and
  the gate reopens; the count is the reading only inside `[t_b, t_c]` (UA-18 (e)).
* **The fibres where both profiles vanish, from a product ray** (UA-18 (b)), a null set of
  each. All times are flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444, #296,
#297, #298; `specs/unified-record-spacetime-plan.md` (UA-18, UO-17, UO-29, UD-148, UD-217, UD-222,
UD-234, UD-313); `specs/unified-m7-feasibility.md` (§3, §5 S1, §6 item 2);
`RecordLayer/UnifiedGatedReading.lean` (#394: `coincFlow_gated_reading`,
`arenaObs_coincProj_prodRay_le_of_disjoint`); `RecordLayer/UnifiedGateRegions.lean` (#395:
`ringNear`, `ringArc`, `ringNear_of_mem_ringArc`, `not_ringNear_of_mem_ringArc`);
`RecordLayer/UnifiedWallHistories.lean` (`coincProj_not_not`);
`RecordLayer/TorusArrival.lean` (`flatTailD`, `torusDetector_arrival_flatPacket`);
`RecordLayer/TorusDetector.lean` (`arenaObs_siteSetProj_packetD`);
`CV/DiracPacketArcD.lean` (`arcBoxD`, `movedBoxD`); `CV/DiracPacketWindowD.lean`
(`regionWeightD_flatPacket_compl_movedBoxD_le_window`); `RecordLayer/RadarTrilateration.lean`
(`trilateration_stable`, the theorem the counts are to feed).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### An angle that moves at a constant rate -/

/-- An angle that moves at the rate `c` is within `a` of `c T` while `|c| |s − T| ≤ a`. -/
theorem cos_le_cos_aimed {c s T a : ℝ} (ha : a ≤ Real.pi) (h : |c| * |s - T| ≤ a) :
    Real.cos a ≤ Real.cos (c * s - c * T) := by
  have e : Real.cos (c * s - c * T) = Real.cos (|c| * |s - T|) := by
    rw [← mul_sub, ← abs_mul, Real.cos_abs]
  rw [e]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ha h

/-- An angle that moves at the rate `c` is more than `a` from `c T` while
`a < |c| |s − T| < 2π − a`. -/
theorem cos_aimed_lt_cos {c s T a : ℝ} (ha : 0 ≤ a) (h1 : a < |c| * |s - T|)
    (h2 : |c| * |s - T| < 2 * Real.pi - a) : Real.cos (c * s - c * T) < Real.cos a := by
  have e : Real.cos (c * s - c * T) = Real.cos (|c| * |s - T|) := by
    rw [← mul_sub, ← abs_mul, Real.cos_abs]
  rw [e]
  rcases le_or_gt (|c| * |s - T|) Real.pi with hπ | hπ
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi ha hπ h1
  · rw [← Real.cos_two_pi_sub (|c| * |s - T|)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi ha (by linarith) (by linarith)

/-! ### Near on every axis -/

section Torus

variable {ι : Type*} [Fintype ι] (L : ℕ)

/-- **Two sites of the torus within the angle `w i` of each other on every axis `i`.** -/
def torusNear (w : ι → ℝ) (x y : ι → ZMod L) : Prop := ∀ i, ringNear L (w i) (x i) (y i)

noncomputable instance torusNear.instDecidableRel (w : ι → ℝ) :
    DecidableRel (torusNear L w) := fun _ _ => Classical.propDecidable _

variable [NeZero L] [DecidableEq ι]

/-- **The box of arcs about the angles `x i`, of half-angles `δ i`.** -/
noncomputable def torusArcBox (x δ : ι → ℝ) : Finset (ι → ZMod L) :=
  Fintype.piFinset fun i => ringArc L (x i) (δ i)

variable {L}

theorem mem_torusArcBox {x δ : ι → ℝ} {k : ι → ZMod L} :
    k ∈ torusArcBox L x δ ↔ ∀ i, k i ∈ ringArc L (x i) (δ i) := by
  rw [torusArcBox, Fintype.mem_piFinset]

/-- The box of arcs in angles is the box of arcs of `CV/DiracPacketArcD.lean` about the
directions `e^{i x_i}` with sides `cos δ_i`. -/
theorem torusArcBox_eq_arcBoxD (x δ : ι → ℝ) :
    torusArcBox L x δ
      = arcBoxD (fun i => Complex.exp (Complex.I * (x i : ℂ))) (fun i => Real.cos (δ i)) := by
  ext k
  rw [mem_torusArcBox, mem_arcBoxD]
  refine forall_congr' fun i => ?_
  rw [mem_ringArc, re_star_exp_mul_toCircle]

/-- ★ **The box that moves with a packet started at the origin** is the box of arcs about
the angles `(2π/L) v_i(k₀) s`. -/
theorem movedBoxD_one_eq (J μ : ℝ) (k₀ δ : ι → ℝ) (s : ℝ) :
    movedBoxD L J μ k₀ (fun _ => 1) (fun i => Real.cos (δ i)) s
      = torusArcBox L (fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s) δ := by
  rw [torusArcBox_eq_arcBoxD, movedBoxD]
  congr 1
  funext i
  rw [movedDirD, mul_one]
  simp only [Complex.ofReal_mul]

/-- ★★ **Boxes near on every axis hold only related pairs.** -/
theorem torusNear_of_mem_torusArcBox {w δ x y : ι → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i ≤ Real.pi)
    (hxy : ∀ i, Real.cos (w i - 2 * δ i) ≤ Real.cos (x i - y i)) {k k' : ι → ZMod L}
    (hk : k ∈ torusArcBox L x δ) (hk' : k' ∈ torusArcBox L y δ) : torusNear L w k k' :=
  fun i => ringNear_of_mem_ringArc (hδ i) (hw i) (hwπ i) (hxy i) (mem_torusArcBox.1 hk i)
    (mem_torusArcBox.1 hk' i)

/-- ★★ **Boxes apart on one axis hold no related pair.** -/
theorem not_torusNear_of_mem_torusArcBox {w δ x y : ι → ℝ} {i : ι} (hδ : 0 ≤ δ i)
    (hw : 0 ≤ w i) (hwπ : w i + 2 * δ i ≤ Real.pi)
    (hxy : Real.cos (x i - y i) < Real.cos (w i + 2 * δ i)) {k k' : ι → ZMod L}
    (hk : k ∈ torusArcBox L x δ) (hk' : k' ∈ torusArcBox L y δ) : ¬ torusNear L w k k' :=
  fun h => not_ringNear_of_mem_ringArc hδ hw hwπ hxy (mem_torusArcBox.1 hk i)
    (mem_torusArcBox.1 hk' i) (h i)

end Torus

/-! ### The gate from boxes, for any two rays -/

/-- The occupancies of the sites of a finite set add up to the occupancy of the set. -/
theorem sum_arenaObs_siteSel_eq_siteSetProj {n V : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq V] (σ : n → V) (A : Finset V) [DecidablePred (· ∈ (A : Set V))]
    (p : GenArena n) :
    ∑ s ∈ A, arenaObs (siteSel σ s) p = arenaObs (siteSetProj σ (A : Set V)) p := by
  rw [arenaObs_siteSetProj]
  simp only [arenaObs_siteSel]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq A (σ i) fun _ => momentMap p i]
  by_cases hi : σ i ∈ A <;> simp [hi]

section Gate

variable {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L] (τ : κ → ι → ZMod L)

/-- ★★ **Near boxes: little weight outside the relation.** -/
theorem torusGate_not_le {w δ x y : ι → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hw : ∀ i, 2 * δ i ≤ w i)
    (hwπ : ∀ i, w i ≤ Real.pi)
    (hxy : ∀ i, Real.cos (w i - 2 * δ i) ≤ Real.cos (x i - y i))
    (p : GenArena ((ι → ZMod L) × S)) (q : GenArena κ) :
    arenaObs (coincProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
        fun k k' => ¬ torusNear L w k k') (prodRay p q)
      ≤ (1 - ∑ k ∈ torusArcBox L x δ,
            arenaObs (siteSel (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) k) p)
        + (1 - ∑ k ∈ torusArcBox L y δ, arenaObs (siteSel τ k) q) :=
  arenaObs_coincProj_prodRay_le_of_disjoint _ _ _ _ _
    (fun _ hk _ hk' hn => hn (torusNear_of_mem_torusArcBox hδ hw hwπ hxy hk hk')) p q

/-- ★★ **Boxes apart on one axis: little weight inside the relation.** -/
theorem torusGate_le {w δ x y : ι → ℝ} {i : ι} (hδ : 0 ≤ δ i) (hw : 0 ≤ w i)
    (hwπ : w i + 2 * δ i ≤ Real.pi)
    (hxy : Real.cos (x i - y i) < Real.cos (w i + 2 * δ i))
    (p : GenArena ((ι → ZMod L) × S)) (q : GenArena κ) :
    arenaObs (coincProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ (torusNear L w))
        (prodRay p q)
      ≤ (1 - ∑ k ∈ torusArcBox L x δ,
            arenaObs (siteSel (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) k) p)
        + (1 - ∑ k ∈ torusArcBox L y δ, arenaObs (siteSel τ k) q) :=
  arenaObs_coincProj_prodRay_le_of_disjoint _ _ _ _ _
    (fun _ hk _ hk' => not_torusNear_of_mem_torusArcBox hδ hw hwπ hxy hk hk') p q

end Gate

/-! ### The messenger stays in the box about its predicted angles -/

section Messenger

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★★ **The flat packet's weight outside the box about its predicted angles**, along its
uncoupled orbit: at the flow time `s ≥ 0` it is at most `flatTailD` at `s`. -/
theorem one_sub_sum_arenaObs_torusArcBox_flatPacket_le (h : IsCliffordFamily α β)
    {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ)
    (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ)
    {wk : ι → ℝ} (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j) {δ : ι → ℝ}
    (hγ : ∀ i, Real.cos (δ i) < 1)
    (hp : (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
      (unitAmpD L J μ (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) :
    1 - ∑ k ∈ torusArcBox L (fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s) δ,
        arenaObs (siteSel (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) k)
          (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
            (Projectivization.mk ℂ _ hp))
      ≤ flatTailD L J μ Nw wk (fun i => Real.cos (δ i)) s := by
  classical
  obtain ⟨-, hD⟩ := noWrapD_distinctD_of_box (L := L) (W := boxWindowD lo Nw) (lo := lo)
    (fun m hm j => by
      have a := (Fintype.mem_piFinset.1 hm) j
      have b := hNL j
      simp only [Finset.mem_Ico] at a
      omega)
  have hnorm : ∀ u : ℝ, (chainInnerD
      (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw) (unitAmpD L J μ (flatAmpD lo Nw)) u)
      (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw) (unitAmpD L J μ (flatAmpD lo Nw)) u)).re
        = 1 := fun u => by
    rw [chainInnerD_packetD_unitAmpD h he hn hμ hD, sum_flatAmpD_sq lo hN, Complex.ofReal_re]
  have hh := regionWeightD_flatPacket_compl_movedBoxD_le_window (L := L) (J := J) h he hn hμ
    lo hN hNL k₀ hwk0 hwk s hγ
  rw [abs_of_nonneg hs, movedBoxD_one_eq] at hh
  have hsplit := regionWeightD_add_compl (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
    (unitAmpD L J μ (flatAmpD lo Nw)) s)
    (torusArcBox L (fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s) δ)
  rw [hnorm s] at hsplit
  rw [sum_arenaObs_siteSel_eq_siteSetProj,
    arenaObs_siteSetProj_packetD h J μ e₀ _ _ hp _ s, hnorm 0, div_one, flatTailD]
  linarith

end Messenger

/-! ### The reading -/

section Reading

variable {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} {a b : ℕ}
  (e₁ : (ι → ZMod L) × S ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f g : ℝ → ℝ}
  (τ : κ → ι → ZMod L) {C₀ : Matrix κ κ ℂ}
  {G₁ : Matrix (((ι → ZMod L) × S) × κ) (((ι → ZMod L) × S) × κ) ℂ} {Y : Matrix κ κ ℂ}

/-- ★★★ **A messenger that arrives at an angle is read as a count.** For the flat packet of
the lattice Dirac field with `μ > 0` on the torus, started at the origin, and a second
carrier with sites on the torus, on a fibre where both profiles vanish, with the last
pointer coupled to the gate "not within `w i` on every axis" times `Y`. Suppose the second
carrier keeps all but `ε_c` of its weight in the box about the angles `y i` up to `t_c`;
the messenger's predicted angle `(2π/L) v_i s` is more than `w i + 2δ i` from `y i` on some
axis at every flow time up to `t_a`, and within `w i − 2δ i` of it on every axis on
`[t_b, t_c]`; and the second carrier's own reading of `Y` swings as `A (1 − cos R t)` within
`δ₀` up to `t_a`. Then at every flow time of `[t_b, t_c]` the pointer has a tick count `N`
with `|2π N − R t_a| ≤ 2π (6|z| (t_b − t_a) + 7/2)`. -/
theorem torus_gate_reading (h : IsCliffordFamily α β) {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀)
    (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian) (hYh : Y.IsHermitian) (hYs : ∀ i j, τ i ≠ τ j → Y i j = 0)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j)
    (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ) {wk : ι → ℝ} (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j)
    (hp : (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
      (unitAmpD L J μ (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    (q : GenArena κ) {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    {w δ y : ι → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hγ : ∀ i, Real.cos (δ i) < 1)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi)
    {R A δ₀ ε εc ta tb tc : ℝ} (hR : 0 < R) (hA' : 0 < A) (hδ₀ : 0 ≤ δ₀) (hε0 : 0 ≤ ε)
    (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ i)) tc + εc ≤ ε) (hta : 0 ≤ ta)
    (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hclock : ∀ t, 0 ≤ t → t ≤ ta →
      |-2 * hg.deriv_periodic.lift ψ.2
            * (∫ s in (0 : ℝ)..t, arenaObs Y (arenaKick (idxFreeU hC s) q))
          - A * (1 - Real.cos (R * t))| ≤ δ₀)
    (hbox : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L y δ, arenaObs (siteSel τ k) (arenaKick (idxFreeU hC s) q) ≤ εc)
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s - y i) < Real.cos (w i + 2 * δ i))
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i,
      Real.cos (w i - 2 * δ i) ≤ Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s - y i))
    (hsmall : 2 * |hg.deriv_periodic.lift ψ.2| * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta < rep ψ.1)
    (h₂ : rep ψ.1 + (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta) ≤ 1 / 6)
    (h₃ : 1 / 3 < rep ψ.1 + 2 * A - (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta))
    (h₄ : rep ψ.1 + 2 * A + (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta) ≤ 5 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincFlow e₁ e₂ (latticeDiracHam (L := L) α β J μ) C₀ G₁
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
              (fun k k' => ¬ torusNear L w k k') Y) hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ hp) q), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - R * ta|
            ≤ 2 * Real.pi * (6 * |hg.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hδ i, hw i]
  have hwπ' : ∀ i, w i ≤ Real.pi := fun i => by linarith [hδ i, hwπ i]
  have hγ1 : ∀ i, (fun i => Real.cos (δ i)) i < 1 := hγ
  have hmess : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s) δ,
          arenaObs (siteSel (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) k)
            (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
              (Projectivization.mk ℂ _ hp))
        ≤ flatTailD L J μ Nw wk (fun i => Real.cos (δ i)) tc := fun s hs hstc =>
    (one_sub_sum_arenaObs_torusArcBox_flatPacket_le h he hn hμ lo hN hNL k₀ hwk0 hwk hγ hp
      hs).trans (flatTailD_mono hμ Nw hwk0 hγ1 hstc)
  obtain ⟨-, Nb, -, -, -, -, -, hwin⟩ := coincFlow_gated_reading e₁ e₂
    (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ (fun k k' => ¬ torusNear L w k k')
    (latticeDiracHam_isHermitian (L := L) h J μ) hC hG₁ hYh hYs hY hf hg hc hcg
    (Projectivization.mk ℂ _ hp) q hθ hψ (ε := ε) hR hA' hδ₀ hε0 hta hab hbc hclock
    (fun s hs0 hs => by
      obtain ⟨i, hi⟩ := hapart s hs0 hs
      have h1 := torusGate_le (S := S) τ
        (x := fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s) (y := y) (hδ i) (hw0 i)
        (hwπ i) hi
        (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
          (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q)
      rw [← coincProj_not_not (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
        (torusNear L w)] at h1
      linarith [hmess s hs0 (hs.trans (hab.trans hbc)), hbox s hs0 (hs.trans (hab.trans hbc))])
    (fun s hbs hs => by
      have hs0 : 0 ≤ s := (hta.trans hab).trans hbs
      have h1 := torusGate_not_le (S := S) τ
        (x := fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s) (y := y) hδ hw hwπ'
        (hnear s hbs hs)
        (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
          (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q)
      linarith [hmess s hs0 hs, hbox s hs0 hs])
    hsmall h₁ h₂ h₃ h₄
  intro t hbt htc
  obtain ⟨N, hN', -, -, hbound⟩ := hwin t hbt htc
  exact ⟨N, hN', hbound⟩

/-- ★★★ **A messenger aimed at the second carrier.** As `torus_gate_reading`, with the
second carrier's box about the angles the messenger's box reaches at the flow time `T`,
`y i = (2π/L) v_i T`. The conditions on the angles are then inequalities on the times: on
one axis `i₀` the messenger is still more than `w + 2δ` away at `t_a` and less than
`2π − (w + 2δ)` away at the start; on every axis it is within `w − 2δ` at `t_b` and at
`t_c`. -/
theorem torus_aimed_reading (h : IsCliffordFamily α β) {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀)
    (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian) (hYh : Y.IsHermitian) (hYs : ∀ i j, τ i ≠ τ j → Y i j = 0)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j)
    (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ) {wk : ι → ℝ} (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j)
    (hp : (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
      (unitAmpD L J μ (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    (q : GenArena κ) {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    {w δ : ι → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hγ : ∀ i, Real.cos (δ i) < 1)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi)
    {R A δ₀ ε εc ta tb tc T : ℝ} (hR : 0 < R) (hA' : 0 < A) (hδ₀ : 0 ≤ δ₀) (hε0 : 0 ≤ ε)
    (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ i)) tc + εc ≤ ε) (hta : 0 ≤ ta)
    (hab : ta ≤ tb) (hbT : tb ≤ T) (hTc : T ≤ tc)
    (hclock : ∀ t, 0 ≤ t → t ≤ ta →
      |-2 * hg.deriv_periodic.lift ψ.2
            * (∫ s in (0 : ℝ)..t, arenaObs Y (arenaKick (idxFreeU hC s) q))
          - A * (1 - Real.cos (R * t))| ≤ δ₀)
    (hbox : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * T) δ,
          arenaObs (siteSel τ k) (arenaKick (idxFreeU hC s) q) ≤ εc)
    {i₀ : ι}
    (hfar : w i₀ + 2 * δ i₀ < |2 * Real.pi / L * groupVelD J μ k₀ i₀| * (T - ta))
    (hwrap : |2 * Real.pi / L * groupVelD J μ k₀ i₀| * T
      < 2 * Real.pi - (w i₀ + 2 * δ i₀))
    (hin : ∀ i, |2 * Real.pi / L * groupVelD J μ k₀ i| * (T - tb) ≤ w i - 2 * δ i)
    (hout : ∀ i, |2 * Real.pi / L * groupVelD J μ k₀ i| * (tc - T) ≤ w i - 2 * δ i)
    (hsmall : 2 * |hg.deriv_periodic.lift ψ.2| * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta < rep ψ.1)
    (h₂ : rep ψ.1 + (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta) ≤ 1 / 6)
    (h₃ : 1 / 3 < rep ψ.1 + 2 * A - (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta))
    (h₄ : rep ψ.1 + 2 * A + (δ₀ + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta) ≤ 5 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincFlow e₁ e₂ (latticeDiracHam (L := L) α β J μ) C₀ G₁
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
              (fun k k' => ¬ torusNear L w k k') Y) hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ hp) q), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - R * ta|
            ≤ 2 * Real.pi * (6 * |hg.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hδ i, hw i]
  refine torus_gate_reading e₁ e₂ τ h he hn hμ hC hG₁ hYh hYs hY hf hg hc hcg lo hN hNL k₀
    hwk0 hwk hp q hθ hψ hδ hγ hw hwπ hR hA' hδ₀ hε0 hε hta hab (hbT.trans hTc) hclock hbox
    (fun s hs0 hs => ⟨i₀, ?_⟩) (fun s hbs hs i => ?_) hsmall h₁ h₂ h₃ h₄
  · have hc0 : 0 ≤ |2 * Real.pi / L * groupVelD J μ k₀ i₀| := abs_nonneg _
    have hsT : s ≤ T := hs.trans (hab.trans hbT)
    have habs : |s - T| = T - s := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have m1 : |2 * Real.pi / L * groupVelD J μ k₀ i₀| * (T - ta)
        ≤ |2 * Real.pi / L * groupVelD J μ k₀ i₀| * (T - s) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    have m2 : |2 * Real.pi / L * groupVelD J μ k₀ i₀| * (T - s)
        ≤ |2 * Real.pi / L * groupVelD J μ k₀ i₀| * T :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    exact cos_aimed_lt_cos (by linarith [hδ i₀, hw0 i₀]) (by rw [habs]; linarith)
      (by rw [habs]; linarith)
  · have hc0 : 0 ≤ |2 * Real.pi / L * groupVelD J μ k₀ i| := abs_nonneg _
    refine cos_le_cos_aimed (by linarith [hδ i, hwπ i]) ?_
    rcases le_total s T with hsT | hsT
    · rw [abs_sub_comm, abs_of_nonneg (show (0 : ℝ) ≤ T - s by linarith)]
      exact (mul_le_mul_of_nonneg_left (show T - s ≤ T - tb by linarith) hc0).trans (hin i)
    · rw [abs_of_nonneg (show (0 : ℝ) ≤ s - T by linarith)]
      exact (mul_le_mul_of_nonneg_left (show s - T ≤ tc - T by linarith) hc0).trans (hout i)

end Reading

end CSD.RecordLayer

end
