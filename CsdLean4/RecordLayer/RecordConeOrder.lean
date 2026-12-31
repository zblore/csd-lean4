/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.WeightedTransfer
public import CsdLean4.RecordLayer.TorusRoundCone
public import CsdLean4.RecordLayer.ProperTimeSeparation
public import CsdLean4.RecordLayer.OperationalInfluence
public import CsdLean4.RecordLayer.UnifiedCausalOrder

/-!
# The order of the cone, and what a reading on the torus can depend on

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP4 and SP6; BACKLOG #448 (the review's
finding 11, "no relation of causal order between records is proved") and #446 (owed: the
record order joined to the cone). `specs/operational-spacetime-architecture.md` §11.6,
§11.8 heading 2. No new assumption.

The corpus had three things apart. An order between recorded events taken from the flow
(`RecordLayer/RecordEventDependence.lean`, `HeldBy`; no places in it). A bound on how fast the
family's carrier spreads (`RecordLayer/TorusRoundCone.lean`; amplitudes, no events). The cone
theorem of #446, which turns a time separation on a cone of displacements into a Lorentzian
form (`RecordLayer/HyperbolicNorm.lean`, `RecordLayer/ProperTimeSeparation.lean`; no
dynamics). This module joins them for the lattice Dirac field on the torus.

## The order

* `ConeBefore e₁ e₂` — on events `(t, x)` of `ℝ × E`: the displacement `e₂ − e₁` is in the
  closed future cone `‖x‖ ≤ t` of `ProperTimeSeparation.lean`;
* ★★ `isPartialOrder_coneBefore` — **it is a partial order**;
* ★★ `properTime_add_le_of_coneBefore` — along `e₁ ⪯ e₂ ⪯ e₃` the proper times add to at most
  the proper time of the whole. So the order's cone is the cone on which
  `properTime_lorentzian` gives the Minkowski form.

## What a reading can depend on

`siteDist L c x` is the Euclidean length of the shortest displacement from the site `c` to
the site `x` on the torus; `dispVec L c x` is the vector of its lengths along the axes, with
`‖dispVec L c x‖ = siteDist L c x` (`norm_dispVec`).

* ★★ `norm_commutator_torus_dir_le` — the commutator bound of `WeightedTransfer.lean` with
  the weight along any direction `n` from any site `c`, at the rate `2|J| sinh λ`;
* ★★ `abs_arenaObs_kick_sub_torus_dir_le` — the same for a kick;
* ★★★ `abs_arenaObs_kick_sub_torus_le` — **the response of a reading to a kick, round.** A
  kick `W` that is the identity off sites within `ρ` of `c` is applied; an observable `D` on
  the site `x` is read a flow time `u ≥ 0` later. For every `λ ≥ 0` the reading moves by at
  most `4 ‖D‖ exp(−λ (siteDist c x − ρ) + 2|J| sinh(λ) u)`;
* ★★★ `abs_arenaObs_kick_sub_outside_cone` — **outside the cone by a margin `m`**, that is
  `v_λ u + ρ + m ≤ siteDist c x` with `v_λ = 2|J| sinh λ / λ`, the reading moves by at most
  `4 ‖D‖ e^{−λ m}`;
* ★★★ `mem_futureCone_of_response` — **the join.** If the reading moves by more than
  `4 ‖D‖ e^{−λ m}`, then the displacement `(v_λ u + ρ + m, dispVec c x)` is in the future
  cone: the kick is before the reading in the cone's order, in the units in which the speed
  `v_λ` is `1` and with the cone opened by `ρ + m`;
* `kickDisp`, ★★★ `le_detectTime_torus_kick` — **a pointer.** A displacement
  `κ ∫₀ᵗ ⟨D⟩`, which is what a pointer coupled to `D` shows on the fibre where the carrier's
  energy is the free one, differs between the kicked and the unkicked run by less than a
  resolution `r` at every time before `t₀`, when `(t₀, x)` is outside the cone by `m` and
  `|κ| · 4 ‖D‖ e^{−λ m} · t₀ < r`. So the earliest time at which the pointer tells the two
  runs apart at that resolution is at least `t₀`.

## Exact scope

* **A bound with a tail, not an exclusion.** Nothing vanishes outside the cone. The reading
  may move by `4 ‖D‖ e^{−λ m}`; the margin `m` and the speed `v_λ > 2|J|` are the price, and
  `v_λ → 2|J|` as `λ → 0` while the tail `e^{−λ m}` then needs a larger `m`.
* **One half of an order.** What is proved: a dependence above the tail implies the cone's
  order. Not proved: that events in the cone's order do depend on one another. That is
  arrival, shown in the corpus for particular preparations only
  (`RecordLayer/UnifiedCausalArrival.lean`, `RecordLayer/TwoSpeciesOneArena.lean`).
* **The intervention is a kick on the carrier.** It is a unitary on the carrier's sites near
  `c`, applied at one flow time. It is not another apparatus's record. The relation `HeldBy`
  between two recorded events is not placed on the torus here.
* **A pointer's displacement at a resolution, not a count.** `le_detectTime_torus_kick` is
  sense 3 of `RecordLayer/OperationalInfluence.lean` (`Displaced`). A record that crosses a
  band `a < b` is displaced by `b − a` (`Crossed.displaced` there); no count of a tick
  readout is treated here. The displacement is `κ ∫ ⟨D⟩` along the free flow: the fibre
  where the pointer does not act back.
* **The order of the two flow times is supplied.** `u ≥ 0` is the flow parameter's order
  (UA-7). The cone's order adds the places to it; it does not derive it.
* **The torus, one carrier, the lattice Dirac energy of any Clifford family.** The hop `J`
  is supplied and so is the Lorentzian shape of the energy. Distances are the lattice's.
  The displacement vector is the shortest one and has nonnegative entries; the events of
  the torus do not form a vector space, and `ConeBefore` is stated on `ℝ × E`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #446;
`specs/operational-spacetime-architecture.md` (§11.6, §11.8, §11.9);
`specs/unified-record-spacetime-plan.md` (UA-7, UD-408, UD-503, UD-544);
`RecordLayer/WeightedTransfer.lean` (`norm_commutator_weighted_le`);
`RecordLayer/TorusRoundCone.lean` (`norm_weighted_torus_propagator_le_sqrt`, `coordWeight`);
`RecordLayer/ProperTimeSeparation.lean` (`futureCone`, `isEventSeparation_properTime`,
`properTime_lorentzian`); `RecordLayer/OperationalInfluence.lean` (`detectTime`,
`le_detectTime`); `RecordLayer/GraphCone.lean` (`abs_arenaObs_flow_kick_sub_graph_le`);
`RecordLayer/RecordEventDependence.lean` (`HeldBy`); `CV/RecordCausalOrder.lean`
(`CausalPrecedes`, the order of an assumed graph).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

/-! ### The order of the cone -/

section Order

variable {E : Type*} [NormedAddCommGroup E]

/-- **Before, in the cone's order.** The displacement from `e₁` to `e₂` is in the closed
future cone: `‖x₂ − x₁‖ ≤ t₂ − t₁`. -/
def ConeBefore (e₁ e₂ : ℝ × E) : Prop := e₂ - e₁ ∈ futureCone

theorem coneBefore_iff {e₁ e₂ : ℝ × E} :
    ConeBefore e₁ e₂ ↔ ‖e₂.2 - e₁.2‖ ≤ e₂.1 - e₁.1 := by
  rw [ConeBefore, mem_futureCone, Prod.snd_sub, Prod.fst_sub]

theorem coneBefore_refl (e : ℝ × E) : ConeBefore e e := by
  rw [coneBefore_iff]
  simp

theorem coneBefore_trans {e₁ e₂ e₃ : ℝ × E} (h₁ : ConeBefore e₁ e₂) (h₂ : ConeBefore e₂ e₃) :
    ConeBefore e₁ e₃ := by
  have h := add_mem_futureCone h₂ h₁
  rwa [sub_add_sub_cancel] at h

theorem coneBefore_antisymm {e₁ e₂ : ℝ × E} (h₁ : ConeBefore e₁ e₂) (h₂ : ConeBefore e₂ e₁) :
    e₁ = e₂ := by
  rw [coneBefore_iff] at h₁ h₂
  have n1 := norm_nonneg (e₂.2 - e₁.2)
  have n2 := norm_nonneg (e₁.2 - e₂.2)
  have ht : e₁.1 = e₂.1 := by linarith
  have hx : e₂.2 - e₁.2 = 0 := norm_le_zero_iff.1 (by linarith)
  exact Prod.ext ht (sub_eq_zero.1 hx).symm

/-- ★★ **The cone's order is a partial order.** -/
theorem isPartialOrder_coneBefore : IsPartialOrder (ℝ × E) ConeBefore where
  refl := coneBefore_refl
  trans := fun _ _ _ h₁ h₂ => coneBefore_trans h₁ h₂
  antisymm := fun _ _ h₁ h₂ => coneBefore_antisymm h₁ h₂

end Order

/-- ★★ **Along the order the proper times add to at most the proper time of the whole.** The
reverse triangle inequality of `isEventSeparation_properTime`, on three events in the cone's
order. -/
theorem properTime_add_le_of_coneBefore {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e₁ e₂ e₃ : ℝ × E} (h₁ : ConeBefore e₁ e₂)
    (h₂ : ConeBefore e₂ e₃) :
    properTime (e₂ - e₁) + properTime (e₃ - e₂) ≤ properTime (e₃ - e₁) :=
  (isEventSeparation_properTime (E := E)).add_le h₁ h₂

/-! ### Weights and distances from any site of the torus -/

/-- The weight along the direction `n`, measured from the site `c`. -/
def coordWeightAt {ι : Type*} [Fintype ι] (L : ℕ) (n : ι → ℝ) (c x : ι → ZMod L) : ℝ :=
  coordWeight L n (x - c)

theorem axisLip_coordWeightAt {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L]
    {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i) (c : ι → ZMod L) : AxisLip (coordWeightAt L n c) n := by
  intro i x
  have e : x + Pi.single i 1 - c = x - c + Pi.single i 1 := add_sub_right_comm _ _ _
  simp only [coordWeightAt]
  rw [e]
  exact axisLip_coordWeight hn i (x - c)

theorem axisSep_coordWeightAt {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} (n : ι → ℝ)
    (c : ι → ZMod L) : AxisSep (coordWeightAt L n c) := by
  intro i j hij s s' x
  have h := axisSep_coordWeight (L := L) n i j hij s s' (x - c)
  have e1 : x + stepV j s' - c = x - c + stepV j s' := add_sub_right_comm _ _ _
  have e2 : x + stepV j s' + stepV i s - c = x - c + stepV j s' + stepV i s := by
    rw [add_sub_right_comm, e1]
  have e3 : x + stepV i s - c = x - c + stepV i s := add_sub_right_comm _ _ _
  simp only [coordWeightAt]
  rw [e2, e1, e3]
  exact h

/-- `√(Σ_i sinh²(λ n_i)) ≤ sinh λ` for a direction with `n_i ≥ 0` and `Σ_i n_i² ≤ 1`. -/
theorem sqrt_sum_sinh_sq_le {ι : Type*} [Fintype ι] {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i)
    (hn1 : ∑ i, n i ^ 2 ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    Real.sqrt (∑ i, Real.sinh (lam * n i) ^ 2) ≤ Real.sinh lam := by
  have hs0 : 0 ≤ Real.sinh lam := Real.sinh_nonneg_iff.2 hlam
  have hn1' : ∀ i, n i ≤ 1 := fun i => by
    have h1 : n i ^ 2 ≤ ∑ j, n j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (n j)) (Finset.mem_univ i)
    nlinarith [hn i]
  refine Real.sqrt_le_iff.2 ⟨hs0, ?_⟩
  calc ∑ i, Real.sinh (lam * n i) ^ 2 ≤ ∑ i, (n i * Real.sinh lam) ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          have h1 := sinh_mul_le (hn i) (hn1' i) hlam
          rw [mul_comm] at h1
          exact pow_le_pow_left₀
            (Real.sinh_nonneg_iff.2 (mul_nonneg hlam (hn i))) h1 2
    _ = Real.sinh lam ^ 2 * ∑ i, n i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ Real.sinh lam ^ 2 := by nlinarith [sq_nonneg (Real.sinh lam)]

theorem ringDist0_nonneg (L : ℕ) [NeZero L] (j : ZMod L) : 0 ≤ ringDist0 L j := by
  unfold ringDist0
  exact le_min (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast (ZMod.val_lt j).le))

/-- **The distance between two sites of the torus**: the Euclidean length of the shortest
displacement, `√(Σ_i dist(x_i − c_i)²)`. -/
def siteDist {ι : Type*} [Fintype ι] (L : ℕ) (c x : ι → ZMod L) : ℝ :=
  Real.sqrt (∑ i, ringDist0 L ((x - c) i) ^ 2)

theorem siteDist_nonneg {ι : Type*} [Fintype ι] (L : ℕ) (c x : ι → ZMod L) :
    0 ≤ siteDist L c x :=
  Real.sqrt_nonneg _

theorem siteDist_sq {ι : Type*} [Fintype ι] (L : ℕ) (c x : ι → ZMod L) :
    siteDist L c x ^ 2 = ∑ i, ringDist0 L ((x - c) i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The weight along any direction of length at most `1` is at most the distance. -/
theorem coordWeightAt_le_siteDist {ι : Type*} [Fintype ι] {L : ℕ} {n : ι → ℝ}
    (hn1 : ∑ i, n i ^ 2 ≤ 1) (c y : ι → ZMod L) :
    coordWeightAt L n c y ≤ siteDist L c y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ n
    (fun i => ringDist0 L ((y - c) i))
  have h0 : 0 ≤ ∑ i, ringDist0 L ((y - c) i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 := mul_le_mul_of_nonneg_right hn1 h0
  rw [one_mul] at h2
  have hsq : (coordWeightAt L n c y) ^ 2 ≤ ∑ i, ringDist0 L ((y - c) i) ^ 2 := by
    show (∑ l, n l * ringDist0 L ((y - c) l)) ^ 2 ≤ _
    exact hcs.trans h2
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

/-- Some direction attains the distance. -/
theorem exists_dir_coordWeightAt_eq {ι : Type*} [Fintype ι] {L : ℕ} [NeZero L]
    (c x : ι → ZMod L) :
    ∃ n : ι → ℝ, (∀ i, 0 ≤ n i) ∧ ∑ i, n i ^ 2 ≤ 1
      ∧ coordWeightAt L n c x = siteDist L c x := by
  by_cases hz : siteDist L c x = 0
  · refine ⟨fun _ => 0, fun _ => le_rfl, by simp, ?_⟩
    rw [hz]
    show ∑ l, (0 : ℝ) * ringDist0 L ((x - c) l) = 0
    simp
  · refine ⟨fun i => ringDist0 L ((x - c) i) / siteDist L c x,
      fun i => div_nonneg (ringDist0_nonneg L _) (siteDist_nonneg L c x), ?_, ?_⟩
    · have e : ∑ i, (ringDist0 L ((x - c) i) / siteDist L c x) ^ 2
          = (∑ i, ringDist0 L ((x - c) i) ^ 2) / siteDist L c x ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by rw [div_pow]
      rw [e, ← siteDist_sq, div_self (pow_ne_zero 2 hz)]
    · show ∑ l, ringDist0 L ((x - c) l) / siteDist L c x * ringDist0 L ((x - c) l)
        = siteDist L c x
      have e : ∑ l, ringDist0 L ((x - c) l) / siteDist L c x * ringDist0 L ((x - c) l)
          = (∑ l, ringDist0 L ((x - c) l) ^ 2) / siteDist L c x := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, ← siteDist_sq, pow_two, mul_div_assoc, div_self hz, mul_one]

/-- The shortest displacement from `c` to `x`, as a vector of its lengths along the axes. -/
def dispVec {ι : Type*} (L : ℕ) (c x : ι → ZMod L) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => ringDist0 L ((x - c) i)

theorem norm_dispVec {ι : Type*} [Fintype ι] (L : ℕ) (c x : ι → ZMod L) :
    ‖dispVec L c x‖ = siteDist L c x := by
  rw [EuclideanSpace.norm_eq, siteDist]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show ‖ringDist0 L ((x - c) i)‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs]

/-! ### The response of a reading to a kick -/

section Torus

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★★ **The commutator bound along any direction from any site**, at the rate
`2|J| sinh λ`. `D` sits where the weight from `c` along `n` is at least `r_X`, `B` where it
is at most `r_Y`. -/
theorem norm_commutator_torus_dir_le (h : IsCliffordFamily α β) (J μ : ℝ) {n : ι → ℝ}
    (hn : ∀ i, 0 ≤ n i) (hn1 : ∑ i, n i ^ 2 ≤ 1) (c : ι → ZMod L)
    {X Y : Set (ι → ZMod L)} {D B : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ}
    (hD : SiteSuppG Prod.fst X D) (hB : SiteSuppG Prod.fst Y B) {lam rX rY : ℝ}
    (hlam : 0 ≤ lam) (hX : ∀ x ∈ X, rX ≤ coordWeightAt L n c x)
    (hY : ∀ y ∈ Y, coordWeightAt L n c y ≤ rY) {u : ℝ} (hu : 0 ≤ u) :
    ‖heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) u D * B
        - B * heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) u D‖
      ≤ 2 * ‖D‖ * ‖B‖ * Real.exp (-lam * (rX - rY))
        * Real.exp (2 * |J| * Real.sinh lam * u) := by
  have hS' : ((-Complex.I) • latticeDiracHam (L := L) α β J μ)ᴴ
      = -((-Complex.I) • latticeDiracHam (L := L) α β J μ) := by
    rw [Matrix.conjTranspose_smul, (latticeDiracHam_isHermitian h J μ).eq]
    simp
  have hG := (norm_weighted_torus_propagator_le_sqrt (L := L) h J μ
    (axisLip_coordWeightAt hn c) (axisSep_coordWeightAt n c) hlam hu).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_sum_sinh_sq_le hn hn1 hlam) (by positivity)) hu))
  exact norm_commutator_weighted_le hS' hD hB (coordWeightAt L n c) hlam
    (fun p hp => hX _ hp) (fun p hp => hY _ hp) u hG

/-- ★★ **The response of a reading to a kick, along a direction.** -/
theorem abs_arenaObs_kick_sub_torus_dir_le (h : IsCliffordFamily α β) (J μ : ℝ) {n : ι → ℝ}
    (hn : ∀ i, 0 ≤ n i) (hn1 : ∑ i, n i ^ 2 ≤ 1) (c : ι → ZMod L)
    {X Y : Set (ι → ZMod L)} {D : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ}
    (hD : SiteSuppG Prod.fst X D) {W : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ}
    (hW : IdOffG Prod.fst Y W.val) {lam rX rY : ℝ} (hlam : 0 ≤ lam)
    (hX : ∀ x ∈ X, rX ≤ coordWeightAt L n c x) (hY : ∀ y ∈ Y, coordWeightAt L n c y ≤ rY)
    {u : ℝ} (hu : 0 ≤ u) {U : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ}
    (hU : U.val = exp (u • ((-Complex.I) • latticeDiracHam (L := L) α β J μ)))
    (p : GenArena ((ι → ZMod L) × S)) :
    |arenaObs D (arenaKick U (arenaKick W p)) - arenaObs D (arenaKick U p)|
      ≤ 4 * ‖D‖ * Real.exp (-lam * (rX - rY) + 2 * |J| * Real.sinh lam * u) := by
  have hS' : ((-Complex.I) • latticeDiracHam (L := L) α β J μ)ᴴ
      = -((-Complex.I) • latticeDiracHam (L := L) α β J μ) := by
    rw [Matrix.conjTranspose_smul, (latticeDiracHam_isHermitian h J μ).eq]
    simp
  rw [arenaObs_kick_conj U D (arenaKick W p), arenaObs_kick_conj W _ p,
    arenaObs_kick_conj U D p, hU, star_exp_smul_mul_exp_smul hS' u D]
  refine (arenaObs_sub_le _ _ p).trans ?_
  set Z := heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) u D
  have hWW : star W.val * W.val = 1 := by
    have hmem := W.property
    rwa [Matrix.mem_unitaryGroup_iff'] at hmem
  have hdefect : star W.val * Z * W.val - Z = star W.val * (Z * W.val - W.val * Z) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
  have hc : Z * (W.val - 1) - (W.val - 1) * Z = Z * W.val - W.val * Z := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hWs : ‖star W.val‖ = 1 := by
    rw [norm_star]
    exact CStarRing.norm_of_mem_unitary W.property
  have hB2 : ‖W.val - 1‖ ≤ 2 := by
    have h1 : ‖(1 : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ)‖ = 1 :=
      CStarRing.norm_of_mem_unitary (one_mem _)
    have := norm_sub_le W.val (1 : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ)
    rw [CStarRing.norm_of_mem_unitary W.property, h1] at this
    linarith
  have hk : 0 ≤ ‖D‖ * (Real.exp (-lam * (rX - rY))
      * Real.exp (2 * |J| * Real.sinh lam * u)) := by positivity
  rw [hdefect, ← hc]
  calc ‖star W.val * (Z * (W.val - 1) - (W.val - 1) * Z)‖
      ≤ ‖star W.val‖ * ‖Z * (W.val - 1) - (W.val - 1) * Z‖ := norm_mul_le _ _
    _ = ‖Z * (W.val - 1) - (W.val - 1) * Z‖ := by rw [hWs, one_mul]
    _ ≤ 2 * ‖D‖ * ‖W.val - 1‖ * Real.exp (-lam * (rX - rY))
          * Real.exp (2 * |J| * Real.sinh lam * u) :=
        norm_commutator_torus_dir_le h J μ hn hn1 c hD hW.siteSuppG_sub_one hlam hX hY hu
    _ ≤ 4 * ‖D‖ * Real.exp (-lam * (rX - rY) + 2 * |J| * Real.sinh lam * u) := by
        rw [Real.exp_add]
        nlinarith [mul_le_mul_of_nonneg_left hB2 hk]

/-- ★★★ **The response of a reading to a kick, round.** A kick `W`, the identity off sites
within `ρ` of `c`, is applied to the carrier. An observable `D` on the site `x`, read a flow
time `u ≥ 0` later, moves by at most `4 ‖D‖ exp(−λ (siteDist c x − ρ) + 2|J| sinh(λ) u)`,
for every `λ ≥ 0`. -/
theorem abs_arenaObs_kick_sub_torus_le (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {Y : Set (ι → ZMod L)}
    {D : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ} (hD : SiteSuppG Prod.fst {x} D)
    {W : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ} (hW : IdOffG Prod.fst Y W.val)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) {u : ℝ} (hu : 0 ≤ u)
    {U : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ}
    (hU : U.val = exp (u • ((-Complex.I) • latticeDiracHam (L := L) α β J μ)))
    (p : GenArena ((ι → ZMod L) × S)) :
    |arenaObs D (arenaKick U (arenaKick W p)) - arenaObs D (arenaKick U p)|
      ≤ 4 * ‖D‖ * Real.exp (-lam * (siteDist L c x - ρ) + 2 * |J| * Real.sinh lam * u) := by
  obtain ⟨n, hn, hn1, hnx⟩ := exists_dir_coordWeightAt_eq c x
  exact abs_arenaObs_kick_sub_torus_dir_le h J μ hn hn1 c hD hW hlam
    (fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hnx.ge)
    (fun y hy => (coordWeightAt_le_siteDist hn1 c y).trans (hY y hy)) hu hU p

/-- ★★★ **Outside the cone by a margin, a reading does not depend on the kick, up to the
tail.** With the speed `v_λ = 2|J| sinh λ / λ`: if `v_λ u + ρ + m ≤ siteDist c x`, the
reading moves by at most `4 ‖D‖ e^{−λ m}`. -/
theorem abs_arenaObs_kick_sub_outside_cone (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {Y : Set (ι → ZMod L)}
    {D : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ} (hD : SiteSuppG Prod.fst {x} D)
    {W : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ} (hW : IdOffG Prod.fst Y W.val)
    {lam ρ m : ℝ} (hlam : 0 < lam) (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) {u : ℝ} (hu : 0 ≤ u)
    (hout : 2 * |J| * Real.sinh lam / lam * u + ρ + m ≤ siteDist L c x)
    {U : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ}
    (hU : U.val = exp (u • ((-Complex.I) • latticeDiracHam (L := L) α β J μ)))
    (p : GenArena ((ι → ZMod L) × S)) :
    |arenaObs D (arenaKick U (arenaKick W p)) - arenaObs D (arenaKick U p)|
      ≤ 4 * ‖D‖ * Real.exp (-lam * m) := by
  refine (abs_arenaObs_kick_sub_torus_le h J μ c x hD hW hlam.le hY hu hU p).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have e : lam * (2 * |J| * Real.sinh lam / lam * u) = 2 * |J| * Real.sinh lam * u := by
    field_simp
  have h1 := mul_le_mul_of_nonneg_left hout hlam.le
  rw [mul_add, mul_add, e] at h1
  linarith

/-- ★★★ **The join: a dependence above the tail puts the reading after the kick in the
cone's order.** If the reading moves by more than `4 ‖D‖ e^{−λ m}`, the displacement with
time part `v_λ u + ρ + m` and space part the shortest vector from `c` to `x` is in the
future cone of `ProperTimeSeparation.lean`. -/
theorem mem_futureCone_of_response (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {Y : Set (ι → ZMod L)}
    {D : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ} (hD : SiteSuppG Prod.fst {x} D)
    {W : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ} (hW : IdOffG Prod.fst Y W.val)
    {lam ρ m : ℝ} (hlam : 0 < lam) (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) {u : ℝ} (hu : 0 ≤ u)
    {U : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ}
    (hU : U.val = exp (u • ((-Complex.I) • latticeDiracHam (L := L) α β J μ)))
    (p : GenArena ((ι → ZMod L) × S))
    (hresp : 4 * ‖D‖ * Real.exp (-lam * m)
      < |arenaObs D (arenaKick U (arenaKick W p)) - arenaObs D (arenaKick U p)|) :
    ((2 * |J| * Real.sinh lam / lam * u + ρ + m, dispVec L c x) : ℝ × EuclideanSpace ℝ ι)
      ∈ futureCone := by
  refine mem_futureCone.2 ?_
  show ‖dispVec L c x‖ ≤ 2 * |J| * Real.sinh lam / lam * u + ρ + m
  rw [norm_dispVec]
  by_contra hc
  exact absurd (abs_arenaObs_kick_sub_outside_cone h J μ c x hD hW hlam hY hu
    (not_le.1 hc).le hU p) (not_le.2 hresp)

/-- The difference, between the kicked and the unkicked run, of a displacement `κ ∫₀ᵗ ⟨D⟩`
along the carrier's flow `U`. -/
def kickDisp (κ : ℝ) (D : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ)
    (U : ℝ → Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ)
    (W : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ) (p : GenArena ((ι → ZMod L) × S))
    (t : ℝ) : ℝ :=
  κ * ((∫ s in (0 : ℝ)..t, arenaObs D (arenaKick (U s) (arenaKick W p)))
    - ∫ s in (0 : ℝ)..t, arenaObs D (arenaKick (U s) p))

/-- ★★★ **A pointer does not tell the kick before the cone reaches it.** If `(t₀, x)` is
outside the cone of the kick by the margin `m` and `|κ| · 4 ‖D‖ e^{−λ m} · t₀ < r`, the
earliest time at which the displacement `κ ∫ ⟨D⟩` differs by the resolution `r` between the
two runs is at least `t₀`. -/
theorem le_detectTime_torus_kick (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {Y : Set (ι → ZMod L)}
    {D : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ} (hD : SiteSuppG Prod.fst {x} D)
    {W : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ} (hW : IdOffG Prod.fst Y W.val)
    {lam ρ m : ℝ} (hlam : 0 < lam) (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ)
    {U : ℝ → Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ} (hUc : Continuous U)
    (hU : ∀ s, (U s).val = exp (s • ((-Complex.I) • latticeDiracHam (L := L) α β J μ)))
    (p : GenArena ((ι → ZMod L) × S)) (κ : ℝ) {r t₀ : ℝ}
    (hout : 2 * |J| * Real.sinh lam / lam * t₀ + ρ + m ≤ siteDist L c x)
    (hsmall : |κ| * (4 * ‖D‖ * Real.exp (-lam * m)) * t₀ < r)
    (hne : (detectSet (kickDisp κ D U W p) r).Nonempty) :
    t₀ ≤ detectTime (kickDisp κ D U W p) r := by
  refine le_detectTime hne fun s hs hlt => ?_
  have hv : 0 ≤ 2 * |J| * Real.sinh lam / lam := by
    have := Real.sinh_nonneg_iff.2 hlam.le
    positivity
  have hint := abs_integral_sub_integral_le_of_abs_sub_le
    ((continuous_arenaObs D).comp (hUc.arenaKick continuous_const))
    ((continuous_arenaObs D).comp (hUc.arenaKick continuous_const)) hs
    (C := 4 * ‖D‖ * Real.exp (-lam * m)) fun u hu hus =>
      abs_arenaObs_kick_sub_outside_cone h J μ c x hD hW hlam hY hu
        (by
          have := mul_le_mul_of_nonneg_left (hus.trans hlt.le) hv
          linarith) (hU u) p
  have h1 := mul_le_mul_of_nonneg_left hint (abs_nonneg κ)
  have h2 : |κ| * (4 * ‖D‖ * Real.exp (-lam * m) * s)
      ≤ |κ| * (4 * ‖D‖ * Real.exp (-lam * m) * t₀) := by gcongr
  show |κ * ((∫ u in (0 : ℝ)..s, arenaObs D (arenaKick (U u) (arenaKick W p)))
    - ∫ u in (0 : ℝ)..s, arenaObs D (arenaKick (U u) p))| < r
  rw [abs_mul]
  calc |κ| * |(∫ u in (0 : ℝ)..s, arenaObs D (arenaKick (U u) (arenaKick W p)))
        - ∫ u in (0 : ℝ)..s, arenaObs D (arenaKick (U u) p)|
      ≤ |κ| * (4 * ‖D‖ * Real.exp (-lam * m) * t₀) := h1.trans h2
    _ = |κ| * (4 * ‖D‖ * Real.exp (-lam * m)) * t₀ := by ring
    _ < r := hsmall

end Torus

end CSD.RecordLayer

end
