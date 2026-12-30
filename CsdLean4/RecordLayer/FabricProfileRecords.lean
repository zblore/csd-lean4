/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.PlaceReadsLocalLaw
public import CsdLean4.RecordLayer.TwoSpeciesOneArena
public import CsdLean4.RecordLayer.ConeDiracNorm

/-!
# Two places of one fabric: a place-dependent factor on the local energy, read by records

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP5, tasks 6, 7, 11 and 12 (first item);
BACKLOG #448; `specs/operational-spacetime-architecture.md` §10. **Under UA-27** (the author,
2026-12-30): the fabric's local properties, here a factor on the local energy that depends on
the place, are supplied properties of `Σ`, as the limiting speed is.

`RecordLayer/UniformStrengthScaling.lean` (UD-475) shows that one factor on every strength is
a change of the unit of time, and records that a member with a place-dependent factor and
proved records was not built. Here it is: one lattice whose matrix is the family's messenger
matrix near the origin and `c` times it in a far region, two messengers that both obey that
one matrix, one at the origin and one at the antipode, and two identical detectors.

* `ringDist0_add_antipode`, `coordWeight_add_antipode`, `abs_coordWeight_sub_le_of_adj`;
* `siteSetProj_mul_siteShiftOp`, `sub_cut_mul_siteSetProj`;
* `fabDir`, `fabFar`, `fabFarProj`, `fabAnti`, `fabricH`, `fabricH_isHermitian`,
  `fabricH_one` (with `c = 1` the fabric is the family's);
* ★★ `fab_cone_le` — the family's propagator from the source box to any set of weight at least
  `28000 Q k`, up to `6200 Q k`, has norm at most `1/(10⁷ Q⁸)`;
* `norm_famMsgH_le`, `fab_eps_num`;
* ★★ `fab_near_eps`, ★★ `fab_far_eps` — on the source box the fabric's propagator is the
  family's; on the source box moved to the antipode the fabric's propagator at `s/c` is the
  family's at `s`; each within `1/(4·10⁶ k)`;
* `fabStrength`, `fabH2`, `fabFarDet`, `fabGate`, `fabDynamics`, `fabReadout`, `fabRay`,
  `fab_shift_near`, `fab_shift_far`;
* ★★★ `fabric_two_places_records` — **from starts of non-zero volume of the one arena: the
  near detector has counted `0` at `T₀` and `1` at `T₁`; the far detector has counted `0` at
  `T₀/c` and `1` at `T₁/c`; and for `c ≥ 2`, `T₁/c < T₀`.** So at a flow time between
  `T₁/c` and `T₀` the far record exists and the near one does not, for the same experiment.

## Exact scope

* **The profile is supplied, not produced by matter.** The programme's acceptance criterion
  for SP5 asks for one law with different preparations, and says a changed coefficient alone
  is insufficient. This module does not meet that criterion and does not claim to. By the
  author's decision the profile is a property of the fabric; what fixes it where matter sits
  is the question of the field equation, which the programme defers.
* **Two plateaus, factors `1` and `c`, `1 ≤ c ≤ 12`.** Inside the far region the hops and the
  rest energies are multiplied by `c`; a hop with one end outside keeps the factor `1`. The
  far region is the set of weight at least `28300 Q k` for the direction `(577/1000)(1,1,1)`;
  the second place is the antipode `32768 Q k (1,1,1)`. No other profile is treated.
* **Inside each plateau the readings are the family's, with a unit of time.** The two places
  differ by a rate only, and a field of rates has no holonomy (`rate_chain_closed`). No tidal
  effect, relative acceleration or bending is computed, and nothing is read in the transition
  between the plateaus. The word curvature is not earned here beyond a place-dependent rate.
* **The cut packet.** The preparation is the family's messenger cut down to the source box,
  because the comparison is through the confinement of the state. The uncut packet has tails
  in the far region and is not covered.
* **One species.** Both messengers are the family's; that another species reads the same
  factor is not shown here.
* **Two carriers, no term between them**; the far detector's strength is multiplied by `c`
  with the fabric's factor. Thresholds `1/5`, `51/200`, `1` (`tower_det_count_slack`).
* **Starts of non-zero volume, shrinking with `k`**, as in `torus_three_species_one_arena`.
* `c = 1` is the control: `fabricH_one`, and the two detectors then count at the same times.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UA-27, UD-472, UD-475, UD-479, UD-482, UD-536,
UD-538, UD-539);
`RecordLayer/PlaceReadsLocalLaw.lean` (`place_shift_window`, `norm_exp_sub_exp_mul_le`,
`tower_det_count_slack`);
`RecordLayer/TorusConeRecord.lean` (`norm_siteSetProj_torus_propagator_le`, `famCut_arenaObs`,
`famCutVec`, `famSrcProj`, `famDetProj`);
`RecordLayer/LatticeMomentum.lean` (`siteShiftOp`, `siteShiftOp_commute`);
`RecordLayer/RunTranslation.lean` (`siteShiftUnitary`, `idxFreeU_mul_of_commute`);
`RecordLayer/GraphCone.lean` (`hopsG_latticeDiracHam`, `torusAdj`);
`RecordLayer/ConeDiracNorm.lean` (`norm_latticeDiracHam_le`, `exp_neg_le_factorial_div`);
`RecordLayer/TwoSpeciesOneArena.lean` (`spStrength_aux`, `torus_three_species_one_arena`);
`RecordLayer/TowerRecordDynamics.lean` (`turnedStartSet`, `towerVolume_turnedStartSet_pos`).
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The ring distance to the antipode, and the weight along an edge -/

section Ring

variable {L : ℕ} [NeZero L]

/-- **A site and its antipode**: on a ring of `2 M` sites the distances from `0` of `u` and of
`u + M` add to `M`. -/
theorem ringDist0_add_antipode {M : ℕ} (hL : L = 2 * M) (u : ZMod L) :
    ringDist0 L u + ringDist0 L (u + (M : ZMod L)) = M := by
  have hv : (u + (M : ZMod L)).val = (u.val + M) % L := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hu : u.val < L := ZMod.val_lt u
  have hLr : (L : ℝ) = 2 * M := by rw [hL]; push_cast; ring
  have h0 : (0 : ℝ) ≤ u.val := Nat.cast_nonneg _
  rcases Nat.lt_or_ge u.val M with h | h
  · have e : (u.val + M) % L = u.val + M := Nat.mod_eq_of_lt (by omega)
    have h' : (u.val : ℝ) < M := by exact_mod_cast h
    rw [ringDist0, ringDist0, hv, e, hLr]
    push_cast
    rw [min_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  · have e : (u.val + M) % L = u.val - M := by
      rw [show u.val + M = (u.val - M) + L by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have h' : (M : ℝ) ≤ u.val := by exact_mod_cast h
    have h2 : (u.val : ℝ) < 2 * M := by
      have : (u.val : ℝ) < L := by exact_mod_cast hu
      linarith
    rw [ringDist0, ringDist0, hv, e, hLr, Nat.cast_sub h]
    rw [min_eq_right (by linarith), min_eq_left (by linarith)]
    ring

/-- The weights of a site and of its antipode add to `(Σ n) M`. -/
theorem coordWeight_add_antipode {M : ℕ} (hL : L = 2 * M) (n : Fin 3 → ℝ)
    (x : Fin 3 → ZMod L) :
    coordWeight L n x + coordWeight L n (x + fun _ => (M : ZMod L)) = (∑ l, n l) * M := by
  unfold coordWeight
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := ringDist0_add_antipode hL (x l)
  simp only [Pi.add_apply]
  rw [← mul_add, h]

/-- **The weight changes by at most `1` along an edge of the torus**, for a direction with
entries in `[0, 1]`. -/
theorem abs_coordWeight_sub_le_of_adj {n : Fin 3 → ℝ} (hn : ∀ i, 0 ≤ n i) (hn1 : ∀ i, n i ≤ 1)
    {x y : Fin 3 → ZMod L} (h : torusAdj x y) :
    |coordWeight L n y - coordWeight L n x| ≤ 1 := by
  have key : ∀ (z : Fin 3 → ZMod L) (i : Fin 3),
      |coordWeight L n (z + Pi.single i 1) - coordWeight L n z| ≤ 1 := fun z i => by
    rw [coordWeight_add_single, abs_mul, abs_of_nonneg (hn i)]
    have h1 := edgeLip_ringDist0 (L := L) (z i)
    nlinarith [hn i, hn1 i, abs_nonneg (ringDist0 L (z i + 1) - ringDist0 L (z i))]
  obtain ⟨i, e | e⟩ := h
  · rw [e]
    exact key x i
  · have ex : x = y + Pi.single i 1 := by rw [e, sub_add_cancel]
    rw [abs_sub_comm]
    conv_lhs => rw [ex]
    exact key y i

end Ring

/-! ### The shift of the lattice and projectors on sets of sites -/

section Shift

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L]

open Classical in
/-- **A projector on a set of sites passes through the lattice's shift** as the projector on
the shifted set. -/
theorem siteSetProj_mul_siteShiftOp (a : ι → ZMod L) (Y : Set (ι → ZMod L)) :
    siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y * siteShiftOp a
      = siteShiftOp a * siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
          {x | x - a ∈ Y} := by
  ext p q
  rw [mul_siteShiftOp_apply, siteShiftOp_mul_apply]
  have e : (p = (q.1 - a, q.2)) ↔ ((p.1 + a, p.2) = q) :=
    ⟨fun h => by rw [h]; simp, fun h => by rw [← h]; simp⟩
  by_cases h : p = (q.1 - a, q.2)
  · subst h
    simp [siteSetProj]
  · have h' : ¬ (p.1 + a, p.2) = q := fun hh => h (e.2 hh)
    simp [siteSetProj, h, h']

end Shift

/-! ### A matrix cut down to a set of sites -/

section Cut

variable {V n : Type*} [Fintype n] [DecidableEq n]

open Classical in
/-- **What the cut removes is read on the boundary.** For `H` hopping along a graph and a set
`C`: if every site off `Y` is in `C` with all its neighbours, then `H − P_C H P_C` has its
columns on `Y`. -/
theorem sub_cut_mul_siteSetProj {adj : V → V → Prop} {σ : n → V} {H : Matrix n n ℂ}
    (hhop : HopsG adj σ H) {C Y : Set V}
    (hY : ∀ x, x ∉ Y → x ∈ C ∧ ∀ y, adj y x → y ∈ C) :
    (H - siteSetProj σ C * H * siteSetProj σ C) * siteSetProj σ Y
      = H - siteSetProj σ C * H * siteSetProj σ C := by
  ext p q
  simp only [siteSetProj, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.diagonal_mul]
  by_cases hq : σ q ∈ Y
  · simp [hq]
  · obtain ⟨hqC, hnb⟩ := hY _ hq
    by_cases h0 : H p q = 0
    · simp [h0]
    · have hpC : σ p ∈ C := by
        rcases hhop p q h0 with e | e
        · rw [e]; exact hqC
        · exact hnb _ e
      simp [hq, hqC, hpC]

end Cut

/-! ### The fabric: the family's energy near the origin, `c` times it far away -/

section Fabric

/-- **The direction of the weight** that separates the two places: `(577/1000)(1, 1, 1)`. -/
def fabDir : Fin 3 → ℝ := fun _ => 577 / 1000

theorem fabDir_nonneg (i : Fin 3) : 0 ≤ fabDir i := by
  unfold fabDir
  norm_num

theorem fabDir_le_one (i : Fin 3) : fabDir i ≤ 1 := by
  unfold fabDir
  norm_num

theorem sum_fabDir_sq : ∑ i, fabDir i ^ 2 ≤ 1 := by
  rw [Fin.sum_univ_three]
  unfold fabDir
  norm_num

variable (L Q k : ℕ)

/-- **The far region**: the sites of weight at least `28300 Q k`. -/
def fabFar : Set (Fin 3 → ZMod L) := {x | 28300 * (Q : ℝ) * k ≤ coordWeight L fabDir x}

open Classical in
/-- The projector on the far region. -/
def fabFarProj : Matrix (MsgIdx L) (MsgIdx L) ℂ :=
  siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L) (fabFar L Q k)

/-- **The antipodal vector** `32768 Q k (1, 1, 1)`. -/
def fabAnti : Fin 3 → ZMod L := fun _ => ((32768 * Q * k : ℕ) : ZMod L)

open Classical in
theorem fabFarProj_isHermitian : (fabFarProj L Q k).IsHermitian := by
  unfold fabFarProj
  exact siteSetProj_isHermitian _ _

variable [NeZero L]

/-- **The fabric's matrix**: the family's messenger matrix, with its part inside the far region
(the rest energies at the far sites and the hops between two far sites) multiplied by `c`. -/
def fabricH (c : ℝ) : Matrix (MsgIdx L) (MsgIdx L) ℂ :=
  famMsgH L k + (((c - 1 : ℝ)) : ℂ) • (fabFarProj L Q k * famMsgH L k * fabFarProj L Q k)

theorem fabricH_isHermitian (c : ℝ) : (fabricH L Q k c).IsHermitian := by
  refine (famMsgH_isHermitian L k).add (real_smul_isHermitian ?_ (c - 1))
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (fabFarProj_isHermitian L Q k).eq, (famMsgH_isHermitian L k).eq, Matrix.mul_assoc]

/-- **With `c = 1` the fabric is the family's.** -/
theorem fabricH_one : fabricH L Q k 1 = famMsgH L k := by
  simp [fabricH]

variable {L Q k}

open Classical in
theorem norm_fabFarProj_le : ‖fabFarProj L Q k‖ ≤ 1 := by
  unfold fabFarProj
  exact norm_siteSetProj_le _ _

set_option maxHeartbeats 1600000 in
/-- ★★ **The cone from the source box to a far set.** For a set of sites of weight at least
`28000 Q k` and `0 ≤ τ ≤ 6200 Q k`, the family's propagator from the source box to the set has
norm at most `1/(10⁷ Q⁸)`. -/
theorem fab_cone_le (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    {Y : Set (Fin 3 → ZMod L)} [DecidablePred (· ∈ Y)]
    (hY : ∀ y ∈ Y, 28000 * (Q : ℝ) * k ≤ coordWeight L fabDir y) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 6200 * (Q : ℝ) * k) :
    ‖siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L) Y
        * exp (τ • ((-Complex.I) • famMsgH L k)) * famSrcProj L k‖
      ≤ 1 / (10 ^ 7 * (Q : ℝ) ^ 8) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQ0 : (0 : ℝ) < Q := one_Q_pos hk hQ
  have hQle : (Q : ℝ) ≤ Q * k := by nlinarith
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have hπ0 := Real.pi_pos
  set lam : ℝ := 1 / (100 * (k : ℝ)) with hlamdef
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 / 100 := by
    rw [hlamdef]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hX : ∀ x ∈ (↑(famSourceBox L k) : Set (Fin 3 → ZMod L)),
      coordWeight L fabDir x ≤ Q := fun x hx => by
    have hx' : x ∈ torusArcBox L (fun _ => (0 : ℝ)) (fun _ => Real.pi / (60000 * k)) := hx
    have e : (L : ℝ) * (Real.pi / (60000 * k)) / (2 * Real.pi) = 65536 / 120000 * Q := by
      rw [hLr]
      field_simp
      ring
    have hi : ∀ i, ringDist0 L (x i) ≤ 65536 / 120000 * Q := fun i => by
      have h0 := ringDist0_le_of_mem_ringArc_zero (by positivity) ((mem_torusArcBox.1 hx') i)
      rwa [e] at h0
    unfold coordWeight fabDir
    rw [Fin.sum_univ_three]
    linarith [hi 0, hi 1, hi 2]
  have hY' : ∀ y ∈ Y, (Q : ℝ) + (28000 * (Q : ℝ) * k - Q) ≤ coordWeight L fabDir y :=
    fun y hy => by linarith [hY y hy]
  have hcone := norm_siteSetProj_torus_propagator_le (L := L) cliffordThree 2 (famMu k)
    fabDir_nonneg sum_fabDir_sq hlam0 h0 hX hY'
  have hsinh := sinh_le_div_one_sub hlam0 (by linarith)
  have hdiv : lam / (1 - lam) ≤ lam * (100 / 99) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hA : lam * ((Q : ℝ) * k) = Q / 100 := by
    rw [hlamdef]
    field_simp
  have hsτ : Real.sinh lam * τ ≤ lam * (100 / 99) * (6200 * (Q : ℝ) * k) :=
    mul_le_mul (hsinh.trans hdiv) h1 h0 (by positivity)
  have hlq : lam * Q ≤ Q / 100 := by
    rw [← hA]
    exact mul_le_mul_of_nonneg_left hQle hlam0
  have e3 : -lam * (28000 * (Q : ℝ) * k - Q) = -28000 * (lam * ((Q : ℝ) * k)) + lam * Q := by
    ring
  have e4 : lam * (100 / 99) * (6200 * (Q : ℝ) * k) = 100 / 99 * 6200 * (lam * ((Q : ℝ) * k)) := by
    ring
  have hexp : -lam * (28000 * (Q : ℝ) * k - Q) + 2 * |(2 : ℝ)| * Real.sinh lam * τ
      ≤ -(29 * (Q : ℝ)) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), e3]
    rw [e4, hA] at hsτ
    rw [hA]
    linarith
  unfold famSrcProj
  refine hcone.trans ((Real.exp_le_exp.2 hexp).trans ?_)
  refine (exp_neg_le_factorial_div (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_pow]
  have h8 := pow_pos hQ0 8
  nlinarith

/-- **The norm of the family's messenger matrix** is at most `2·10³¹ Q⁶ k⁶`. -/
theorem norm_famMsgH_le (hk : 1 ≤ k) (hL : L = 65536 * Q * k) :
    ‖famMsgH L k‖ ≤ 2 * 10 ^ 31 * (Q : ℝ) ^ 6 * (k : ℝ) ^ 6 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have hcardT : (Fintype.card ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) : ℝ) = 4 * (L : ℝ) ^ 3 := by
    have e : Fintype.card ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) = L ^ 3 * (2 * 2) := by
      simp [Fintype.card_prod, ZMod.card]
    rw [e]
    push_cast
    ring
  have hμ0 : 0 ≤ famMu k := by unfold famMu; positivity
  have hμ1 : famMu k ≤ 1 := by
    unfold famMu
    rw [div_le_one (by positivity)]
    nlinarith [one_le_pow₀ hk1 (n := 2)]
  have hHt := norm_latticeDiracHam_le (L := L) cliffordThree 2 (famMu k)
  rw [hcardT, abs_of_nonneg hμ0, abs_two, hLr] at hHt
  refine hHt.trans ?_
  have hp : (0 : ℝ) ≤ (4 * (65536 * (Q : ℝ) * k) ^ 3) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left (show 6 * 2 + famMu k ≤ 13 by linarith) hp
  have e : (4 * (65536 * (Q : ℝ) * k) ^ 3) ^ 2 * 13
      = 208 * 65536 ^ 6 * ((Q : ℝ) ^ 6 * (k : ℝ) ^ 6) := by ring
  have hqk : (0 : ℝ) ≤ (Q : ℝ) ^ 6 * (k : ℝ) ^ 6 := by positivity
  have h2 := mul_le_mul_of_nonneg_right
    (show (208 * 65536 ^ 6 : ℝ) ≤ 2 * 10 ^ 31 by norm_num) hqk
  rw [e] at h1
  linarith

/-- The arithmetic of the two closeness bounds. -/
theorem fab_eps_num (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) {s : ℝ}
    (h1 : s ≤ 6200 * (Q : ℝ) * k) :
    s * (11 * (2 * (2 * 10 ^ 31 * (Q : ℝ) ^ 6 * (k : ℝ) ^ 6)) * (1 / (10 ^ 7 * (Q : ℝ) ^ 8)))
      ≤ 1 / (4 * 10 ^ 6 * (k : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := one_Q_pos hk hQ
  have hB0 : (0 : ℝ) ≤ 11 * (2 * (2 * 10 ^ 31 * (Q : ℝ) ^ 6 * (k : ℝ) ^ 6))
      * (1 / (10 ^ 7 * (Q : ℝ) ^ 8)) := by positivity
  refine (mul_le_mul_of_nonneg_right h1 hB0).trans ?_
  have e : 6200 * (Q : ℝ) * k * (11 * (2 * (2 * 10 ^ 31 * (Q : ℝ) ^ 6 * (k : ℝ) ^ 6))
      * (1 / (10 ^ 7 * (Q : ℝ) ^ 8))) = 6200 * 44 * 10 ^ 24 * (k : ℝ) ^ 7 / Q := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ hQ0 (by positivity)]
  have hk8 : (0 : ℝ) ≤ (k : ℝ) ^ 8 := by positivity
  have e2 : 6200 * 44 * 10 ^ 24 * (k : ℝ) ^ 7 * (4 * 10 ^ 6 * (k : ℝ))
      = 6200 * 44 * 4 * 10 ^ 30 * (k : ℝ) ^ 8 := by ring
  rw [e2]
  nlinarith

end Fabric

/-! ### The fabric's propagator at the two places -/

section Eps

/-- `−i` times a Hermitian matrix is skew-Hermitian. -/
theorem neg_I_smul_skew {ν : Type*} {H : Matrix ν ν ℂ} (hH : H.IsHermitian) :
    ((-Complex.I) • H)ᴴ = -((-Complex.I) • H) := by
  rw [Matrix.conjTranspose_smul, hH.eq]
  simp

variable {L Q k : ℕ} [NeZero L]

open Classical in
set_option maxHeartbeats 1600000 in
/-- ★★ **Near the origin the fabric's propagator is the family's, on the source box**: for
`1 ≤ c ≤ 12` and `0 ≤ s ≤ 6200 Q k` they differ there by at most `1/(4·10⁶ k)`. -/
theorem fab_near_eps (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k) {c : ℝ}
    (hc1 : 1 ≤ c) (hc12 : c ≤ 12) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 6200 * (Q : ℝ) * k) :
    ‖((idxFreeU (fabricH_isHermitian L Q k c) (s / 1)).val
          - (idxFreeU (famMsgH_isHermitian L k) s).val)
        * ((1 : Matrix.unitaryGroup (MsgIdx L) ℂ).val * famSrcProj L k)‖
      ≤ 1 / (4 * 10 ^ 6 * (k : ℝ)) := by
  have hH := norm_famMsgH_le (L := L) (Q := Q) hk hL
  have hHn := norm_nonneg (famMsgH L k)
  have hQ0 : (0 : ℝ) < Q := one_Q_pos hk hQ
  have hqk : (0 : ℝ) ≤ (Q : ℝ) * k := by positivity
  rw [div_one, idxFreeU_val, idxFreeU_val, OneMemClass.coe_one, Matrix.one_mul]
  refine (norm_exp_sub_exp_mul_le _ _ _ (neg_I_smul_skew (fabricH_isHermitian L Q k c)) h0
    (b := 11 * (2 * (2 * 10 ^ 31 * (Q : ℝ) ^ 6 * (k : ℝ) ^ 6)) * (1 / (10 ^ 7 * (Q : ℝ) ^ 8)))
    fun s' hs0 hs1 => ?_).trans (fab_eps_num hk hQ h1)
  have ediff : (-Complex.I) • fabricH L Q k c - (-Complex.I) • famMsgH L k
      = ((-Complex.I) * ((c - 1 : ℝ) : ℂ))
        • (fabFarProj L Q k * famMsgH L k * fabFarProj L Q k) := by
    rw [fabricH, ← smul_sub, add_sub_cancel_left, smul_smul]
  have hcf : ‖(-Complex.I) * ((c - 1 : ℝ) : ℂ)‖ ≤ 11 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  have hcone := fab_cone_le hk hQ hL (Y := fabFar L Q k) (fun y hy => by
    have hy' : 28300 * (Q : ℝ) * k ≤ coordWeight L fabDir y := hy
    linarith) hs0 (hs1.trans h1)
  have e : fabFarProj L Q k * famMsgH L k * fabFarProj L Q k
        * exp (s' • ((-Complex.I) • famMsgH L k)) * famSrcProj L k
      = fabFarProj L Q k * famMsgH L k
        * (siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L) (fabFar L Q k)
          * exp (s' • ((-Complex.I) • famMsgH L k)) * famSrcProj L k) := by
    simp only [Matrix.mul_assoc]
    rfl
  have hB1 : (0 : ℝ) ≤ 2 * 10 ^ 31 * (Q : ℝ) ^ 6 * (k : ℝ) ^ 6 := by positivity
  have hB2 : (0 : ℝ) ≤ 1 / (10 ^ 7 * (Q : ℝ) ^ 8) := by positivity
  have hPH : ‖fabFarProj L Q k * famMsgH L k‖ ≤ 2 * 10 ^ 31 * (Q : ℝ) ^ 6 * (k : ℝ) ^ 6 :=
    (norm_mul_le _ _).trans (by
      have := mul_le_mul (norm_fabFarProj_le (L := L) (Q := Q) (k := k)) hH hHn zero_le_one
      linarith)
  have h3 := (norm_mul_le (fabFarProj L Q k * famMsgH L k)
    (siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L) (fabFar L Q k)
      * exp (s' • ((-Complex.I) • famMsgH L k)) * famSrcProj L k)).trans
    (mul_le_mul hPH hcone (norm_nonneg _) hB1)
  rw [ediff, Matrix.smul_mul, Matrix.smul_mul, norm_smul, e]
  have h4 := mul_le_mul hcf h3 (norm_nonneg _) (by norm_num)
  nlinarith [mul_nonneg hB1 hB2]

open Classical in
set_option maxHeartbeats 3200000 in
/-- ★★ **At the antipode the fabric's propagator at `s/c` is the family's at `s`, on the moved
source box**: for `1 ≤ c ≤ 12` and `0 ≤ s ≤ 6200 Q k` they differ there by at most
`1/(4·10⁶ k)`. -/
theorem fab_far_eps (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k) {c : ℝ}
    (hc1 : 1 ≤ c) (hc12 : c ≤ 12) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 6200 * (Q : ℝ) * k) :
    ‖((idxFreeU (fabricH_isHermitian L Q k c) (s / c)).val
          - (idxFreeU (famMsgH_isHermitian L k) s).val)
        * ((siteShiftUnitary (fabAnti L Q k)).val * famSrcProj L k)‖
      ≤ 1 / (4 * 10 ^ 6 * (k : ℝ)) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ0 : (0 : ℝ) < Q := one_Q_pos hk hQ
  have hQ1 : (1 : ℝ) ≤ Q := by
    have : 0 < Q := by exact_mod_cast hQ0
    exact_mod_cast this
  have hqk1 : (1 : ℝ) ≤ (Q : ℝ) * k := by nlinarith
  have hH := norm_famMsgH_le (L := L) (Q := Q) hk hL
  have hHn := norm_nonneg (famMsgH L k)
  have hL2 : L = 2 * (32768 * Q * k) := by rw [hL]; ring
  set A : Matrix (MsgIdx L) (MsgIdx L) ℂ := c • ((-Complex.I) • famMsgH L k) with hA
  have hAexp : ∀ t : ℝ, exp (t • A) = exp ((t * c) • ((-Complex.I) • famMsgH L k)) := fun t => by
    rw [hA, smul_smul]
  have es : exp (s • ((-Complex.I) • famMsgH L k)) = exp ((s / c) • A) := by
    rw [hAexp, div_mul_cancel₀ _ hc0.ne']
  have hsc0 : 0 ≤ s / c := div_nonneg h0 hc0.le
  have hsc1 : s / c ≤ 6200 * (Q : ℝ) * k := (div_le_self h0 hc1).trans h1
  rw [idxFreeU_val, idxFreeU_val, es]
  show ‖(exp ((s / c) • ((-Complex.I) • fabricH L Q k c)) - exp ((s / c) • A))
      * (siteShiftOp (fabAnti L Q k) * famSrcProj L k)‖ ≤ _
  refine (norm_exp_sub_exp_mul_le _ _ _ (neg_I_smul_skew (fabricH_isHermitian L Q k c)) hsc0
    (b := 11 * (2 * (2 * 10 ^ 31 * (Q : ℝ) ^ 6 * (k : ℝ) ^ 6)) * (1 / (10 ^ 7 * (Q : ℝ) ^ 8)))
    fun s' hs0 hs1 => ?_).trans (fab_eps_num hk hQ hsc1)
  set M : Matrix (MsgIdx L) (MsgIdx L) ℂ :=
    famMsgH L k - siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L) (fabFar L Q k)
      * famMsgH L k * siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L) (fabFar L Q k) with hM
  have ediff : (-Complex.I) • fabricH L Q k c - A
      = ((-Complex.I) * ((1 - c : ℝ) : ℂ)) • M := by
    rw [hA, hM, fabricH, fabFarProj]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Complex.real_smul]
    push_cast
    ring
  have hcf : ‖(-Complex.I) * ((1 - c : ℝ) : ℂ)‖ ≤ 11 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    linarith
  -- the columns of `M`
  have hMY : M * siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L)
        {x | coordWeight L fabDir x < 28300 * (Q : ℝ) * k + 1} = M :=
    sub_cut_mul_siteSetProj (hopsG_latticeDiracHam _ _ 2 (famMu k)) fun x hx => by
      have hx' : 28300 * (Q : ℝ) * k + 1 ≤ coordWeight L fabDir x := not_lt.1 hx
      refine ⟨show 28300 * (Q : ℝ) * k ≤ coordWeight L fabDir x by linarith, fun y hy => ?_⟩
      have habs := abs_le.1 (abs_coordWeight_sub_le_of_adj fabDir_nonneg fabDir_le_one hy)
      show 28300 * (Q : ℝ) * k ≤ coordWeight L fabDir y
      linarith [habs.2]
  have hUS : exp ((s' * c) • ((-Complex.I) • famMsgH L k)) * siteShiftOp (fabAnti L Q k)
      = siteShiftOp (fabAnti L Q k) * exp ((s' * c) • ((-Complex.I) • famMsgH L k)) :=
    idxFreeU_mul_of_commute (famMsgH_isHermitian L k)
      (siteShiftOp_commute 2 (famMu k) (fabAnti L Q k)) (s' * c)
  have hPS := siteSetProj_mul_siteShiftOp (S := Fin 2 × Fin 2) (fabAnti L Q k)
    {x : Fin 3 → ZMod L | coordWeight L fabDir x < 28300 * (Q : ℝ) * k + 1}
  have hcone := fab_cone_le hk hQ hL
    (Y := {x : Fin 3 → ZMod L | x - fabAnti L Q k
      ∈ {x : Fin 3 → ZMod L | coordWeight L fabDir x < 28300 * (Q : ℝ) * k + 1}})
    (fun y hy => by
      have hy' : coordWeight L fabDir (y - fabAnti L Q k) < 28300 * (Q : ℝ) * k + 1 := hy
      have hant := coordWeight_add_antipode (L := L) hL2 fabDir (y - fabAnti L Q k)
      have eback : y - fabAnti L Q k + (fun _ => ((32768 * Q * k : ℕ) : ZMod L)) = y := by
        unfold fabAnti
        exact sub_add_cancel y _
      rw [eback, Fin.sum_univ_three] at hant
      unfold fabDir at hant hy' ⊢
      push_cast at hant
      nlinarith)
    (τ := s' * c) (by positivity) (by
      have := mul_le_mul_of_nonneg_right hs1 hc0.le
      rw [div_mul_cancel₀ _ hc0.ne'] at this
      linarith)
  have e1 : M * exp (s' • A) * (siteShiftOp (fabAnti L Q k) * famSrcProj L k)
      = M * (siteShiftOp (fabAnti L Q k)
        * (siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L)
            {x : Fin 3 → ZMod L | x - fabAnti L Q k
              ∈ {x : Fin 3 → ZMod L | coordWeight L fabDir x < 28300 * (Q : ℝ) * k + 1}}
          * exp ((s' * c) • ((-Complex.I) • famMsgH L k)) * famSrcProj L k)) := by
    rw [hAexp]
    calc M * exp ((s' * c) • ((-Complex.I) • famMsgH L k))
          * (siteShiftOp (fabAnti L Q k) * famSrcProj L k)
        = M * siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L)
              {x | coordWeight L fabDir x < 28300 * (Q : ℝ) * k + 1}
            * exp ((s' * c) • ((-Complex.I) • famMsgH L k))
            * (siteShiftOp (fabAnti L Q k) * famSrcProj L k) := by rw [hMY]
      _ = M * (siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L)
              {x | coordWeight L fabDir x < 28300 * (Q : ℝ) * k + 1}
            * (exp ((s' * c) • ((-Complex.I) • famMsgH L k)) * siteShiftOp (fabAnti L Q k))
            * famSrcProj L k) := by simp only [Matrix.mul_assoc]
      _ = M * (siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L)
              {x | coordWeight L fabDir x < 28300 * (Q : ℝ) * k + 1}
            * siteShiftOp (fabAnti L Q k) * exp ((s' * c) • ((-Complex.I) • famMsgH L k))
            * famSrcProj L k) := by rw [hUS]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPS]; simp only [Matrix.mul_assoc]
  have hB1 : (0 : ℝ) ≤ 2 * 10 ^ 31 * (Q : ℝ) ^ 6 * (k : ℝ) ^ 6 := by positivity
  have hB2 : (0 : ℝ) ≤ 1 / (10 ^ 7 * (Q : ℝ) ^ 8) := by positivity
  have hP1 := norm_siteSetProj_le (Prod.fst : MsgIdx L → Fin 3 → ZMod L) (fabFar L Q k)
  have hMn : ‖M‖ ≤ 2 * (2 * 10 ^ 31 * (Q : ℝ) ^ 6 * (k : ℝ) ^ 6) := by
    have a1 := norm_sub_le (famMsgH L k)
      (siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L) (fabFar L Q k)
        * famMsgH L k * siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L) (fabFar L Q k))
    have a2 := norm_mul_le (siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L) (fabFar L Q k)
        * famMsgH L k) (siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L) (fabFar L Q k))
    have a3 := norm_mul_le (siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L) (fabFar L Q k))
      (famMsgH L k)
    have a4 := mul_le_mul hP1 le_rfl hHn zero_le_one
    have a5 := mul_le_mul (a3.trans a4) hP1 (norm_nonneg _) (by positivity)
    rw [hM]
    linarith
  have hSn : ‖siteShiftOp (S := Fin 2 × Fin 2) (fabAnti L Q k)‖ = 1 :=
    CStarRing.norm_of_mem_unitary (siteShiftUnitary (S := Fin 2 × Fin 2) (fabAnti L Q k)).2
  have h3 : ‖M * (siteShiftOp (fabAnti L Q k)
        * (siteSetProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L)
            {x : Fin 3 → ZMod L | x - fabAnti L Q k
              ∈ {x : Fin 3 → ZMod L | coordWeight L fabDir x < 28300 * (Q : ℝ) * k + 1}}
          * exp ((s' * c) • ((-Complex.I) • famMsgH L k)) * famSrcProj L k))‖
      ≤ 2 * (2 * 10 ^ 31 * (Q : ℝ) ^ 6 * (k : ℝ) ^ 6) * (1 / (10 ^ 7 * (Q : ℝ) ^ 8)) := by
    refine (norm_mul_le _ _).trans (mul_le_mul hMn ?_ (norm_nonneg _) (by positivity))
    refine (norm_mul_le _ _).trans ?_
    rw [hSn, one_mul]
    exact hcone
  rw [ediff, Matrix.smul_mul, Matrix.smul_mul, norm_smul, e1]
  have h4 := mul_le_mul hcf h3 (norm_nonneg _) (by norm_num)
  linarith

end Eps

/-! ### Two places of the one fabric in one arena -/

section Arena

/-- The index of two messengers. -/
abbrev FabIdx (L : ℕ) : Type := MsgIdx L × MsgIdx L

variable (L Q k : ℕ) (c : ℝ)

/-- **The two strengths**: `575/(1152 Q)` for the near detector, `c` times that for the far. -/
def fabStrength : ℕ → ℝ
  | 0 => 575 / (1152 * (Q : ℝ))
  | 1 => c * (575 / (1152 * (Q : ℝ)))
  | _ => 0

variable [NeZero L]

/-- **The carrier's matrix**: two messengers, each with the fabric's matrix; no term between
them. -/
abbrev fabH2 : Matrix (FabIdx L) (FabIdx L) ℂ :=
  compositeH (fabricH L Q k c) (fabricH L Q k c)

theorem fabH2_isHermitian : (fabH2 L Q k c).IsHermitian :=
  compositeH_isHermitian (fabricH_isHermitian L Q k c) (fabricH_isHermitian L Q k c)

/-- **The far detector**: the family's detector moved by the antipodal shift. -/
def fabFarDet : Matrix (MsgIdx L) (MsgIdx L) ℂ :=
  (siteShiftUnitary (fabAnti L Q k)).val * famDetProj L Q k
    * star (siteShiftUnitary (fabAnti L Q k)).val

/-- **The two observables**: the near detector of the first messenger, the far detector of the
second. -/
def fabGate : ℕ → Matrix (FabIdx L) (FabIdx L) ℂ
  | 0 => famDetProj L Q k ⊗ₖ (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ)
  | 1 => (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ fabFarDet L Q k
  | _ => 0

variable {L}

theorem fabFarDet_isHermitian : (fabFarDet L Q k).IsHermitian :=
  unitaryConj_isHermitian (famDetProj_isHermitian Q k) _

theorem fabFarDet_mul_self : fabFarDet L Q k * fabFarDet L Q k = fabFarDet L Q k :=
  unitaryConj_mul_self (famDetProj_mul_self Q k) _

theorem fabGate_isHermitian : ∀ j, (fabGate L Q k j).IsHermitian
  | 0 => kronecker_isHermitian (famDetProj_isHermitian Q k) Matrix.isHermitian_one
  | 1 => kronecker_isHermitian Matrix.isHermitian_one (fabFarDet_isHermitian Q k)
  | _ + 2 => Matrix.isHermitian_zero

theorem fabGate_mul_self : ∀ j, fabGate L Q k j * fabGate L Q k j = fabGate L Q k j
  | 0 => by
    show famDetProj L Q k ⊗ₖ (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ)
      * famDetProj L Q k ⊗ₖ (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) = _
    rw [← Matrix.mul_kronecker_mul, famDetProj_mul_self, one_mul]
    rfl
  | 1 => by
    show (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ fabFarDet L Q k
      * (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ fabFarDet L Q k = _
    rw [← Matrix.mul_kronecker_mul, fabFarDet_mul_self, one_mul]
    rfl
  | _ + 2 => by
    show (0 : Matrix (FabIdx L) (FabIdx L) ℂ) * 0 = 0
    rw [mul_zero]

set_option synthInstance.maxSize 4096 in
theorem norm_fabGate_le (j : ℕ) : ‖fabGate L Q k j‖ ≤ 1 :=
  norm_le_one_of_isHermitian_idem (fabGate_isHermitian Q k j) (fabGate_mul_self Q k j)

omit [NeZero L] in
theorem fabStrength_nonneg {c : ℝ} (hc : 0 ≤ c) : ∀ j, 0 ≤ fabStrength Q c j
  | 0 => by show (0 : ℝ) ≤ 575 / (1152 * (Q : ℝ)); positivity
  | 1 => mul_nonneg hc (by positivity)
  | _ + 2 => le_rfl

omit [NeZero L] in
theorem fabStrength_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 12) :
    ∀ j, fabStrength Q c j ≤ 50 / (8 * (Q : ℝ))
  | 0 => by
    have h := spStrength_aux Q (c := 1) zero_le_one (by norm_num)
    rw [one_mul] at h
    exact h
  | 1 => spStrength_aux Q hc0 hc
  | _ + 2 => by
    show (0 : ℝ) ≤ 50 / (8 * (Q : ℝ))
    positivity

variable (L)

/-- **The dynamics of the arena of two places**: one energy. -/
abbrev fabDynamics {N : ℕ} (e : FabIdx L ≃ Fin (N + 1)) : ConstraintDynamics (Tower N 1) :=
  towerDynamics (Matrix.reindex e e (fabH2 L Q k c))
    (fun j => Matrix.reindex e e (fabGate L Q k j))
    (f := fun j => scaledTrainF (fabStrength Q c j))
    (fun j => scaledTrainF_periodic (fabStrength Q c j))
    (fun j => contDiff_scaledTrainF (fabStrength Q c j)) 1

/-- **The tick readout of the two detector pointers.** -/
abbrev fabReadout {N : ℕ} (e : FabIdx L ≃ Fin (N + 1)) :
    TickReadout (fabDynamics L Q k c e) (Fin (1 + 1)) :=
  towerReadout (Matrix.reindex e e (fabH2 L Q k c))
    (fun j => Matrix.reindex e e (fabGate L Q k j))
    (f := fun j => scaledTrainF (fabStrength Q c j))
    (fun j => scaledTrainF_periodic (fabStrength Q c j))
    (fun j => contDiff_scaledTrainF (fabStrength Q c j)) 1

/-- **The carrier's prepared ray**: a ray at the origin and the same ray moved to the
antipode. -/
abbrev fabRay (a : GenArena (MsgIdx L)) : GenArena (FabIdx L) :=
  prodRay a (arenaKick (siteShiftUnitary (fabAnti L Q k)) a)

variable {L}

/-- The near pointer's displacement is that of the first messenger alone. -/
theorem fab_shift_near (a b : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (fabH2_isHermitian L Q k c) (fabGate L Q k 0) z (prodRay a b) t
      = freeShift (fabricH_isHermitian L Q k c) (famDetProj L Q k) z a t :=
  freeShift_kronecker_one (fabricH_isHermitian L Q k c) (fabricH_isHermitian L Q k c)
    (famDetProj L Q k) z a b t

/-- The far pointer's displacement is that of the second messenger alone. -/
theorem fab_shift_far (a b : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (fabH2_isHermitian L Q k c) (fabGate L Q k 1) z (prodRay a b) t
      = freeShift (fabricH_isHermitian L Q k c) (fabFarDet L Q k) z b t :=
  freeShift_one_kronecker (fabricH_isHermitian L Q k c) (fabricH_isHermitian L Q k c)
    (fabFarDet L Q k) z a b t

end Arena

/-! ### The records at the two places -/

section Main

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **Two places of one fabric, by their records.** The fabric's matrix is the family's
with its part inside the far region multiplied by `c`, `1 ≤ c ≤ 12`. One carrier: two
messengers, each with the fabric's matrix, no term between them; the family's cut packet at
the origin and the same packet moved to the antipode; the family's detector, and the same
detector moved to the antipode with its strength multiplied by `c`; one energy. Write
`T₀ = 6144 Q k − (1536/2225) Q` and `T₁ = 6144 Q k + (384/2875) Q + (192/14375) Q`. The starts
with the carrier's ray turned by a unitary within `1/(10⁹ k)` of the identity and every pointer
within `1/(10¹⁵ k²)` of `(1/12, 0)` have non-zero symplectic volume, and from each of them, as
recorded facts of the one run:

1. the near detector has counted `0` at `T₀` and `1` at `T₁`;
2. the far detector has counted `0` at `T₀/c` and `1` at `T₁/c`;

and for `2 ≤ c`, `T₁/c < T₀`. -/
theorem fabric_two_places_records {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {c : ℝ} (hc1 : 1 ≤ c) (hc12 : c ≤ 12) {N : ℕ}
    (e : FabIdx L ≃ Fin (N + 1)) :
    0 < towerVolume N 1 (turnedStartSet e (fabRay L Q k (Projectivization.mk ℂ (famCutVec L Q k
        0) (famCutVec_ne_zero hk hQ hL 0))) 1
        (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)))
      ∧ (∀ z ∈ turnedStartSet e (fabRay L Q k (Projectivization.mk ℂ (famCutVec L Q k 0)
          (famCutVec_ne_zero hk hQ hL 0))) 1
          (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
        z ∈ (fabReadout L Q k c e).semantics.event
            (TickReadout.startFact (0 : Fin (1 + 1)) (6144 * (Q : ℝ) * k - 1536 / 2225 * Q) 0)
        ∧ z ∈ (fabReadout L Q k c e).semantics.event
            (TickReadout.startFact (0 : Fin (1 + 1)) (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 /
                14375 * Q) 1)
        ∧ z ∈ (fabReadout L Q k c e).semantics.event
            (TickReadout.startFact (1 : Fin (1 + 1)) ((6144 * (Q : ℝ) * k - 1536 / 2225 * Q) / c) 0)
        ∧ z ∈ (fabReadout L Q k c e).semantics.event
            (TickReadout.startFact (1 : Fin (1 + 1)) ((6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192
                / 14375 * Q) / c) 1))
      ∧ (2 ≤ c → (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) / c < (6144 * (Q : ℝ) *
          k - 1536 / 2225 * Q)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQ0 := one_Q_pos hk hQ
  have hc0 : (0 : ℝ) < c := by linarith
  have hQle : (Q : ℝ) ≤ Q * k := by nlinarith
  have hA0 : 0 ≤ (6144 * (Q : ℝ) * k - 1536 / 2225 * Q) := by nlinarith
  have hAC : (6144 * (Q : ℝ) * k - 1536 / 2225 * Q) ≤ (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192
      / 14375 * Q) := by nlinarith
  have hT23 : 6144 * (Q : ℝ) * k + 384 / 2875 * Q ≤ (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 /
      14375 * Q) := by nlinarith
  have hC6 : (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) ≤ 6200 * (Q : ℝ) * k := by
      nlinarith
  have hC0 : 0 ≤ (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) := hA0.trans hAC
  have hA6 : (6144 * (Q : ℝ) * k - 1536 / 2225 * Q) ≤ 6200 * (Q : ℝ) * k := hAC.trans hC6
  have hdiv : ∀ {T : ℝ}, 0 ≤ T → T ≤ 6200 * (Q : ℝ) * k → 0 ≤ T / c ∧ T / c ≤ 6200 * (Q : ℝ) * k :=
    fun h0 h1 => ⟨div_nonneg h0 hc0.le, (div_le_self h0 hc1).trans h1⟩
  obtain ⟨hlo, hhi⟩ := famCut_arenaObs (L := L) hk hQ hL
  have near := place_shift_window (famMsgH_isHermitian L k) (fabricH_isHermitian L Q k c)
    (famDetProj_isHermitian Q k) (famDetProj_mul_self Q k) (norm_famDetProj_le Q k)
    (1 : Matrix.unitaryGroup (MsgIdx L) ℂ)
    (by rw [OneMemClass.coe_one, Matrix.one_mul, Matrix.mul_one]) (c := 1) one_pos
    (famCutVec_ne_zero hk hQ hL 0) (famSrcProj_famCutVec Q k 0) hk hQ0
    (fun s h0 h1 => fab_near_eps hk hQ hL hc1 hc12 h0 h1) hlo hhi
  simp only [OneMemClass.coe_one, star_one, Matrix.mul_one, one_mul, arenaKick_one,
    div_one] at near
  obtain ⟨n1, n2, n3⟩ := near
  obtain ⟨f1, f2, f3⟩ := place_shift_window (famMsgH_isHermitian L k)
    (fabricH_isHermitian L Q k c)
    (famDetProj_isHermitian Q k) (famDetProj_mul_self Q k) (norm_famDetProj_le Q k)
    (siteShiftUnitary (fabAnti L Q k)) (siteShiftOp_commute 2 (famMu k) (fabAnti L Q k))
    hc0 (famCutVec_ne_zero hk hQ hL 0) (famSrcProj_famCutVec Q k 0) hk hQ0
    (fun s h0 h1 => fab_far_eps hk hQ hL hc1 hc12 h0 h1) hlo hhi
  have hr0 : (0 : ℝ) < 1 / (10 ^ 9 * (k : ℝ)) := by positivity
  have hρ0 : (0 : ℝ) < 1 / (10 ^ 15 * (k : ℝ) ^ 2) := by positivity
  have hpos : ∀ (j : ℕ) (x : GenArena (FabIdx L)), 0 ≤ arenaObs (fabGate L Q k j) x := fun j x =>
    arenaObs_proj_nonneg (fabGate_isHermitian Q k j) (fabGate_mul_self Q k j) x
  refine ⟨towerVolume_turnedStartSet_pos e _ 1 hr0 hρ0, ?_, fun hc2 => ?_⟩
  · rintro z ⟨V, hV, θ, hθ, rfl⟩
    have key := fun (j : Fin (1 + 1)) {T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ 6200 * (Q : ℝ) * k) =>
      tower_det_count_slack (norm_fabGate_le Q k) (fabStrength_nonneg Q hc0.le)
        (fabStrength_le Q hc0.le hc12) (by norm_num) (fabH2_isHermitian L Q k c)
        (fabGate_isHermitian Q k) hk hQ e j (hpos j) (fabRay L Q k (Projectivization.mk ℂ
            (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)))
        V hV.le θ hθ hT0 hT
    have eA : ∀ T : ℝ, freeShift (fabH2_isHermitian L Q k c)
          (fabGate L Q k ((0 : Fin (1 + 1)) : ℕ)) (-(fabStrength Q c ((0 : Fin (1 + 1)) : ℕ)))
          (fabRay L Q k (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL
              0))) T
        = freeShift (fabricH_isHermitian L Q k c) (famDetProj L Q k)
            (-(575 / (1152 * (Q : ℝ)))) (Projectivization.mk ℂ (famCutVec L Q k 0)
                (famCutVec_ne_zero hk hQ hL 0)) T := fun T =>
      fab_shift_near Q k c _ _ _ T
    have eC : ∀ T : ℝ, freeShift (fabH2_isHermitian L Q k c)
          (fabGate L Q k ((1 : Fin (1 + 1)) : ℕ)) (-(fabStrength Q c ((1 : Fin (1 + 1)) : ℕ)))
          (fabRay L Q k (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL
              0))) T
        = freeShift (fabricH_isHermitian L Q k c)
            ((siteShiftUnitary (fabAnti L Q k)).val * famDetProj L Q k
              * star (siteShiftUnitary (fabAnti L Q k)).val)
            (-(c * (575 / (1152 * (Q : ℝ)))))
            (arenaKick (siteShiftUnitary (fabAnti L Q k)) (Projectivization.mk ℂ (famCutVec L Q k
                0) (famCutVec_ne_zero hk hQ hL 0))) T := fun T =>
      fab_shift_far Q k c _ _ _ T
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (TickReadout.mem_event_startFact _ _ _ _ _).2
        ((key 0 hA0 hA6).1 ((eA _).le.trans (n1 _ hA0 le_rfl)))
    · exact (TickReadout.mem_event_startFact _ _ _ _ _).2
        ((key 0 hC0 hC6).2 ((n2 _ hT23).trans (eA _).ge)
          ((eA _).le.trans (n3 _ hAC le_rfl)))
    · exact (TickReadout.mem_event_startFact _ _ _ _ _).2
        ((key 1 (hdiv hA0 hA6).1 (hdiv hA0 hA6).2).1
          ((eC _).le.trans (f1 _ hA0 le_rfl)))
    · exact (TickReadout.mem_event_startFact _ _ _ _ _).2
        ((key 1 (hdiv hC0 hC6).1 (hdiv hC0 hC6).2).2 ((f2 _ hT23).trans (eC _).ge)
          ((eC _).le.trans (f3 _ hAC le_rfl)))
  · rw [div_lt_iff₀ hc0]
    have h3 : (0 : ℝ) < Q * k := by positivity
    have h4 : (6143 : ℝ) * (Q * k) ≤ (6144 * (Q : ℝ) * k - 1536 / 2225 * Q) := by nlinarith
    have h5 : (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) ≤ 6145 * ((Q : ℝ) * k) :=
        by nlinarith
    have h6 : 6143 * ((Q : ℝ) * k) * 2 ≤ (6144 * (Q : ℝ) * k - 1536 / 2225 * Q) * c := mul_le_mul
        h4 hc2 (by norm_num) hA0
    linarith

end Main

end CSD.RecordLayer

end
