/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.GraphCone

/-!
# Causal locality on a lattice: an influence exponentially small in the distance

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP0.6;
`specs/operational-spacetime-architecture.md` §9 (L4, L5, L11). No new assumption.

`RecordLayer/AdaptiveNoSignalling.lean` (UD-498) is exact for two factors of a composite.
Two regions of one lattice are coupled through the lattice, and the exact statement fails
(`exists_coupling_changes_local_observable`). What holds is the propagation bound of #439,
with the factor `x^d / d!`, `x = 2 ‖S‖ t`. Here that factor is put in the form the
programme asks for, `‖[A(t), B]‖ ≤ ε(d, t)`, and the three regimes are separated.

* ★★ `pow_div_factorial_le_exp_neg` — `x^d / d! ≤ e^{−d}` once `x e² ≤ d`;
* ★★★ `norm_commutator_le_exp_neg` — **finite-lattice influence**: for an energy that hops
  along a graph, `A` on the sites `X`, `B` on the sites `Y`, `d` steps of growth from `X`
  missing `Y`, and `2 ‖S‖ t e² ≤ d`: `‖[A(t), B]‖ ≤ 2 e^{−d} ‖A‖ ‖B‖`;
* ★★★ `abs_arenaObs_remote_kick_le_exp_neg` — **finite-resolution distinguishability**: under
  the same condition any operation `W` on the sites `Y` (the identity elsewhere) changes
  the expectation of `D` at time `t`, in every state, by at most `2 e^{−d} ‖D‖`; a detector
  that resolves no change below `η > 2 e^{−d} ‖D‖` shows nothing
  (`not_resolved_of_far`);
* ★★ `tendsto_propagation_factor` — **effective causal locality at a fixed time**: for fixed
  `t` the bound tends to `0` as the distance grows.

## The four regimes the programme distinguishes

1. **Finite-lattice influence.** Not zero outside any cone: the bound is positive for every
   `d` and `t > 0`, and nothing here shows the commutator vanishes. Exact commutation holds
   only at `t = 0` (`commute_of_siteSuppG_disjoint`).
2. **Finite-resolution distinguishability.** Outside the cone `d ≥ 2 e² ‖S‖ t` the influence
   is below `2 e^{−d}`, hence below any fixed resolution for large `d`.
3. **Effective causal locality.** The cone has slope `2 e² ‖S‖`, a bound's slope. It is not
   the speed of records: on the torus family that speed is `2J`
   (`RecordLayer/UniversalRecordSpeed.lean`), and `2 e² ‖S‖` is larger. The causal cone of
   the reconstructed metric is the records' cone; this theorem places the influence inside
   a wider one.
4. **Exact locality in a limit.** Not established. It would need a family of lattices with
   the distance in lattice steps growing at fixed physical distance, and the records' cone
   in place of the bound's; the first is immediate from `tendsto_propagation_factor`, the
   second is the open part (UO-32).

## Exact scope

* **For an energy that hops along a graph**, which covers the lattice carriers. The
  measurement couplings, registers, clocks and control mechanisms of a Bell construction
  are covered when they are terms of such an energy supported near their sites; no Bell
  apparatus is built on the lattice here (SP0.3).
* **Relativistic microcausality is not inferred.** These are bounds on a lattice with a
  preferred rest frame; no statement about spacelike separation in the reconstructed
  metric follows without item 4.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #439;
`specs/operational-spacetime-architecture.md` (§9);
`specs/unified-record-spacetime-plan.md` (UD-498, UD-499, UO-32);
`RecordLayer/GraphCone.lean` (`norm_commutator_graph_le`,
`abs_arenaObs_flow_kick_sub_graph_le`, `commute_of_siteSuppG_disjoint`);
`RecordLayer/UniversalRecordSpeed.lean` (`norm_torus_propagator_apply_le`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix NormedSpace Filter
open scoped Matrix.Norms.L2Operator Nat Topology

namespace CSD.RecordLayer

/-- ★★ `x^d / d! ≤ e^{−d}` once `x e² ≤ d`. -/
theorem pow_div_factorial_le_exp_neg {x : ℝ} {d : ℕ} (hx : 0 ≤ x)
    (h : x * Real.exp 2 ≤ d) : x ^ d / (d ! : ℝ) ≤ Real.exp (-(d : ℝ)) := by
  have he : 0 < Real.exp 2 := Real.exp_pos 2
  have h1 : x ≤ d * Real.exp (-2) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ he]
    exact h
  have h2 : x ^ d ≤ (d * Real.exp (-2)) ^ d := pow_le_pow_left₀ hx h1 d
  have h3 : (d * Real.exp (-2)) ^ d = (d : ℝ) ^ d * Real.exp (-2 * d) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  have h4 := Real.pow_div_factorial_le_exp (x := (d : ℝ)) (Nat.cast_nonneg d) d
  have hf : (0 : ℝ) < (d ! : ℝ) := by exact_mod_cast Nat.factorial_pos d
  calc x ^ d / (d ! : ℝ) ≤ (d : ℝ) ^ d * Real.exp (-2 * d) / (d ! : ℝ) := by
        rw [← h3]
        exact div_le_div_of_nonneg_right h2 hf.le
    _ = (d : ℝ) ^ d / (d ! : ℝ) * Real.exp (-2 * d) := by ring
    _ ≤ Real.exp d * Real.exp (-2 * d) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = Real.exp (-(d : ℝ)) := by
        rw [← Real.exp_add]
        ring_nf

variable {n V : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- ★★★ **Finite-lattice influence.** -/
theorem norm_commutator_le_exp_neg {adj : V → V → Prop} {σ : n → V} {S : Matrix n n ℂ}
    (hS : Sᴴ = -S) (hhop : HopsG adj σ S) {X Y : Set V} {A B : Matrix n n ℂ}
    (hA : SiteSuppG σ X A) (hB : SiteSuppG σ Y B) {d : ℕ}
    (hcone : Disjoint (growIterG adj X d) Y) {t : ℝ} (ht : 0 ≤ t)
    (hfar : 2 * ‖S‖ * t * Real.exp 2 ≤ d) :
    ‖heisenbergFlow S t A * B - B * heisenbergFlow S t A‖
      ≤ 2 * Real.exp (-(d : ℝ)) * ‖A‖ * ‖B‖ := by
  refine (norm_commutator_graph_le hS hhop hA hB hcone ht).trans ?_
  have h := pow_div_factorial_le_exp_neg (x := 2 * ‖S‖ * t) (d := d) (by positivity) hfar
  gcongr

/-- ★★★ **Finite-resolution distinguishability.** -/
theorem abs_arenaObs_remote_kick_le_exp_neg {adj : V → V → Prop} {σ : n → V}
    {S : Matrix n n ℂ} (hS : Sᴴ = -S) (hhop : HopsG adj σ S) {X Y : Set V}
    {D : Matrix n n ℂ} (hD : SiteSuppG σ X D) {W : Matrix.unitaryGroup n ℂ}
    (hW : IdOffG σ Y W.val) {d : ℕ} (hcone : Disjoint (growIterG adj X d) Y) {t : ℝ}
    (ht : 0 ≤ t) (hfar : 2 * ‖S‖ * t * Real.exp 2 ≤ d) {U : Matrix.unitaryGroup n ℂ}
    (hU : U.val = exp (t • S)) (p : GenArena n) :
    |arenaObs D (arenaKick U (arenaKick W p)) - arenaObs D (arenaKick U p)|
      ≤ 2 * Real.exp (-(d : ℝ)) * ‖D‖ := by
  refine (abs_arenaObs_flow_kick_sub_graph_le hS hhop hD hW hcone ht hU p).trans ?_
  have h := pow_div_factorial_le_exp_neg (x := 2 * ‖S‖ * t) (d := d) (by positivity) hfar
  gcongr

/-- A detector that resolves no change below `η` shows nothing of a far operation. -/
theorem not_resolved_of_far {adj : V → V → Prop} {σ : n → V}
    {S : Matrix n n ℂ} (hS : Sᴴ = -S) (hhop : HopsG adj σ S) {X Y : Set V}
    {D : Matrix n n ℂ} (hD : SiteSuppG σ X D) {W : Matrix.unitaryGroup n ℂ}
    (hW : IdOffG σ Y W.val) {d : ℕ} (hcone : Disjoint (growIterG adj X d) Y) {t : ℝ}
    (ht : 0 ≤ t) (hfar : 2 * ‖S‖ * t * Real.exp 2 ≤ d) {U : Matrix.unitaryGroup n ℂ}
    (hU : U.val = exp (t • S)) (p : GenArena n) {η : ℝ}
    (hη : 2 * Real.exp (-(d : ℝ)) * ‖D‖ < η) :
    |arenaObs D (arenaKick U (arenaKick W p)) - arenaObs D (arenaKick U p)| < η :=
  (abs_arenaObs_remote_kick_le_exp_neg hS hhop hD hW hcone ht hfar hU p).trans_lt hη

/-- ★★ **At a fixed time the bound tends to `0` as the distance grows.** -/
theorem tendsto_propagation_factor (x C : ℝ) :
    Tendsto (fun d : ℕ => 2 * (x ^ d / (d ! : ℝ)) * C) atTop (𝓝 0) := by
  have h := FloorSemiring.tendsto_pow_div_factorial_atTop x
  have h2 := (h.const_mul 2).mul_const C
  simpa using h2

end CSD.RecordLayer

end
