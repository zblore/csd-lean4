/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordConeOrder
public import CsdLean4.RecordLayer.TorusConeRecord

/-!
# The sharp cone at a fixed tolerance

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), item M6 of
`specs/lorentzian-causality-programme.md` §7; BACKLOG #449, #447; obligation UO-32 and the
notion L11 of `specs/operational-spacetime-architecture.md` §9. No new assumption.

**What was there** (the survey is §23 of the specification).

* On a ring: outside every cone of speed `2|J| + ε` the response to a local kick is at most
  a constant times `exp(−κ t)`, `κ = coneRate J ε · ε/2`
  (`abs_arenaObs_dirac_kick_sub_le_of_outside`, `RecordLayer/SharpDiracCone.lean`).
* On the torus, round: the response and the commutator at a distance, with a tail
  `exp(−λ m)` for a margin `m` at a fixed `λ` (`abs_arenaObs_kick_sub_outside_cone`,
  `norm_commutator_torus_dir_le`, `RecordLayer/RecordConeOrder.lean`).
* For records: `torus_confined_messenger_record` (`RecordLayer/TorusConeRecord.lean`): no
  preparation confined to the source is recorded before `t₀`; the family's messenger is
  recorded by `t₁`; the detector's distance over `t₀` and over `t₁` is within `1/(200 k)` of
  the cone's rate. And `torus_one_arena_rates_tendsto`: the readings tend to `2J`.

So both halves of UO-32 were already in one statement for the records of the family. What
was missing: the round statement on the torus with the tail falling in the flow time at a
fixed excess of speed, a statement with a tolerance chosen first, and the record statement
read at a tolerance.

**What is here.**

* ★★★ `abs_arenaObs_kick_sub_torus_outside_faster` — **round, on the torus, outside every
  faster cone**: if the reading's site is at distance at least `(2|J| + ε) u + ρ` from a
  kick within `ρ` of `c`, the response is at most `4 ‖D‖ exp(−κ u)`;
* ★★★ `norm_commutator_torus_outside_faster` — the same for the commutator of an observable
  carried for the time `u` with an observable at a separation of at least `(2|J| + ε) u`
  along a direction: at most `2 ‖D‖ ‖B‖ exp(−κ u)`;
* `microTime`, `two_mul_exp_neg_le_of_microTime_le`;
* ★★★ `norm_commutator_torus_le_of_microTime_le` — **the commutator at a tolerance**: for
  every `η > 0`, after the flow time `microTime J ε η`, which depends on `J`, `ε`, `η` only,
  the commutator at a separation of at least `(2|J| + ε) u` is at most `η ‖D‖ ‖B‖`, on every
  torus, for every Clifford family and rest energy;
* ★★★ `torus_record_cone_at_tolerance` — **the record's cone at a tolerance**: for every
  `ε > 0` there is `k₀` such that for every member of the family with `k ≥ k₀` the
  statement of `torus_confined_messenger_record` holds with both ends of the record's
  window within `ε` of the rate `2J`.

## What this establishes

For L11: at a separation that grows faster than the cone, by any fixed fraction, the
commutator falls below any chosen tolerance after a flow time that does not depend on the
lattice. So the influence outside the cone is not only bounded: it vanishes as the scale
grows, and the cone is the one of the speed `2|J|`. For UO-32: the record's window is the
cone's at every tolerance, along the family.

## Exact scope

* **A faster cone, not the cone itself.** The statements are for separations of at least
  `(2|J| + ε) u`, every `ε > 0`; `κ` tends to zero with `ε`, so nothing is said on the cone.
* **The lattice has a rest frame.** The commutator statement is in the lattice's frame and
  is not a statement about observers in relative motion.
* **`torus_record_cone_at_tolerance` is the existing theorem read at a tolerance**: one
  direction (the first axis), one distance `24576 Q k`, the arrival for the family's one
  messenger, the lower end for every confined preparation. Nothing new is estimated there.
* **The commutator at a tolerance is along one direction** of non-negative components; the
  round statement is the response's.
* **Flow times** (UA-7); the hop is supplied (UA-8).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #447;
`specs/lorentzian-causality-programme.md` (§7 M6, §23);
`specs/operational-spacetime-architecture.md` (§9, L4, L5, L11);
`specs/unified-record-spacetime-plan.md` (UA-7, UA-8, UO-32, UD-372, UD-384, UD-544, UD-560);
`RecordLayer/SharpDiracCone.lean` (`coneRate`, `coneRate_pos`, `two_mul_sinh_coneRate_le`,
`abs_arenaObs_dirac_kick_sub_le_of_outside`); `RecordLayer/RecordConeOrder.lean`
(`abs_arenaObs_kick_sub_torus_le`, `norm_commutator_torus_dir_le`, `siteDist`,
`coordWeightAt`); `RecordLayer/TorusConeRecord.lean` (`torus_confined_messenger_record`);
`RecordLayer/TorusOneArenaLimit.lean` (`torus_one_arena_rates_tendsto`);
`RecordLayer/EmergentMicrocausality.lean` (the bound of UD-499).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Outside every faster cone, on the torus -/

section Torus

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★★★ **Round, on the torus, outside every faster cone.** A kick within `ρ` of `c`; a
reading on the site `x` at distance at least `(2|J| + ε) u + ρ` from `c`: after the flow
time `u` the response is at most `4 ‖D‖ exp(−κ u)`, `κ = coneRate J ε · ε/2`. -/
theorem abs_arenaObs_kick_sub_torus_outside_faster (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {Y : Set (ι → ZMod L)}
    {D : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ} (hD : SiteSuppG Prod.fst {x} D)
    {W : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ} (hW : IdOffG Prod.fst Y W.val)
    {ε ρ : ℝ} (hε : 0 < ε) (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) {u : ℝ} (hu : 0 ≤ u)
    (hout : (2 * |J| + ε) * u + ρ ≤ siteDist L c x)
    {U : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ}
    (hU : U.val = exp (u • ((-Complex.I) • latticeDiracHam (L := L) α β J μ)))
    (p : GenArena ((ι → ZMod L) × S)) :
    |arenaObs D (arenaKick U (arenaKick W p)) - arenaObs D (arenaKick U p)|
      ≤ 4 * ‖D‖ * Real.exp (-(coneRate J ε * ε / 2) * u) := by
  have hl := coneRate_pos J hε
  refine (abs_arenaObs_kick_sub_torus_le h J μ c x hD hW hl.le hY hu hU p).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  have h1 := mul_le_mul_of_nonneg_right (two_mul_sinh_coneRate_le J hε) hu
  have h2 := mul_le_mul_of_nonneg_left hout hl.le
  nlinarith

/-- ★★★ **The commutator outside every faster cone.** `D` on `X`, `B` on `Y`, separated by at
least `(2|J| + ε) u` along a direction `n`: the commutator of `D` carried for the time `u`
with `B` has norm at most `2 ‖D‖ ‖B‖ exp(−κ u)`. -/
theorem norm_commutator_torus_outside_faster (h : IsCliffordFamily α β) (J μ : ℝ)
    {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i) (hn1 : ∑ i, n i ^ 2 ≤ 1) (c : ι → ZMod L)
    {X Y : Set (ι → ZMod L)} {D B : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ}
    (hD : SiteSuppG Prod.fst X D) (hB : SiteSuppG Prod.fst Y B) {ε rX rY : ℝ} (hε : 0 < ε)
    (hX : ∀ x ∈ X, rX ≤ coordWeightAt L n c x) (hY : ∀ y ∈ Y, coordWeightAt L n c y ≤ rY)
    {u : ℝ} (hu : 0 ≤ u) (hsep : (2 * |J| + ε) * u ≤ rX - rY) :
    ‖heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) u D * B
        - B * heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) u D‖
      ≤ 2 * ‖D‖ * ‖B‖ * Real.exp (-(coneRate J ε * ε / 2) * u) := by
  have hl := coneRate_pos J hε
  refine (norm_commutator_torus_dir_le h J μ hn hn1 c hD hB hl.le hX hY hu).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 := mul_le_mul_of_nonneg_right (two_mul_sinh_coneRate_le J hε) hu
  have h2 := mul_le_mul_of_nonneg_left hsep hl.le
  nlinarith

/-- **The flow time after which the tail is below `η`**: it depends on the hop, the excess
of speed and the tolerance only. -/
def microTime (J ε η : ℝ) : ℝ := max 0 (Real.log (2 / η) / (coneRate J ε * ε / 2))

theorem microTime_nonneg (J ε η : ℝ) : 0 ≤ microTime J ε η := le_max_left _ _

theorem two_mul_exp_neg_le_of_microTime_le {J ε η u : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hu : microTime J ε η ≤ u) : 2 * Real.exp (-(coneRate J ε * ε / 2) * u) ≤ η := by
  have hκ : 0 < coneRate J ε * ε / 2 := by
    have := coneRate_pos J hε
    positivity
  have h1 : Real.log (2 / η) / (coneRate J ε * ε / 2) ≤ u := (le_max_right _ _).trans hu
  rw [div_le_iff₀ hκ] at h1
  have h2 : Real.exp (-(coneRate J ε * ε / 2) * u) ≤ Real.exp (-Real.log (2 / η)) :=
    Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at h2
  have h3 : 2 * (2 / η)⁻¹ = η := by
    field_simp
  linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)]

/-- ★★★ **The commutator at a tolerance.** For every `η > 0`: once the flow time is at least
`microTime J ε η`, the commutator at a separation of at least `(2|J| + ε) u` is at most
`η ‖D‖ ‖B‖`. The time does not depend on the torus, the Clifford family, the rest energy or
the observables. -/
theorem norm_commutator_torus_le_of_microTime_le (h : IsCliffordFamily α β) (J μ : ℝ)
    {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i) (hn1 : ∑ i, n i ^ 2 ≤ 1) (c : ι → ZMod L)
    {X Y : Set (ι → ZMod L)} {D B : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ}
    (hD : SiteSuppG Prod.fst X D) (hB : SiteSuppG Prod.fst Y B) {ε η rX rY : ℝ} (hε : 0 < ε)
    (hη : 0 < η) (hX : ∀ x ∈ X, rX ≤ coordWeightAt L n c x)
    (hY : ∀ y ∈ Y, coordWeightAt L n c y ≤ rY) {u : ℝ} (hu : microTime J ε η ≤ u)
    (hsep : (2 * |J| + ε) * u ≤ rX - rY) :
    ‖heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) u D * B
        - B * heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) u D‖
      ≤ η * ‖D‖ * ‖B‖ := by
  have hu0 : 0 ≤ u := (microTime_nonneg J ε η).trans hu
  refine (norm_commutator_torus_outside_faster h J μ hn hn1 c hD hB hε hX hY hu0 hsep).trans ?_
  have h1 := two_mul_exp_neg_le_of_microTime_le hε hη hu
  have h2 : 0 ≤ ‖D‖ * ‖B‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

end Torus

/-! ### The record's cone at a tolerance -/

section Record

variable {L : ℕ} [NeZero L]

theorem exists_nat_inv_le {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → 1 / (200 * (k : ℝ)) ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (200 * ε))
  refine ⟨m + 1, by omega, fun k hk => ?_⟩
  have hk' : ((m : ℝ) + 1) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hm0 : 0 < 1 / (200 * ε) := by positivity
  rw [div_le_iff₀ (by positivity)]
  have h1 : 1 / (200 * ε) < k := by linarith
  rw [div_lt_iff₀ (by positivity)] at h1
  nlinarith

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The record's cone at a tolerance.** For every `ε > 0` there is `k₀` such that for
every member `(Q, k)` of the family with `k ≥ k₀`: no preparation confined to the source box
is recorded at the detector before `t₀`; the family's messenger is recorded there in the
window `[t₀, t₁]`, from open sets of starts; and the detector's distance `24576 Q k` over
`t₀`, and over `t₁`, is within `ε` of `2 · 2`, the rate `2J` of the cone. -/
theorem torus_record_cone_at_tolerance {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ {Q k : ℕ} (hk : 1 ≤ k), k₀ ≤ k → ∀ (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
      (hL : L = 65536 * Q * k) {N : ℕ} (e : DetIdx L ≃ Fin (N + 1)) (q : GenArena (Fin 1)),
      (∀ (v : EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))) (hv : v ≠ 0),
          Matrix.toEuclideanLin (famSrcProj L k) v = v →
          coneStart e (prodRay (Projectivization.mk ℂ v hv) q)
            ∈ (coneReadout L Q k e).semantics.event
              (TickReadout.startFact (1 : Fin 3)
                ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) 0))
        ∧ |24576 * (Q : ℝ) * k / ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) - 2 * 2| ≤ ε
        ∧ |24576 * (Q : ℝ) * k / (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q)
            - 2 * 2| ≤ ε
        ∧ ∃ U V : Set (TriSigma N), IsOpen U ∧ IsOpen V
          ∧ (coneStart e (prodRay (Projectivization.mk ℂ (famCutVec L Q k 0)
              (famCutVec_ne_zero hk hQ hL 0)) q)) ∈ U
          ∧ (coneStart e (prodRay (Projectivization.mk ℂ (famVec L Q k 1)
              (famVec_ne_zero hk hQ hL 1)) q)) ∈ V
          ∧ ∀ z ∈ U, ∀ z' ∈ V,
            (coneReadout L Q k e).RecordArrives (1 : Fin 3) z z'
              ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
              (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) := by
  obtain ⟨k₀, hk₀, hk₀'⟩ := exists_nat_inv_le hε
  refine ⟨k₀, hk₀, fun {Q k} hk hkk hQ hL {N} e q => ?_⟩
  obtain ⟨h1, h2, h3, U, V, hU, hV, hzU, hzV, hUV⟩ :=
    torus_confined_messenger_record hk hQ hL e q
  exact ⟨h1, h2.trans (hk₀' k hkk), h3.trans (hk₀' k hkk), U, V, hU, hV, hzU, hzV,
    fun z hz z' hz' => (hUV z hz z' hz').1⟩

end Record

end CSD.RecordLayer

end
