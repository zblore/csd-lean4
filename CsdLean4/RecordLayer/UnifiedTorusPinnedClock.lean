/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusGate
public import CsdLean4.RecordLayer.UnifiedReleasedReadingOpen

/-!
# A clock at a site of the torus reads the arrival of a messenger from any direction

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, second brick: statement S1 of
[`specs/unified-m7-feasibility.md`](../../specs/unified-m7-feasibility.md) §5, obligations
UO-17 and UO-29, link L3 of the skeleton for `d ≥ 2`. No new assumption: the clock is the
two-level clock of UD-288 at a site, with no hopping, as in UD-289 (the note under UA-22
(d)); the gate is the coincidence gate of UA-18 (c).

`RecordLayer/UnifiedTorusGate.lean` reads a messenger's arrival on the torus from two
hypotheses on the second carrier: its swing and its place. This module meets both, exactly,
for a two-level clock that sits at one site.

* `siteAngleD`, `mem_torusArcBox_siteAngleD` — a site is in every box about its own angles;
* ★ `tickClock_swing` — the clock's accumulated reading: `−2z ∫₀ᵗ ⟨Y⟩ = (−2z/R)(1 − cos R t)`,
  with no error;
* `norm_tickClockY_le_one`, `abs_arenaObs_siteSel_const_mul_le`,
  ★ `one_sub_sum_arenaObs_siteSel_const` — a carrier whose every index is at the site `y₀`
  has no weight outside a set that holds `y₀`;
* ★★★ `torus_tickClock_reading` — **one observer's reading on the torus, with no
  hypothesis on the clock.** A flat messenger packet with `μ > 0`, started at the origin,
  and a tick clock of rate `R` at the site `y₀`, the pointer's profile derivative `−R/8` and
  start `1/12`: if the messenger's predicted angle is more than `w i + 2δ i` from the
  clock's on some axis up to `t_a` and within `w i − 2δ i` on every axis on `[t_b, t_c]`,
  and the messenger's tail `ε` has `(R/4) ε t_a < 1/12` and `(R/4) ε (t_c − t_b) ≤ 1/6`,
  then at every flow time of `[t_b, t_c]` the pointer has a tick count `N` with
  `|2π N − R t_a| ≤ 2π ((3R/4)(t_b − t_a) + 7/2)`;
* ★★★ `torus_tickClock_aimed_time` — the same for a messenger aimed at the clock, with the
  conditions as inequalities on the times, and the count as a time:
  `|N (2π/R) − t_a| ≤ (3π/2)(t_b − t_a) + 7π/R`.

## Exact scope

* **One observer, one arrival.** No spatial coordinate is read: that needs `d + 1`
  observers. Their run on one arena and the position from the counts are owed.
* **The clock does not hop.** It is a two-level system at one site, the idealisation of
  UA-19 (iv) (a carrier of infinite mass). It cannot move, so it serves a resting observer
  only, and it is not the device of UA-12 that a moving observer carries. A clock packet of
  the lattice Dirac field at rest on the torus is not built.
* **No values.** The messenger's tail `flatTailD` at `t_c` is not shown to be below the
  `ε` the two smallness conditions need for any window and lattice, and no pointer profile
  with derivative `−R/8` at a zero is exhibited here (the ring's `scaledTrainF` has one).
* **The reading is of `t_a`.** It is the last flow time at which the messenger's box is
  still apart from the clock on one axis, before the kinematic arrival time `T` by at least
  `(w + 2δ)/|c|` on that axis. That `t_a` times a speed is the clock's distance from the
  origin, with an error, is not stated.
* **The messenger is aimed by hypothesis**, `μ > 0`, started at the origin; the lattice's
  direction term (UD-207) is inside `groupVelD`.
* **The window closes** when the messenger has passed (UA-18 (e)). **The fibres where both
  profiles vanish, from a product ray** (UA-18 (b)). All times are flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-18, UA-19, UA-22 (d), UO-17, UO-29, UD-288,
UD-289, UD-313, UD-314); `specs/unified-m7-feasibility.md` (§5 S1);
`RecordLayer/UnifiedTorusGate.lean` (`torus_gate_reading`, `torus_aimed_reading`,
`torusArcBox`, `sum_arenaObs_siteSel_eq_siteSetProj`);
`RecordLayer/UnifiedReleasedReading.lean` (`tickClockH`, `tickClockY`, `tickClockVec`,
`arenaObs_tickClockY`); `RecordLayer/UnifiedReleasedReadingOpen.lean`
(`abs_arenaObs_le_norm`, `tickClockY_conjTranspose_mul_self`);
`RecordLayer/RadarTrilateration.lean` (`trilateration_stable`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The clock's swing, exactly -/

/-- ★ **The tick clock's accumulated reading**: `−2z ∫₀ᵗ sin(R s) ds = (−2z/R)(1 − cos R t)`. -/
theorem tickClock_swing {R : ℝ} (hR : R ≠ 0) (z t : ℝ) :
    -2 * z * (∫ s in (0 : ℝ)..t, arenaObs tickClockY
        (arenaKick (idxFreeU (tickClockH_isHermitian R) s)
          (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)))
      = -2 * z / R * (1 - Real.cos (R * t)) := by
  simp only [arenaObs_tickClockY]
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hR, integral_sin,
    mul_zero, Real.cos_zero, smul_eq_mul]
  field_simp

/-- The clock's observable has operator norm at most `1`. -/
theorem norm_tickClockY_le_one : ‖tickClockY‖ ≤ 1 :=
  l2_opNorm_le_one_of_conjTranspose_mul_self tickClockY_conjTranspose_mul_self

/-! ### A carrier at one site -/

section Const

variable {κ V : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq V]

/-- For a carrier whose every index is at the site `y₀`, an operator of norm at most `1` is
bounded site by site. -/
theorem abs_arenaObs_siteSel_const_mul_le [Nonempty κ] (y₀ : V) {Y : Matrix κ κ ℂ}
    (hY : ‖Y‖ ≤ 1) (s' : V) (q : GenArena κ) :
    |arenaObs (siteSel (fun _ : κ => y₀) s' * Y) q|
      ≤ arenaObs (siteSel (fun _ : κ => y₀) s') q := by
  by_cases h : y₀ = s'
  · have e : siteSel (fun _ : κ => y₀) s' = 1 := by
      rw [siteSel]
      simp [h]
    rw [e, one_mul, arenaObs_one]
    exact (abs_arenaObs_le_norm Y q).trans hY
  · have e : siteSel (fun _ : κ => y₀) s' = 0 := by
      rw [siteSel]
      simp [h]
    rw [e, zero_mul, arenaObs_zero']
    simp

/-- ★ **A carrier at one site has no weight outside a set that holds the site.** -/
theorem one_sub_sum_arenaObs_siteSel_const (y₀ : V) {A : Finset V} (hy : y₀ ∈ A)
    (q : GenArena κ) :
    1 - ∑ k ∈ A, arenaObs (siteSel (fun _ : κ => y₀) k) q = 0 := by
  classical
  rw [sum_arenaObs_siteSel_eq_siteSetProj, arenaObs_siteSetProj]
  simp only [Finset.mem_coe, hy, ite_true]
  rw [momentMap_sum_eq_one]
  ring

end Const

/-! ### The site's own angles -/

section Angle

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L]

/-- **The angles of a site of the torus**: `2π y₀ i / L` on the axis `i`. -/
def siteAngleD (y₀ : ι → ZMod L) : ι → ℝ := fun i => 2 * Real.pi * (y₀ i).val / L

/-- A site is in every box of arcs about its own angles. -/
theorem mem_torusArcBox_siteAngleD (y₀ : ι → ZMod L) {δ : ι → ℝ}
    (hγ : ∀ i, Real.cos (δ i) < 1) : y₀ ∈ torusArcBox L (siteAngleD y₀) δ := by
  rw [mem_torusArcBox]
  intro i
  rw [mem_ringArc, siteAngleD, sub_self, Real.cos_zero]
  exact hγ i

end Angle

/-! ### The reading -/

section Reading

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} {a : ℕ}
  (e₁ : (ι → ZMod L) × S ≃ Fin (a + 1)) {f g : ℝ → ℝ}
  {G₁ : Matrix (((ι → ZMod L) × S) × Fin 2) (((ι → ZMod L) × S) × Fin 2) ℂ}

/-- ★★★ **One observer's reading on the torus.** A flat messenger packet of the lattice Dirac
field with `μ > 0`, started at the origin, and a two-level clock of rate `R` at the site
`y₀`, which lies in the box about the angles `y`; the last pointer coupled to the gate "not
within `w i` on every axis" times the clock's quadrature, with profile derivative `−R/8` at
its conserved angle and start `1/12`, on a fibre where both profiles vanish. If the
messenger's predicted angle `(2π/L) v_i s` is more than `w i + 2δ i` from `y i` on some axis
at every flow time up to `t_a` and within `w i − 2δ i` on every axis on `[t_b, t_c]`, and
the messenger's tail at `t_c` is at most `ε` with `(R/4) ε t_a < 1/12` and
`(R/4) ε (t_c − t_b) ≤ 1/6`, then at every flow time of `[t_b, t_c]` the pointer has a tick
count `N` with `|2π N − R t_a| ≤ 2π ((3R/4)(t_b − t_a) + 7/2)`. -/
theorem torus_tickClock_reading (h : IsCliffordFamily α β) {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀)
    (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) (hG₁ : G₁.IsHermitian)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j)
    (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ) {wk : ι → ℝ} (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j)
    (hp : (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
      (unitAmpD L J μ (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0) {R : ℝ} (hR : 0 < R)
    (hz : hg.deriv_periodic.lift ψ.2 = -R / 8) (hψ1 : rep ψ.1 = 1 / 12)
    (y₀ : ι → ZMod L) {w δ y : ι → ℝ} (hy₀ : y₀ ∈ torusArcBox L y δ) (hδ : ∀ i, 0 ≤ δ i)
    (hγ : ∀ i, Real.cos (δ i) < 1) (hw : ∀ i, 2 * δ i ≤ w i)
    (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi) {ε ta tb tc : ℝ} (hε0 : 0 ≤ ε)
    (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ i)) tc ≤ ε) (hta : 0 ≤ ta)
    (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s - y i) < Real.cos (w i + 2 * δ i))
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i,
      Real.cos (w i - 2 * δ i) ≤ Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s - y i))
    (hsmall : R / 4 * ε * (tc - tb) ≤ 1 / 6) (hη : R / 4 * ε * ta < 1 / 12) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun t => coincFlow e₁ (Equiv.refl (Fin 2)) (latticeDiracHam (L := L) α β J μ)
            (tickClockH R) G₁
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) (fun _ : Fin 2 => y₀)
              (fun k k' => ¬ torusNear L w k k') tickClockY) hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ hp)
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - R * ta|
            ≤ 2 * Real.pi * (3 * R / 4 * (tb - ta) + 7 / 2) := by
  have hzabs : |hg.deriv_periodic.lift ψ.2| = R / 8 := by
    rw [hz, show -R / 8 = -(R / 8) by ring, abs_neg, abs_of_pos (by positivity)]
  have hA : -2 * hg.deriv_periodic.lift ψ.2 / R = 1 / 4 := by
    rw [hz]
    field_simp
    ring
  have H := torus_gate_reading e₁ (Equiv.refl (Fin 2)) (fun _ : Fin 2 => y₀) h he hn hμ
    (tickClockH_isHermitian R) hG₁ tickClockY_isHermitian (fun i j hij => absurd rfl hij)
    (fun s' q => abs_arenaObs_siteSel_const_mul_le y₀ norm_tickClockY_le_one s' q)
    hf hg hc hcg lo hN hNL k₀ hwk0 hwk hp
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero) hθ hψ hδ hγ hw hwπ
    (R := R) (A := 1 / 4) (δ₀ := 0) (ε := ε) (εc := 0) (ta := ta) (tb := tb) (tc := tc) hR
    (by norm_num) le_rfl hε0 (by linarith) hta hab hbc
    (fun t _ _ => by
      rw [tickClock_swing hR.ne', hA, sub_self, abs_zero])
    (fun s _ _ => (one_sub_sum_arenaObs_siteSel_const y₀ hy₀ _).le)
    hapart hnear
    (by rw [hzabs]; linarith) (by rw [hzabs, hψ1]; linarith) (by rw [hzabs, hψ1]; linarith)
    (by rw [hzabs, hψ1]; linarith) (by rw [hzabs, hψ1]; linarith)
  intro t hbt htc
  obtain ⟨N, hN', hb⟩ := H t hbt htc
  refine ⟨N, hN', hb.trans (le_of_eq ?_)⟩
  rw [hzabs]
  ring

/-- ★★★ **The count of a messenger aimed at the clock, as a time.** As
`torus_tickClock_reading`, with the clock's site within `δ i` on every axis of the angles
`(2π/L) v_i T` that the messenger's box reaches at the flow time `T`. On one axis `i₀` the
messenger is still more than `w + 2δ` away at `t_a` and less than `2π − (w + 2δ)` away at the
start; on every axis it is within `w − 2δ` at `t_b` and at `t_c`. Then at every flow time of
`[t_b, t_c]` the pointer has a tick count `N`, and `N` ticks of `2π/R` are within
`(3π/2)(t_b − t_a) + 7π/R` of `t_a`. -/
theorem torus_tickClock_aimed_time (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ)
    (hG₁ : G₁.IsHermitian) (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (lo : ι → ℤ) {Nw : ι → ℕ}
    (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ) {wk : ι → ℝ}
    (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j)
    (hp : (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
      (unitAmpD L J μ (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0) {R : ℝ} (hR : 0 < R)
    (hz : hg.deriv_periodic.lift ψ.2 = -R / 8) (hψ1 : rep ψ.1 = 1 / 12)
    (y₀ : ι → ZMod L) {w δ : ι → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hγ : ∀ i, Real.cos (δ i) < 1)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi) {ε ta tb tc T : ℝ}
    (haim : ∀ i, Real.cos (δ i)
      < Real.cos (2 * Real.pi * (y₀ i).val / L - 2 * Real.pi / L * groupVelD J μ k₀ i * T))
    (hε0 : 0 ≤ ε) (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ i)) tc ≤ ε)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbT : tb ≤ T) (hTc : T ≤ tc) {i₀ : ι}
    (hfar : w i₀ + 2 * δ i₀ < |2 * Real.pi / L * groupVelD J μ k₀ i₀| * (T - ta))
    (hwrap : |2 * Real.pi / L * groupVelD J μ k₀ i₀| * T
      < 2 * Real.pi - (w i₀ + 2 * δ i₀))
    (hin : ∀ i, |2 * Real.pi / L * groupVelD J μ k₀ i| * (T - tb) ≤ w i - 2 * δ i)
    (hout : ∀ i, |2 * Real.pi / L * groupVelD J μ k₀ i| * (tc - T) ≤ w i - 2 * δ i)
    (hsmall : R / 4 * ε * (tc - tb) ≤ 1 / 6) (hη : R / 4 * ε * ta < 1 / 12) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun t => coincFlow e₁ (Equiv.refl (Fin 2)) (latticeDiracHam (L := L) α β J μ)
            (tickClockH R) G₁
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) (fun _ : Fin 2 => y₀)
              (fun k k' => ¬ torusNear L w k k') tickClockY) hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ hp)
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi / R) - ta|
            ≤ 3 * Real.pi / 2 * (tb - ta) + 7 * Real.pi / R := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hδ i, hw i]
  have hy₀ : y₀ ∈ torusArcBox L (fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * T) δ := by
    rw [mem_torusArcBox]
    intro i
    rw [mem_ringArc]
    exact haim i
  have H := torus_tickClock_reading e₁ (G₁ := G₁) h he hn hμ hG₁ hf hg hc hcg lo hN hNL k₀
    hwk0 hwk hp hθ hψ hR hz hψ1 y₀ hy₀ hδ hγ hw hwπ hε0 hε hta hab (hbT.trans hTc)
    (fun s hs0 hs => ⟨i₀, by
      have hc0 : 0 ≤ |2 * Real.pi / L * groupVelD J μ k₀ i₀| := abs_nonneg _
      have hsT : s ≤ T := hs.trans (hab.trans hbT)
      have habs : |s - T| = T - s := by
        rw [abs_sub_comm, abs_of_nonneg (show (0 : ℝ) ≤ T - s by linarith)]
      have m1 : |2 * Real.pi / L * groupVelD J μ k₀ i₀| * (T - ta)
          ≤ |2 * Real.pi / L * groupVelD J μ k₀ i₀| * (T - s) :=
        mul_le_mul_of_nonneg_left (show T - ta ≤ T - s by linarith) hc0
      have m2 : |2 * Real.pi / L * groupVelD J μ k₀ i₀| * (T - s)
          ≤ |2 * Real.pi / L * groupVelD J μ k₀ i₀| * T :=
        mul_le_mul_of_nonneg_left (show T - s ≤ T by linarith) hc0
      exact cos_aimed_lt_cos (by linarith [hδ i₀, hw0 i₀]) (by rw [habs]; linarith)
        (by rw [habs]; linarith)⟩)
    (fun s hbs hs i => by
      have hc0 : 0 ≤ |2 * Real.pi / L * groupVelD J μ k₀ i| := abs_nonneg _
      refine cos_le_cos_aimed (by linarith [hδ i, hwπ i]) ?_
      rcases le_total s T with hsT | hsT
      · rw [abs_sub_comm, abs_of_nonneg (show (0 : ℝ) ≤ T - s by linarith)]
        exact (mul_le_mul_of_nonneg_left (show T - s ≤ T - tb by linarith) hc0).trans (hin i)
      · rw [abs_of_nonneg (show (0 : ℝ) ≤ s - T by linarith)]
        exact (mul_le_mul_of_nonneg_left (show s - T ≤ tc - T by linarith) hc0).trans
          (hout i))
    hsmall hη
  intro t hbt htc
  obtain ⟨N, hN', hb⟩ := H t hbt htc
  refine ⟨N, hN', ?_⟩
  have hπ := Real.pi_pos
  have e : (N : ℝ) * (2 * Real.pi / R) - ta = ((N : ℝ) * (2 * Real.pi) - R * ta) / R := by
    field_simp
  rw [e, abs_div, abs_of_pos hR, div_le_iff₀ hR]
  refine hb.trans (le_of_eq ?_)
  field_simp
  ring

end Reading

end CSD.RecordLayer

end
