/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusRestFamily
public import CsdLean4.RecordLayer.MasslessArrivalWindow
public import CsdLean4.RecordLayer.UnifiedTriCarrier

/-!
# On the torus family a remote record is made at the cone's rate

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS6 ("The limiting speed of
physical information"), Tasks B and C on the common family; obligation UO-32, the lower half
on the torus family. No new assumption.

`RecordLayer/TorusRoundCone.lean` bounds the propagator of the family's carrier
`latticeDiracHam … 2 μ` at the rate `2 J = 4` in every direction. Here a record is made at
that rate, on the same carrier, at a distance from the place where the messenger starts.

A detector carrier with one level is placed at the site `sv Q k`, `3 sv = 4 τ n̂_j`, at
`4 τ Q k` sites from the origin. A pointer of strength `z` is coupled to the projector "the
messenger is within `π/(20000 k)` of the detector on every axis". Two preparations: the
family's messenger `j`, which is aimed at the detector, and the messenger `j'`, which does
not move along the axis `i₀`.

## What is proved

* `torus_aimed_gate_obs` — a flat packet aimed at a fixed site: the projector's expectation
  is at most `ε` up to `t_a` and at least `1 − ε` on `[t_b, t_c]`;
* `torus_family_aimed_obs`, `torus_family_missed_obs` — the two on the family: the aimed
  messenger, with `T = τ Q k`, `t_a = T − T/(5900 k)`, `t_b, t_c = T ∓ T/(46000 k)`,
  `ε = 1/(10⁶ k)`; the other messenger, at most `ε` up to `7000 Q k`;
* `detectSet_nonempty_of_weights`;
* `famRecordResponse` — the difference of the pointer's displacements in the two runs;
* ★★★ `torus_family_record_at_cone_rate` — with the strength `5750/(τ Q)`, the resolution
  `1/4` is first reached at a flow time `t_d` with
  `T − T/(5900 k) ≤ t_d ≤ T + T/(46000 k)`, and `|4 τ Q k / t_d − 2 · 2| ≤ 1/(1000 k)`: the
  distance over the record's time is the rate `2 J` of the cone, `J = 2` the hop of the
  carrier's energy, within `1/(1000 k)`.

## Exact scope

* **The record is the first time at which the two runs' pointer displacements differ by
  `1/4`** (`detectTime`, UD-373), on the fibre where the pointer's profile vanishes
  (UA-18 (c′)): the displacement is the accumulated expectation along the carrier's own
  orbit. It is not a recorded fact of an open set of starts; that form is
  `torus_confined_messenger_record` of `RecordLayer/TorusConeRecord.lean`.
* **The messenger is the family's**, a flat packet of momentum width `10¹⁷ k³ · 2π/L` with
  rest energy `10⁻⁶/k²`. It is not confined to a bounded region at the start, so the lower
  bound on `t_d` is the packet's, not the cone's: `torus_family_round_cone` bounds the
  propagator between sites and is not used here. The lower bound from the cone, for every
  preparation confined to a box, is `famCone_arenaObs_le` of
  `RecordLayer/TorusConeRecord.lean`.
* **The control is a messenger sent in another direction**, not the absence of a messenger.
* `τ` with `τ n̂_{j,i₀} ≥ 12288` and `τ ≤ 6144`: along an axis `4096 ≤ τ ≤ 6144`; in the
  direction `(2, 2, 1)/3` only `τ = 6144`.

All times are flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/unified-record-spacetime-plan.md` (UO-32, UA-7, UA-18, UD-343, UD-373, UD-376, UD-379,
UD-382); `specs/operational-spacetime-architecture.md` (N4, S6);
`RecordLayer/UnifiedTorusRestFamily.lean` (`torus_family_count`, `fam_angle_le`,
`flatTailD_fam_le`); `RecordLayer/UnifiedTorusGate.lean` (`torusGate_le`, `torusGate_not_le`,
`one_sub_sum_arenaObs_torusArcBox_flatPacket_le`); `RecordLayer/MasslessArrivalWindow.lean`
(`detectTime_le_of_weights`, `le_detectTime_of_weights`); `RecordLayer/TorusRoundCone.lean`
(`norm_torus_propagator_apply_le_dir`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### A packet aimed at a fixed site -/

section Aimed

variable {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}
  {C₀ : Matrix κ κ ℂ}

/-- **A flat packet aimed at a fixed site.** The flat packet of the lattice Dirac field with
`μ > 0`, started at the origin, and a second carrier all of whose levels are at the site
`y₀`, which is within `δ i` on every axis of the angles `(2π/L) v_i T`. On one axis `i₀` the
packet is still more than `w + 2δ` away at `t_a` and less than `2π − (w + 2δ)` away at the
start; on every axis it is within `w − 2δ` at `t_b` and at `t_c`. Then the projector "within
`w i` on every axis" has expectation at most the tail `ε` up to `t_a` and at least `1 − ε` on
`[t_b, t_c]`. -/
theorem torus_aimed_gate_obs (h : IsCliffordFamily α β) {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀)
    (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) (hC : C₀.IsHermitian) (lo : ι → ℤ)
    {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ) {wk : ι → ℝ}
    (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j)
    (hp : (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
      (unitAmpD L J μ (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    (q : GenArena κ) (y₀ : ι → ZMod L) {w δ : ι → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hγ : ∀ i, Real.cos (δ i) < 1) (hw : ∀ i, 2 * δ i ≤ w i)
    (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi) {ε ta tb tc T : ℝ}
    (haim : ∀ i, Real.cos (δ i)
      < Real.cos (2 * Real.pi * (y₀ i).val / L - 2 * Real.pi / L * groupVelD J μ k₀ i * T))
    (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ i)) tc ≤ ε)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbT : tb ≤ T) (hTc : T ≤ tc) {i₀ : ι}
    (hfar : w i₀ + 2 * δ i₀ < |2 * Real.pi / L * groupVelD J μ k₀ i₀| * (T - ta))
    (hwrap : |2 * Real.pi / L * groupVelD J μ k₀ i₀| * T
      < 2 * Real.pi - (w i₀ + 2 * δ i₀))
    (hin : ∀ i, |2 * Real.pi / L * groupVelD J μ k₀ i| * (T - tb) ≤ w i - 2 * δ i)
    (hout : ∀ i, |2 * Real.pi / L * groupVelD J μ k₀ i| * (tc - T) ≤ w i - 2 * δ i) :
    (∀ s, 0 ≤ s → s ≤ ta →
        arenaObs (coincProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) (fun _ : κ => y₀)
            (torusNear L w))
          (prodRay (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
            (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q)) ≤ ε)
      ∧ ∀ s, tb ≤ s → s ≤ tc →
        1 - ε ≤ arenaObs (coincProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
            (fun _ : κ => y₀) (torusNear L w))
          (prodRay (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
            (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q)) := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hδ i, hw i]
  have hwπ' : ∀ i, w i ≤ Real.pi := fun i => by linarith [hδ i, hwπ i]
  have hγ1 : ∀ i, (fun i => Real.cos (δ i)) i < 1 := hγ
  have hy₀ : y₀ ∈ torusArcBox L (fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * T) δ := by
    rw [mem_torusArcBox]
    intro i
    rw [mem_ringArc]
    exact haim i
  have hmess : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s) δ,
          arenaObs (siteSel (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) k)
            (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
              (Projectivization.mk ℂ _ hp))
        ≤ ε := fun s hs hstc =>
    ((one_sub_sum_arenaObs_torusArcBox_flatPacket_le h he hn hμ lo hN hNL k₀ hwk0 hwk hγ hp
      hs).trans (flatTailD_mono hμ Nw hwk0 hγ1 hstc)).trans hε
  refine ⟨fun s hs0 hs => ?_, fun s hbs hs => ?_⟩
  · have hc0 : 0 ≤ |2 * Real.pi / L * groupVelD J μ k₀ i₀| := abs_nonneg _
    have hsT : s ≤ T := hs.trans (hab.trans hbT)
    have habs : |s - T| = T - s := by
      rw [abs_sub_comm, abs_of_nonneg (show (0 : ℝ) ≤ T - s by linarith)]
    have m1 : |2 * Real.pi / L * groupVelD J μ k₀ i₀| * (T - ta)
        ≤ |2 * Real.pi / L * groupVelD J μ k₀ i₀| * (T - s) :=
      mul_le_mul_of_nonneg_left (show T - ta ≤ T - s by linarith) hc0
    have m2 : |2 * Real.pi / L * groupVelD J μ k₀ i₀| * (T - s)
        ≤ |2 * Real.pi / L * groupVelD J μ k₀ i₀| * T :=
      mul_le_mul_of_nonneg_left (show T - s ≤ T by linarith) hc0
    have hi : Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i₀ * s
        - 2 * Real.pi / L * groupVelD J μ k₀ i₀ * T) < Real.cos (w i₀ + 2 * δ i₀) :=
      cos_aimed_lt_cos (by linarith [hδ i₀, hw0 i₀]) (by rw [habs]; linarith)
        (by rw [habs]; linarith)
    have h1 := torusGate_le (S := S) (fun _ : κ => y₀)
      (x := fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s)
      (y := fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * T) (hδ i₀) (hw0 i₀) (hwπ i₀) hi
      (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
        (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q)
    have h2 := one_sub_sum_arenaObs_siteSel_const y₀ hy₀ (arenaKick (idxFreeU hC s) q)
    linarith [hmess s hs0 (hs.trans (hab.trans (hbT.trans hTc)))]
  · have hs0 : 0 ≤ s := (hta.trans hab).trans hbs
    have hnear : ∀ i, Real.cos (w i - 2 * δ i)
        ≤ Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s
          - 2 * Real.pi / L * groupVelD J μ k₀ i * T) := fun i => by
      have hc0 : 0 ≤ |2 * Real.pi / L * groupVelD J μ k₀ i| := abs_nonneg _
      refine cos_le_cos_aimed (by linarith [hδ i, hwπ i]) ?_
      rcases le_total s T with hsT | hsT
      · rw [abs_sub_comm, abs_of_nonneg (show (0 : ℝ) ≤ T - s by linarith)]
        exact (mul_le_mul_of_nonneg_left (show T - s ≤ T - tb by linarith) hc0).trans (hin i)
      · rw [abs_of_nonneg (show (0 : ℝ) ≤ s - T by linarith)]
        exact (mul_le_mul_of_nonneg_left (show s - T ≤ tc - T by linarith) hc0).trans
          (hout i)
    have h1 := torusGate_not_le (S := S) (fun _ : κ => y₀)
      (x := fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s)
      (y := fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * T) hδ hw hwπ' hnear
      (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
        (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q)
    have h2 := one_sub_sum_arenaObs_siteSel_const y₀ hy₀ (arenaKick (idxFreeU hC s) q)
    have h3 := arenaObs_coincProj_add_not
      (σ := (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)) (τ := fun _ : κ => y₀)
      (r := torusNear L w)
      (prodRay (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
        (Projectivization.mk ℂ _ hp)) (arenaKick (idxFreeU hC s) q))
    linarith [hmess s hs0 hs]

end Aimed

/-! ### The two messengers of the family at a detector -/

section Family

variable {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ] [DecidableEq κ] {C₀ : Matrix κ κ ℂ}

set_option maxHeartbeats 1600000 in
/-- **The family's messenger `j` at a detector it is aimed at.** The detector at the site
`sv Q k`, `3 sv = 4 τ n̂_j`, `τ ≤ 6144`, one axis `i₀` with `τ n̂_{j,i₀} ≥ 12288`;
`T = τ Q k`. The projector "within `π/(20000 k)` on every axis" has expectation at most
`1/(10⁶ k)` up to `T − T/(5900 k)` and at least `1 − 1/(10⁶ k)` on
`[T − T/(46000 k), T + T/(46000 k)]`. -/
theorem torus_family_aimed_obs {Q k τ : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (sv : Fin 3 → ℕ)
    (hsv : ∀ l, 3 * sv l = 4 * τ * isoDir j l) (hτ : τ ≤ 6144) (i₀ : Fin 3)
    (hi₀ : 12288 ≤ τ * isoDir j i₀) (hC : C₀.IsHermitian) (q : GenArena κ) :
    (∀ s, 0 ≤ s → s ≤ (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (5900 * k) →
        arenaObs (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (fun _ : κ => famSite L Q k sv) (torusNear L (fun _ => Real.pi / (20000 * k))))
          (prodRay (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
            (famMu k)) s) (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j)))
            (arenaKick (idxFreeU hC s) q)) ≤ 1 / (10 ^ 6 * k))
      ∧ ∀ s, (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (46000 * k) ≤ s →
        s ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (46000 * k) →
        1 - 1 / (10 ^ 6 * k) ≤
          arenaObs (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (fun _ : κ => famSite L Q k sv) (torusNear L (fun _ => Real.pi / (20000 * k))))
          (prodRay (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
            (famMu k)) s) (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j)))
            (arenaKick (idxFreeU hC s) q)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
  have hi₀r : (12288 : ℝ) ≤ (τ : ℝ) * (isoDir j i₀ : ℝ) := by exact_mod_cast hi₀
  have hn3 := isoDir_cast_le j
  have hn0 : ∀ l, (0 : ℝ) ≤ isoDir j l := fun l => Nat.cast_nonneg _
  set T : ℝ := (τ : ℝ) * Q * k with hT
  have hT0 : 0 ≤ T := by positivity
  have hTpos : 0 < T := by
    have : (0 : ℝ) < τ := by
      by_contra h
      rw [not_lt] at h
      have : (τ : ℝ) = 0 := le_antisymm h hτ0
      rw [this] at hi₀r
      linarith
    positivity
  set εa : ℝ := Real.pi / (200000 * (k : ℝ) ^ 2) with hεa
  have hεa0 : 0 ≤ εa := by positivity
  have hεak : εa * k ≤ Real.pi / 200000 := by
    have e : εa * k = Real.pi / 200000 / k := by
      rw [hεa]
      field_simp
    rw [e]
    exact div_le_self (by positivity) hk1
  -- the box's angles at `T`, in absolute value
  have hA : ∀ l, Real.pi * τ * (isoDir j l : ℝ) / 24576 - εa
        ≤ |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T
      ∧ |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T
        ≤ Real.pi * τ * (isoDir j l : ℝ) / 24576 + εa := fun l => by
    have h := fam_angle_le hk hQ1 hL hτ j l
    have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T
        = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T| := by
      rw [abs_mul (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l) T,
        abs_of_nonneg hT0]
    rw [e]
    have hθ : 0 ≤ Real.pi * τ * (isoDir j l : ℝ) / 24576 := by positivity
    have h1 := (abs_le.1 h).1
    have h2 := abs_sub_abs_le_abs_sub
      (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T)
      (Real.pi * τ * (isoDir j l : ℝ) / 24576)
    rw [abs_of_nonneg hθ] at h2
    exact ⟨by
      linarith [le_abs_self (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T)],
      by linarith⟩
  have hθhi : ∀ l, Real.pi * τ * (isoDir j l : ℝ) / 24576 ≤ 3 * Real.pi / 4 := fun l => by
    have h1 : (τ : ℝ) * (isoDir j l : ℝ) ≤ 6144 * 3 :=
      mul_le_mul hτr (hn3 l) (hn0 l) (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 hπ0.le
    linarith
  have hθlo : Real.pi / 2 ≤ Real.pi * τ * (isoDir j i₀ : ℝ) / 24576 := by
    have := mul_le_mul_of_nonneg_left hi₀r hπ0.le
    linarith
  -- the site
  have hsvr : ∀ l, (sv l : ℝ) = 4 * τ * (isoDir j l : ℝ) / 3 := fun l => by
    have h := hsv l
    have h' : (3 : ℝ) * sv l = 4 * τ * isoDir j l := by exact_mod_cast h
    linarith
  have hsite : ∀ l, (famSite L Q k sv l).val = sv l * Q * k := fun l => by
    refine ZMod.val_natCast_of_lt ?_
    have h1 : sv l ≤ 24576 := by
      have := hsv l
      have h2 : τ * isoDir j l ≤ 6144 * 3 := Nat.mul_le_mul hτ (isoDir_le j l)
      have h3 : 4 * τ * isoDir j l = 4 * (τ * isoDir j l) := by ring
      omega
    rw [hL]
    calc sv l * Q * k ≤ 24576 * Q * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      _ < 65536 * Q * k := by
        have : 0 < Q * k := Nat.mul_pos (by omega) (by omega)
        nlinarith
  have harg : ∀ l, 2 * Real.pi * ((famSite L Q k sv l).val : ℝ) / L
      = Real.pi * τ * (isoDir j l : ℝ) / 24576 := fun l => by
    rw [hsite, hLr]
    push_cast
    rw [hsvr]
    field_simp
    ring
  -- the widths
  have hδ0 : (0 : ℝ) ≤ Real.pi / (60000 * k) := by positivity
  have hδπ : Real.pi / (60000 * k) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hδ1 : Real.pi / (60000 * k) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hγ : Real.cos (Real.pi / (60000 * k)) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / (60000 * k))
      (by rw [abs_of_pos (by positivity)]; exact hδ1)
    have h2 : 0 < (Real.pi / (60000 * k)) ^ 2 / 4 := by positivity
    linarith
  have hw2 : 2 * (Real.pi / (60000 * k)) ≤ Real.pi / (20000 * k) := by
    have e : 2 * (Real.pi / (60000 * k)) = Real.pi / (20000 * k) * (2 / 3) := by
      field_simp
      ring
    rw [e]
    have : 0 < Real.pi / (20000 * k) := by positivity
    linarith
  have hwπ : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)) ≤ Real.pi := by
    have a1 : Real.pi / (20000 * k) ≤ Real.pi / 20000 :=
      div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
    have a2 : Real.pi / (60000 * k) ≤ Real.pi / 60000 :=
      div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
    linarith
  have hεaδ : εa < Real.pi / (60000 * k) := by
    rw [hεa, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hwT : ∀ (D : ℝ), 0 < D → (T - (T - T / (D * k))) = T / (D * k) := fun D _ => by ring
  have hTk : ∀ (c D : ℝ), 0 < D → c * (T / (D * k)) = c * T / D / k := fun c D hD => by
    field_simp
  -- the tail
  have htc : T + T / (46000 * k) ≤ 7000 * Q * k := by
    have h1 : T / (46000 * k) ≤ T := div_le_self hT0 (by nlinarith)
    have h2 : T ≤ 6144 * Q * k := by
      rw [hT]
      have := mul_le_mul_of_nonneg_right hτr (by positivity : (0 : ℝ) ≤ Q * k)
      linarith [show (τ : ℝ) * Q * k = τ * (Q * k) by ring,
        show (6144 : ℝ) * Q * k = 6144 * (Q * k) by ring]
    have h3 : T / (46000 * k) ≤ 6144 * Q * k / 46000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 46000)]
    nlinarith
  exact torus_aimed_gate_obs cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (famMu_pos hk) hC (fastLo Q j)
    (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL) (famMom k j)
    (wk := fun _ => (famN k : ℕ) * (2 * Real.pi / L)) (fun _ => by positivity)
    (abs_angleZD_window_le (fastLo Q j) (famMom k j)
      (fun l => famMom_eq_angle hk hQ1 hL j l) (famN k))
    (famPacket_ne_zero hk hQ hL j) q
    (famSite L Q k sv)
    (w := fun _ => Real.pi / (20000 * k)) (δ := fun _ => Real.pi / (60000 * k))
    (fun _ => hδ0) (fun _ => hγ)
    (fun _ => hw2)
    (fun _ => hwπ)
    (ε := 1 / (10 ^ 6 * k)) (ta := T - T / (5900 * k)) (tb := T - T / (46000 * k))
    (tc := T + T / (46000 * k)) (T := T)
    (fun l => by
      have h := (hA l)
      rw [harg l]
      have hd : |Real.pi * τ * (isoDir j l : ℝ) / 24576
          - 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T| ≤ εa := by
        have := fam_angle_le hk hQ1 hL hτ j l
        rw [abs_sub_comm]
        exact this
      rw [← Real.cos_abs (Real.pi * τ * (isoDir j l : ℝ) / 24576 - _)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hδπ (lt_of_le_of_lt hd hεaδ))
    (flatTailD_fam_le hk hQ hL (by positivity) htc)
    (by
      have : T / (5900 * k) ≤ T := div_le_self hT0 (by nlinarith)
      linarith)
    (by
      have : T / (46000 * k) ≤ T / (5900 * k) :=
        div_le_div_of_nonneg_left hT0 (by positivity) (by nlinarith)
      linarith)
    (by
      have : 0 ≤ T / (46000 * k) := by positivity
      linarith)
    (by
      have : 0 ≤ T / (46000 * k) := by positivity
      linarith)
    (i₀ := i₀)
    (by
      rw [hwT 5900 (by norm_num)]
      have h := (hA i₀).1
      have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i₀| * (T / (5900 * k))
          = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i₀| * T / 5900 / k := by
        field_simp
      have e2 : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k))
          = Real.pi / 12000 / k := by
        field_simp
        ring
      rw [e, e2, div_lt_div_iff_of_pos_right hk0]
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)
    (by
      have h := (hA i₀).2
      have h2 := hθhi i₀
      have e2 : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)) ≤ Real.pi / 12000 := by
        have : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k))
            = Real.pi / 12000 / k := by
          field_simp
          ring
        rw [this]
        exact div_le_self (by positivity) hk1
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)
    (fun l => by
      rw [hwT 46000 (by norm_num)]
      have h := (hA l).2
      have h2 := hθhi l
      have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * (T / (46000 * k))
          = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T / 46000 / k := by
        field_simp
      have e2 : Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k))
          = Real.pi / 60000 / k := by
        field_simp
        ring
      rw [e, e2, div_le_div_iff_of_pos_right hk0]
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)
    (fun l => by
      have e0 : T + T / (46000 * k) - T = T / (46000 * k) := by ring
      rw [e0]
      have h := (hA l).2
      have h2 := hθhi l
      have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * (T / (46000 * k))
          = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T / 46000 / k := by
        field_simp
      have e2 : Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k))
          = Real.pi / 60000 / k := by
        field_simp
        ring
      rw [e, e2, div_le_div_iff_of_pos_right hk0]
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)

set_option maxHeartbeats 800000 in
/-- **A messenger of the family that does not move along the axis `i₀` stays away from the
detector.** The detector of `torus_family_aimed_obs`; the messenger `j'` with
`n̂_{j',i₀} = 0`. Up to the flow time `7000 Q k` the projector has expectation at most
`1/(10⁶ k)`. -/
theorem torus_family_missed_obs {Q k τ : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j j' : Fin 4) (sv : Fin 3 → ℕ)
    (hsv : ∀ l, 3 * sv l = 4 * τ * isoDir j l) (hτ : τ ≤ 6144) (i₀ : Fin 3)
    (hi₀ : 12288 ≤ τ * isoDir j i₀) (hj' : isoDir j' i₀ = 0) (hC : C₀.IsHermitian)
    (q : GenArena κ) :
    ∀ s, 0 ≤ s → s ≤ 7000 * (Q : ℝ) * k →
      arenaObs (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
          (fun _ : κ => famSite L Q k sv) (torusNear L (fun _ => Real.pi / (20000 * k))))
        (prodRay (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
          (famMu k)) s) (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j')))
          (arenaKick (idxFreeU hC s) q)) ≤ 1 / (10 ^ 6 * k) := by
  intro s hs0 hs
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have hπ0 := Real.pi_pos
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hi₀r : (12288 : ℝ) ≤ (τ : ℝ) * (isoDir j i₀ : ℝ) := by exact_mod_cast hi₀
  have hn3 := isoDir_cast_le j
  have hn0 : ∀ l, (0 : ℝ) ≤ isoDir j l := fun l => Nat.cast_nonneg _
  set εa : ℝ := Real.pi / (200000 * (k : ℝ) ^ 2) with hεa
  have hεa0 : 0 ≤ εa := by positivity
  have hεa1 : εa ≤ Real.pi / 200000 := by
    rw [hεa]
    exact div_le_div_of_nonneg_left hπ0.le (by norm_num) (by nlinarith)
  -- the detector's angle on the axis
  have hsvr : (sv i₀ : ℝ) = 4 * τ * (isoDir j i₀ : ℝ) / 3 := by
    have h := hsv i₀
    have h' : (3 : ℝ) * sv i₀ = 4 * τ * isoDir j i₀ := by exact_mod_cast h
    linarith
  have hsite : (famSite L Q k sv i₀).val = sv i₀ * Q * k := by
    refine ZMod.val_natCast_of_lt ?_
    have h1 : sv i₀ ≤ 24576 := by
      have := hsv i₀
      have h2 : τ * isoDir j i₀ ≤ 6144 * 3 := Nat.mul_le_mul hτ (isoDir_le j i₀)
      have h3 : 4 * τ * isoDir j i₀ = 4 * (τ * isoDir j i₀) := by ring
      omega
    rw [hL]
    calc sv i₀ * Q * k ≤ 24576 * Q * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      _ < 65536 * Q * k := by
        have : 0 < Q * k := Nat.mul_pos (by omega) (by omega)
        nlinarith
  have harg : siteAngleD (famSite L Q k sv) i₀
      = Real.pi * τ * (isoDir j i₀ : ℝ) / 24576 := by
    rw [siteAngleD, hsite, hLr]
    push_cast
    rw [hsvr]
    field_simp
    ring
  have hθhi : Real.pi * τ * (isoDir j i₀ : ℝ) / 24576 ≤ 3 * Real.pi / 4 := by
    have h1 : (τ : ℝ) * (isoDir j i₀ : ℝ) ≤ 6144 * 3 :=
      mul_le_mul hτr (hn3 i₀) (hn0 i₀) (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 hπ0.le
    linarith
  have hθlo : Real.pi / 2 ≤ Real.pi * τ * (isoDir j i₀ : ℝ) / 24576 := by
    have := mul_le_mul_of_nonneg_left hi₀r hπ0.le
    linarith
  -- the messenger's angle on the axis
  have hang := fam_angle_le (τ := 6144) hk hQ1 hL le_rfl j' i₀
  rw [hj'] at hang
  simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero, Nat.cast_ofNat] at hang
  have hx : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j') i₀ * s| ≤ 2 * εa := by
    have hT : (0 : ℝ) < 6144 * Q * k := by positivity
    have e : 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j') i₀ * s
        = 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j') i₀ * (6144 * Q * k)
          * (s / (6144 * Q * k)) := by
      field_simp
    rw [e, abs_mul, abs_of_nonneg (div_nonneg hs0 hT.le)]
    have h1 : s / (6144 * (Q : ℝ) * k) ≤ 2 := by
      rw [div_le_iff₀ hT]
      nlinarith [mul_pos hQ0 hk0]
    calc _ ≤ εa * 2 := mul_le_mul hang h1 (div_nonneg hs0 hT.le) hεa0
      _ = 2 * εa := mul_comm _ _
  have hδ0 : (0 : ℝ) ≤ Real.pi / (60000 * k) := by positivity
  have hδ1 : Real.pi / (60000 * k) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d2]
  have hγ : Real.cos (Real.pi / (60000 * k)) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / (60000 * k))
      (by rw [abs_of_pos (by positivity)]; exact hδ1)
    have h2 : 0 < (Real.pi / (60000 * k)) ^ 2 / 4 := by positivity
    linarith
  have hsum : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)) ≤ Real.pi / 12000 := by
    have : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)) = Real.pi / 12000 / k := by
      field_simp
      ring
    rw [this]
    exact div_le_self (by positivity) hk1
  have hxb := abs_le.1 hx
  have hi : Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j') i₀ * s
      - siteAngleD (famSite L Q k sv) i₀)
      < Real.cos (Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k))) := by
    rw [← Real.cos_neg (_ - _), neg_sub, harg]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have h1 := torusGate_le (S := Fin 2 × Fin 2) (fun _ : κ => famSite L Q k sv)
    (x := fun i => 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j') i * s)
    (y := siteAngleD (famSite L Q k sv)) (w := fun _ => Real.pi / (20000 * k))
    (δ := fun _ => Real.pi / (60000 * k)) (i := i₀) hδ0 (by positivity)
    (by linarith) hi
    (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)) s)
      (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j')))
    (arenaKick (idxFreeU hC s) q)
  have h2 := one_sub_sum_arenaObs_siteSel_const (famSite L Q k sv)
    (mem_torusArcBox_siteAngleD (famSite L Q k sv)
      (δ := fun _ : Fin 3 => Real.pi / (60000 * k)) (fun _ => hγ))
    (arenaKick (idxFreeU hC s) q)
  have h3 := one_sub_sum_arenaObs_torusArcBox_flatPacket_le cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (famMu_pos hk) (fastLo Q j')
    (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL) (famMom k j')
    (wk := fun _ => (famN k : ℕ) * (2 * Real.pi / L)) (fun _ => by positivity)
    (abs_angleZD_window_le (fastLo Q j') (famMom k j')
      (fun l => famMom_eq_angle hk hQ1 hL j' l) (famN k))
    (δ := fun _ => Real.pi / (60000 * k)) (fun _ => hγ)
    (famPacket_ne_zero hk hQ hL j') hs0
  have h4 := flatTailD_fam_le hk hQ hL hs0 hs
  linarith

end Family

/-! ### The record's time -/

/-- **The resolution is reached.** As `detectTime_le_of_weights`: `t_b` is a time at which
the response has reached `r`. -/
theorem detectSet_nonempty_of_weights {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {z ηA ηB ta tb r : ℝ} (hta : 0 ≤ ta) (hab : ta ≤ tb) (hf0 : ∀ u, 0 ≤ f u)
    (hfA : ∀ u, ta ≤ u → u ≤ tb → 1 - ηA ≤ f u) (hgB : ∀ u, 0 ≤ u → u ≤ tb → g u ≤ ηB)
    (hr : r ≤ 2 * |z| * ((1 - ηA - ηB) * (tb - ta) - ηB * ta)) :
    (detectSet (fun t => -2 * z * ∫ u in (0 : ℝ)..t, (f u - g u)) r).Nonempty := by
  refine ⟨tb, hta.trans hab, ?_⟩
  have hc : Continuous fun u => f u - g u := hf.sub hg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 ta) (hc.intervalIntegrable ta tb)
  have h1 : ∫ _u in (0 : ℝ)..ta, (-ηB) ≤ ∫ u in (0 : ℝ)..ta, (f u - g u) :=
    intervalIntegral.integral_mono_on hta intervalIntegrable_const (hc.intervalIntegrable _ _)
      fun u hu => by
        have := hgB u hu.1 (hu.2.trans hab)
        have := hf0 u
        linarith
  have h2 : ∫ _u in ta..tb, (1 - ηA - ηB) ≤ ∫ u in ta..tb, (f u - g u) :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const (hc.intervalIntegrable _ _)
      fun u hu => by
        have := hgB u (hta.trans hu.1) hu.2
        have := hfA u hu.1 hu.2
        linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have hI : (1 - ηA - ηB) * (tb - ta) - ηB * ta ≤ ∫ u in (0 : ℝ)..tb, (f u - g u) := by
    rw [← hsplit]
    linarith
  show r ≤ |-2 * z * ∫ u in (0 : ℝ)..tb, (f u - g u)|
  rw [abs_mul, abs_mul, abs_neg, abs_two]
  have hz := abs_nonneg z
  have habs := le_abs_self (∫ u in (0 : ℝ)..tb, (f u - g u))
  nlinarith [mul_le_mul_of_nonneg_left (hI.trans habs) (by positivity : (0 : ℝ) ≤ 2 * |z|)]

section Record

variable {L : ℕ} [NeZero L]

/-- **The response of a pointer at a detector of the family**: the pointer's displacement
along the orbit of the messenger `j` and a one-level detector at the site `sv Q k`, less its
displacement along the orbit of the messenger `j'` and the same detector. The pointer has the
strength `z` and is coupled to the projector "the messenger is within `π/(20000 k)` of the
detector on every axis". -/
def famRecordResponse {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (sv : Fin 3 → ℕ) (z : ℝ) (q : GenArena (Fin 1))
    (j j' : Fin 4) (t : ℝ) : ℝ :=
  freeShift (compositeH_isHermitian
      (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
      (Matrix.isHermitian_zero : (0 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian))
    (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
      (fun _ : Fin 1 => famSite L Q k sv) (torusNear L (fun _ => Real.pi / (20000 * k))))
    z (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j)) q) t
  - freeShift (compositeH_isHermitian
      (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
      (Matrix.isHermitian_zero : (0 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian))
    (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
      (fun _ : Fin 1 => famSite L Q k sv) (torusNear L (fun _ => Real.pi / (20000 * k))))
    z (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j')) q) t

set_option maxHeartbeats 800000 in
/-- ★★★ **On the torus family a remote record is made at the cone's rate.** The detector at
the site `sv Q k`, `3 sv = 4 τ n̂_j`, at `4 τ Q k` sites from the origin; the messenger `j`
and, as the other preparation, a messenger `j'` that does not move along the axis `i₀`; a
pointer of strength `5750/(τ Q)`. With `T = τ Q k`, the first flow time `t_d` at which the
two runs' pointer displacements differ by `1/4` satisfies

* `T − T/(5900 k) ≤ t_d ≤ T + T/(46000 k)`;
* `|4 τ Q k / t_d − 2 · 2| ≤ 1/(1000 k)`: the detector's distance over the record's time is
  the rate `2 J` of `torus_family_round_cone`, `J = 2` the hop of the carrier's energy. -/
theorem torus_family_record_at_cone_rate {Q k τ : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j j' : Fin 4) (sv : Fin 3 → ℕ)
    (hsv : ∀ l, 3 * sv l = 4 * τ * isoDir j l) (hτ : τ ≤ 6144) (i₀ : Fin 3)
    (hi₀ : 12288 ≤ τ * isoDir j i₀) (hj' : isoDir j' i₀ = 0) (q : GenArena (Fin 1)) :
    (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (5900 * k)
        ≤ detectTime (famRecordResponse hk hQ hL sv (5750 / ((τ : ℝ) * Q)) q j j') (1 / 4)
      ∧ detectTime (famRecordResponse hk hQ hL sv (5750 / ((τ : ℝ) * Q)) q j j') (1 / 4)
        ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (46000 * k)
      ∧ |4 * (τ : ℝ) * Q * k
            / detectTime (famRecordResponse hk hQ hL sv (5750 / ((τ : ℝ) * Q)) q j j') (1 / 4)
          - 2 * 2| ≤ 1 / (1000 * (k : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hτ0 : (0 : ℝ) < τ := by
    have : 0 < τ := by
      rcases Nat.eq_zero_or_pos τ with h | h
      · rw [h] at hi₀
        omega
      · exact h
    exact_mod_cast this
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  set T : ℝ := (τ : ℝ) * Q * k with hT
  have hTpos : 0 < T := by positivity
  set u : ℝ := T / (5900 * k) with hu
  have hu0 : 0 < u := by positivity
  have hTu : T = 5900 * k * u := by
    rw [hu]
    field_simp
  have hv : T / (46000 * k) = 59 / 460 * u := by
    rw [hu]
    field_simp
    ring
  have hTk : T / (46000 * k) = τ * Q / 46000 := by
    rw [hT]
    field_simp
  have hku : u ≤ k * u := by nlinarith
  have hC0 : (0 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian := Matrix.isHermitian_zero
  obtain ⟨hlo, hhi⟩ := torus_family_aimed_obs hk hQ hL j sv hsv hτ i₀ hi₀ hC0 q
  have hmiss := torus_family_missed_obs hk hQ hL j j' sv hsv hτ i₀ hi₀ hj' hC0 q
  set G := coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (fun _ : Fin 1 => famSite L Q k sv) (torusNear L (fun _ => Real.pi / (20000 * k))) with hG
  set hA := latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k) with hhA
  set f : ℝ → ℝ := fun s => arenaObs G (prodRay (arenaKick (idxFreeU hA s)
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))) (arenaKick (idxFreeU hC0 s) q))
    with hf
  set g : ℝ → ℝ := fun s => arenaObs G (prodRay (arenaKick (idxFreeU hA s)
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j'))) (arenaKick (idxFreeU hC0 s) q))
    with hg
  have cf : Continuous f := continuous_arenaObs_prodRay_free hA hC0 G _ q
  have cg : Continuous g := continuous_arenaObs_prodRay_free hA hC0 G _ q
  have hf0 : ∀ s, 0 ≤ f s := fun s => arenaObs_coincProj_prodRay_nonneg _ _ _ _ _
  have hg0 : ∀ s, 0 ≤ g s := fun s => arenaObs_coincProj_prodRay_nonneg _ _ _ _ _
  have hresp : famRecordResponse hk hQ hL sv (5750 / ((τ : ℝ) * Q)) q j j'
      = fun t => -2 * (5750 / ((τ : ℝ) * Q)) * ∫ s in (0 : ℝ)..t, (f s - g s) := by
    funext t
    rw [famRecordResponse, freeShift_prodRay hA hC0, freeShift_prodRay hA hC0, coincShift,
      coincShift,
      ← mul_sub, ← intervalIntegral.integral_sub (cf.intervalIntegrable 0 t)
        (cg.intervalIntegrable 0 t)]
  have hz : |5750 / ((τ : ℝ) * Q)| = 5750 / ((τ : ℝ) * Q) := abs_of_pos (by positivity)
  have hT6 : T + T / (46000 * k) ≤ 7000 * Q * k := by
    have h1 : T ≤ 6144 * Q * k := by
      rw [hT]
      gcongr
    have h2 : (τ : ℝ) * Q / 46000 ≤ Q * k := by
      rw [div_le_iff₀ (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right hτr hQ0.le, mul_le_mul_of_nonneg_left hk1 hQ0.le]
    rw [hTk]
    nlinarith [mul_pos hQ0 hk0]
  have htb0 : 0 ≤ T - T / (46000 * k) := by
    rw [hv, hTu]
    nlinarith
  have hr : (1 / 4 : ℝ) ≤ 2 * |5750 / ((τ : ℝ) * Q)|
      * ((1 - 1 / (10 ^ 6 * k) - 1 / (10 ^ 6 * k))
          * (T + T / (46000 * k) - (T - T / (46000 * k)))
        - 1 / (10 ^ 6 * k) * (T - T / (46000 * k))) := by
    rw [hz]
    have e1 : 2 * (5750 / ((τ : ℝ) * Q)) * (T + T / (46000 * k) - (T - T / (46000 * k)))
        = 1 / 2 := by
      rw [hTk]
      field_simp
      ring
    have e2 : 2 * (5750 / ((τ : ℝ) * Q)) * (1 / (10 ^ 6 * k) * T) = 23 / 2000 := by
      rw [hT]
      field_simp
      ring
    have e3 : 2 * (5750 / ((τ : ℝ) * Q)) * (1 / (10 ^ 6 * k) * (T / (46000 * k)))
        = 1 / (4 * 10 ^ 6 * k) := by
      rw [hTk]
      field_simp
      ring
    have h4 : 1 / (10 ^ 6 * (k : ℝ)) ≤ 1 / 10 ^ 6 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    have h5 : (0 : ℝ) ≤ 1 / (4 * 10 ^ 6 * k) := by positivity
    have e4 : 2 * (5750 / ((τ : ℝ) * Q))
        * ((1 - 1 / (10 ^ 6 * k) - 1 / (10 ^ 6 * k))
            * (T + T / (46000 * k) - (T - T / (46000 * k)))
          - 1 / (10 ^ 6 * k) * (T - T / (46000 * k)))
        = (1 - 2 * (1 / (10 ^ 6 * (k : ℝ)))) * (1 / 2) - 23 / 2000 + 1 / (4 * 10 ^ 6 * k) := by
      rw [← e1, ← e2, ← e3]
      ring
    rw [e4]
    linarith
  have hgB : ∀ s, 0 ≤ s → s ≤ T + T / (46000 * k) → g s ≤ 1 / (10 ^ 6 * k) :=
    fun s h0 h1 => hmiss s h0 (h1.trans hT6)
  have hne := detectSet_nonempty_of_weights (z := 5750 / ((τ : ℝ) * Q)) cf cg htb0
    (by linarith [show 0 ≤ T / (46000 * k) by positivity]) hf0 hhi hgB hr
  have hup := detectTime_le_of_weights (z := 5750 / ((τ : ℝ) * Q)) cf cg htb0
    (by linarith [show 0 ≤ T / (46000 * k) by positivity]) hf0 hhi hgB hr
  have hdown := le_detectTime_of_weights (f := f) (g := g) (z := 5750 / ((τ : ℝ) * Q))
    (m := 1 / (10 ^ 6 * k)) (r := 1 / 4) (t₀ := T - T / (5900 * k))
    (fun s h0 h1 => by
      have a1 := hlo s h0 h1
      have a2 := hgB s h0 (by
        have : 0 ≤ T / (5900 * k) := by positivity
        have : 0 ≤ T / (46000 * k) := by positivity
        linarith)
      have b1 := hf0 s
      have b2 := hg0 s
      rw [abs_le]
      constructor <;> linarith) hne
    (by
      rw [hz]
      have e2 : 2 * (5750 / ((τ : ℝ) * Q)) * (1 / (10 ^ 6 * k)) * T = 23 / 2000 := by
        rw [hT]
        field_simp
        ring
      have h3 : 0 ≤ 2 * (5750 / ((τ : ℝ) * Q)) * (1 / (10 ^ 6 * k)) * (T / (5900 * k)) := by
        positivity
      nlinarith)
  rw [← hresp] at hup hdown
  refine ⟨hdown, hup, ?_⟩
  set td := detectTime (famRecordResponse hk hQ hL sv (5750 / ((τ : ℝ) * Q)) q j j') (1 / 4)
    with htd
  rw [← hu] at hdown
  rw [hv] at hup
  have ht1 : 5899 * k * u ≤ td := by nlinarith
  have htd0 : 0 < td := lt_of_lt_of_le (by positivity) ht1
  have e : 4 * (τ : ℝ) * Q * k / td - 2 * 2 = 4 * (T - td) / td := by
    rw [hT]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos htd0, div_le_iff₀ htd0, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hab : |T - td| ≤ u := by
    rw [abs_le]
    constructor <;> linarith
  have h5 : 1 / (1000 * (k : ℝ)) * (5899 * k * u) ≤ 1 / (1000 * (k : ℝ)) * td :=
    mul_le_mul_of_nonneg_left ht1 (by positivity)
  have e5 : 1 / (1000 * (k : ℝ)) * (5899 * k * u) = 5899 / 1000 * u := by
    field_simp
  rw [e5] at h5
  linarith

end Record

end CSD.RecordLayer

end
