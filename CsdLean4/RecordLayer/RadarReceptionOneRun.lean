/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusFamilySecondEvent
public import CsdLean4.RecordLayer.UnifiedTorusBackFamily
public import CsdLean4.RecordLayer.UnifiedHexaRun
public import CsdLean4.RecordLayer.UnifiedTorusTwoClocks

/-!
# One run in which an event is read by reception and by radar

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 1 and 3, owed item
(b). No new assumption: the arena is the six-pointer arena of UA-18 and each coupling has the
form of UA-18.

`reception_and_radar_charts_agree` (UD-441) compares the two ways of placing an event as
kinematics, because the library's radar runs were on a ring and its reception charts on the
torus family. Here both are on the torus family and in one flow. The event is the family's
second event (the resting time `3840 Q k`, the place `1024 Q k · (9/4, 0, 0)`). The resting
group's five clocks receive messengers from it (UD-344). A sixth resting clock stands where
the event's first messenger is prepared, `3840 Q k` sites down the first axis from the event:
that messenger leaves it at the flow time `0` and reaches the event; a messenger with the
reversed momentum, which crosses the event at the same time, comes back to the clock. The
clock's count at that return is the radar reading: half of it, as a length, is the event's
time and the event's distance.

* `backPacket_ne_zero`, ★★ `torus_family_return_count` — **a resting clock met by a messenger
  of reversed momentum, from the flow**; `return_reading_le` — as a length, within `24 Q`;
* `sixPairRun`, `coincFlow_pair_snd`, ★★ `sixPair_tickCounts` — six pairs of carriers and six
  pointers in one flow;
* `tickGate_isHermitian`, `restLaterGate`, `meetLaterGate`, `radarReturnStart`, `radarGate`,
  `radarReceptionRun`;
* ★★★ `torus_reception_and_radar_one_run` — **in one flow line the six pointers have tick
  counts: five whose readings are within `24 Q` of `3840 Q k` plus the resting group's
  distances from the event, and one whose reading is within `24 Q` of `7680 Q k`; and every
  point that fits the five receptions has its time within `228 Q` of half the radar reading
  and its distance from the radar clock within `540 Q` of half the radar reading.**

## Exact scope

* **The emission is the start of the flow.** The outgoing messenger is prepared at the radar
  clock's site and leaves at the flow time `0`, when the clock's count is `0`; no record of the
  emission is written. The radar time is half the return reading for that reason.
* **Twelve carriers, each on its own copy of the lattice index.** The outgoing messenger is
  the first carrier of the first pair (it also goes on to the first reception clock); the
  returning messenger is a separate carrier prepared so that it crosses the event at the same
  flow time. Nothing in the flow turns the one into the other: the event is where prepared
  packets cross, as throughout UD-343 to UD-346. A return released by a record of the arrival
  is on the ring (UD-415) and is not built on the torus.
* **The same counts, by an identity of pointer angles**: on the fibre where the six profiles
  vanish each pointer turns as in its own flow. That fibre and product starts are a null set.
  Each count is read in its own window.
* **One observer by radar, at rest, on the first axis; one event.** The places and the speed
  `4` of the messengers are supplied; flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UA-18, UD-317, UD-339, UD-344, UD-415, UD-441,
UD-449); `RecordLayer/UnifiedTorusRestFamily.lean` (`torus_family_count`,
`family_reading_le`); `RecordLayer/UnifiedTorusFamilySecondEvent.lean`
(`torus_rest_family_second_event`, `famLaterStart`); `RecordLayer/UnifiedTorusBackFamily.lean`
(`backMom`, `backLo`, `groupVelD_backMom`); `RecordLayer/UnifiedTorusPinnedClock.lean`
(`torus_tickClock_aimed_time`); `RecordLayer/UnifiedHexaRun.lean` (`sixCarrierFlow`,
`sixCarrier_run`); `RecordLayer/UnifiedTorusRestCharts.lean` (`gateOp_translate_sites`,
`restReading`); `RecordLayer/TwoArchitectures.lean` (`reception_and_radar_charts_agree`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### A resting clock met by a returning messenger -/

section Return

variable {L : ℕ} [NeZero L] {a : ℕ}

/-- The family's first messenger packet with its momentum reversed is not zero. -/
theorem backPacket_ne_zero {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) :
    (WithLp.toLp 2 (packetD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k) chartSpinor
      (boxWindowD (backLo Q) (fun _ : Fin 3 => famN k))
      (unitAmpD L 2 (famMu k) (flatAmpD (backLo Q) (fun _ : Fin 3 => famN k))) 0) :
        EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))) ≠ 0 :=
  flatPacketD_ne_zero cliffordThree chartSpinor_fixed star_chartSpinor_dotProduct
    (famMu_pos hk) _ (fun _ => by unfold famN; positivity) (fun _ => famN_lt hk hQ hL)

set_option maxHeartbeats 1600000 in
/-- ★★ **One resting clock met by a returning messenger.** The lattice `L = 65536 Q k`,
`Q ≥ 10⁴⁰ k⁸`; the family's first messenger with its momentum reversed (`backMom`), so that it
moves at the lattice's speed down the first axis; a two-level clock of rate `50/Q` at
`4 τ Q k` sites down that axis from the messenger's start, `1880 ≤ τ ≤ 6144`; the gate "not
within `π/(20000 k)` on every axis". With `T = τ Q k`: at every reading time within
`T/(46000 k)` of `T` the pointer has a tick count `N`, and `N` ticks of `2π/(50/Q)` are within
`(3π/2)(T/(2600 k) − T/(46000 k)) + 7πQ/50` of `T (1 − 1/(2600 k))`. -/
theorem torus_family_return_count {Q k τ : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (sv : Fin 3 → ℕ) (hsv : ∀ l, 3 * sv l = 4 * τ * isoDir 0 l) (hτ : τ ≤ 6144)
    (i₀ : Fin 3) (hi₀ : 5632 ≤ τ * isoDir 0 i₀) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (46000 * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (46000 * k)) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famMovSite L Q k (fun l => -(sv l : ℤ)))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          t N
        ∧ |(N : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
            - ((τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (2600 * k))|
          ≤ 3 * Real.pi / 2 * (((τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (46000 * k))
              - ((τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (2600 * k)))
            + 7 * Real.pi / (50 / (Q : ℝ)) := by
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
  have hi₀r : (5632 : ℝ) ≤ (τ : ℝ) * (isoDir 0 i₀ : ℝ) := by exact_mod_cast hi₀
  have hn3 := isoDir_cast_le 0
  have hn0 : ∀ l, (0 : ℝ) ≤ isoDir 0 l := fun l => Nat.cast_nonneg _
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
  have hvb : ∀ l, groupVelD 2 (famMu k) (backMom k) l
      = -groupVelD 2 (famMu k) (famMom k 0) l := fun l => groupVelD_backMom k _ l
  have hA : ∀ l, Real.pi * τ * (isoDir 0 l : ℝ) / 24576 - εa
        ≤ |2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) l| * T
      ∧ |2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) l| * T
        ≤ Real.pi * τ * (isoDir 0 l : ℝ) / 24576 + εa := fun l => by
    have h := fam_angle_le hk hQ1 hL hτ 0 l
    have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) l| * T
        = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k 0) l * T| := by
      rw [hvb, mul_neg, abs_neg,
        abs_mul (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k 0) l) T,
        abs_of_nonneg hT0]
    rw [e]
    have hθ : 0 ≤ Real.pi * τ * (isoDir 0 l : ℝ) / 24576 := by positivity
    have h1 := (abs_le.1 h).1
    have h2 := abs_sub_abs_le_abs_sub
      (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k 0) l * T)
      (Real.pi * τ * (isoDir 0 l : ℝ) / 24576)
    rw [abs_of_nonneg hθ] at h2
    exact ⟨by
      linarith [le_abs_self (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k 0) l * T)],
      by linarith⟩
  have hθhi : ∀ l, Real.pi * τ * (isoDir 0 l : ℝ) / 24576 ≤ 3 * Real.pi / 4 := fun l => by
    have h1 : (τ : ℝ) * (isoDir 0 l : ℝ) ≤ 6144 * 3 :=
      mul_le_mul hτr (hn3 l) (hn0 l) (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 hπ0.le
    linarith
  have hθlo : Real.pi * 11 / 48 ≤ Real.pi * τ * (isoDir 0 i₀ : ℝ) / 24576 := by
    have := mul_le_mul_of_nonneg_left hi₀r hπ0.le
    linarith
  -- the site
  have hsvr : ∀ l, (sv l : ℝ) = 4 * τ * (isoDir 0 l : ℝ) / 3 := fun l => by
    have h := hsv l
    have h' : (3 : ℝ) * sv l = 4 * τ * isoDir 0 l := by exact_mod_cast h
    linarith
  have harg : ∀ l, Real.cos (2 * Real.pi
        * ((famMovSite L Q k (fun l => -(sv l : ℤ)) l).val : ℝ) / L
        - 2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) l * T)
      = Real.cos (Real.pi * τ * (isoDir 0 l : ℝ) / 24576
        - 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k 0) l * T) := fun l => by
    rw [← Real.cos_neg, neg_sub]
    simp only [famMovSite]
    rw [cos_sub_intCast_val, hvb]
    congr 1
    push_cast
    rw [hsvr l, hLr]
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
  obtain ⟨N, hN, hb⟩ := torus_tickClock_aimed_time e₁ (G₁ := 0) cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (famMu_pos hk) Matrix.isHermitian_zero trainF_periodic
    (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) (backLo Q)
    (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL) (backMom k)
    (wk := fun _ => (famN k : ℕ) * (2 * Real.pi / L)) (fun _ => by positivity)
    (abs_angleZD_window_le (backLo Q) (backMom k)
      (fun l => backMom_eq_angle hk hQ1 hL l) (famN k))
    (backPacket_ne_zero hk hQ hL)
    (θ := arrivalFibre)
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (R := 50 / (Q : ℝ)) (by positivity)
    (by rw [scaledTrainF_deriv_lift_zero]; ring)
    (rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩)
    (famMovSite L Q k (fun l => -(sv l : ℤ)))
    (w := fun _ => Real.pi / (20000 * k)) (δ := fun _ => Real.pi / (60000 * k))
    (fun _ => hδ0) (fun _ => hγ)
    (fun _ => hw2)
    (fun _ => hwπ)
    (ε := 1 / (10 ^ 6 * k)) (ta := T - T / (2600 * k)) (tb := T - T / (46000 * k))
    (tc := T + T / (46000 * k)) (T := T)
    (fun l => by
      rw [harg l]
      have hd : |Real.pi * τ * (isoDir 0 l : ℝ) / 24576
          - 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k 0) l * T| ≤ εa := by
        have := fam_angle_le hk hQ1 hL hτ 0 l
        rw [abs_sub_comm]
        exact this
      rw [← Real.cos_abs (Real.pi * τ * (isoDir 0 l : ℝ) / 24576 - _)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hδπ (lt_of_le_of_lt hd hεaδ))
    (by positivity)
    (flatTailD_fam_le hk hQ hL (by positivity) htc)
    (by
      have : T / (2600 * k) ≤ T := div_le_self hT0 (by nlinarith)
      linarith)
    (by
      have : T / (46000 * k) ≤ T / (2600 * k) :=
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
      rw [hwT 2600 (by norm_num)]
      have h := (hA i₀).1
      have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) i₀| * (T / (2600 * k))
          = |2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) i₀| * T / 2600 / k := by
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
      have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) l| * (T / (46000 * k))
          = |2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) l| * T / 46000 / k := by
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
      have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) l| * (T / (46000 * k))
          = |2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) l| * T / 46000 / k := by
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
    (by
      have e : 50 / (Q : ℝ) / 4 * (1 / (10 ^ 6 * k))
          * (T + T / (46000 * k) - (T - T / (46000 * k)))
          = τ / (1840000000 * (k : ℝ)) := by
        rw [hT]
        field_simp
        ring
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith)
    (by
      have e : 50 / (Q : ℝ) / 4 * (1 / (10 ^ 6 * k)) * (T - T / (2600 * k))
          = τ / 80000 - τ / (208000000 * (k : ℝ)) := by
        rw [hT]
        field_simp
        ring
      rw [e]
      have : 0 ≤ (τ : ℝ) / (208000000 * (k : ℝ)) := by positivity
      linarith)
    t ht1 ht2
  exact ⟨N, hN, hb⟩

/-- **A return reading, as a length**: within `24 Q` of `4 τ Q k`, for `τ ≤ 2048`. -/
theorem return_reading_le {Q k τ N : ℕ} (hk : 1 ≤ k) (hQ : 0 < (Q : ℝ)) (hτ : τ ≤ 2048)
    (h : |(N : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
        - ((τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (2600 * k))|
      ≤ 3 * Real.pi / 2 * (((τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (46000 * k))
          - ((τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (2600 * k)))
        + 7 * Real.pi / (50 / (Q : ℝ))) :
    |restReading Q N - 4 * ((τ : ℝ) * Q * k)| ≤ 24 * Q := by
  have hk0 : (0 : ℝ) < k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hτr : (τ : ℝ) ≤ 2048 := by exact_mod_cast hτ
  have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have e1 : (τ : ℝ) * Q * k / (2600 * k) = τ * Q / 2600 := by field_simp
  have e2 : (τ : ℝ) * Q * k / (46000 * k) = τ * Q / 46000 := by field_simp
  have e3 : 7 * Real.pi / (50 / (Q : ℝ)) = 7 * Real.pi * Q / 50 := by field_simp
  rw [e1, e2, e3] at h
  have a := abs_le.1 h
  have hu : (τ : ℝ) * Q ≤ 2048 * Q := mul_le_mul_of_nonneg_right hτr hQ.le
  have hu0 : (0 : ℝ) ≤ τ * Q := by positivity
  have hπu : Real.pi * (τ * Q) ≤ 3.15 * (2048 * Q) :=
    mul_le_mul hπ.le hu hu0 (by norm_num)
  have hπQ : Real.pi * Q ≤ 3.15 * Q := mul_le_mul_of_nonneg_right hπ.le hQ.le
  have hπu0 : 0 ≤ Real.pi * (τ * Q) := by positivity
  rw [restReading, abs_le]
  constructor <;> nlinarith

end Return

/-! ### Six pairs of carriers in one flow -/

section SixPairs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {a b n : ℕ}

/-- **The one run of six pairs of carriers**: pair `i` has the carriers `A_i`, `C_i`, the
observable `G_i` of the pair and a pointer of profile `c_i · trainF`, started at `(1/12, 0)`,
from the product ray of `p_i` and `q_i`. -/
def sixPairRun (e : (((ι × κ) × (ι × κ)) × ((ι × κ) × (ι × κ))) × ((ι × κ) × (ι × κ))
      ≃ Fin (n + 1))
    (A₁ A₂ A₃ A₄ A₅ A₆ : Matrix ι ι ℂ) (C₁ C₂ C₃ C₄ C₅ C₆ : Matrix κ κ ℂ)
    (G₁ G₂ G₃ G₄ G₅ G₆ : Matrix (ι × κ) (ι × κ) ℂ) (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ)
    (p₁ p₂ p₃ p₄ p₅ p₆ : GenArena ι) (q₁ q₂ q₃ q₄ q₅ q₆ : GenArena κ) (s : ℝ) : HexaSigma n :=
  sixCarrierFlow e (compositeH A₁ C₁) (compositeH A₂ C₂) (compositeH A₃ C₃) (compositeH A₄ C₄)
    (compositeH A₅ C₅) (compositeH A₆ C₆) G₁ G₂ G₃ G₄ G₅ G₆
    (scaledTrainF_periodic c₁) (scaledTrainF_periodic c₂) (scaledTrainF_periodic c₃)
    (scaledTrainF_periodic c₄) (scaledTrainF_periodic c₅) (scaledTrainF_periodic c₆)
    (contDiff_scaledTrainF c₁) (contDiff_scaledTrainF c₂) (contDiff_scaledTrainF c₃)
    (contDiff_scaledTrainF c₄) (contDiff_scaledTrainF c₅) (contDiff_scaledTrainF c₆) s
    ((((((idxArenaEquiv e (prodRay (prodRay (prodRay (prodRay p₁ q₁) (prodRay p₂ q₂))
              (prodRay (prodRay p₃ q₃) (prodRay p₄ q₄)))
              (prodRay (prodRay p₅ q₅) (prodRay p₆ q₆))),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))), ((((1 / 12 : ℝ) :
                CircleFibre)), (0 : AddCircle (1 : ℝ)))), ((((1 / 12 : ℝ) : CircleFibre)), (0 :
                    AddCircle (1 : ℝ)))), ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 :
                        ℝ)))), ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))), ((((1
                            / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

variable (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1))
  (e : (((ι × κ) × (ι × κ)) × ((ι × κ) × (ι × κ))) × ((ι × κ) × (ι × κ)) ≃ Fin (n + 1))
  {A₁ A₂ A₃ A₄ A₅ A₆ : Matrix ι ι ℂ} {C₁ C₂ C₃ C₄ C₅ C₆ : Matrix κ κ ℂ}
  {G₁ G₂ G₃ G₄ G₅ G₆ : Matrix (ι × κ) (ι × κ) ℂ}

/-- The last pointer of one pair's own flow is the start turned by the pair's `freeShift`. -/
theorem coincFlow_pair_snd {A : Matrix ι ι ℂ} {C : Matrix κ κ ℂ}
    {G : Matrix (ι × κ) (ι × κ) ℂ} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (hG : G.IsHermitian) (c : ℝ) (p : GenArena ι) (q : GenArena κ) (s : ℝ) :
    (coincFlow e₁ e₂ A C 0 G trainF_periodic (scaledTrainF_periodic c) contDiff_trainF
        (contDiff_scaledTrainF c) s
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), arrivalFibre), ((((1 / 12 : ℝ) :
            CircleFibre)), (0 : AddCircle (1 : ℝ))))).2
      = pshift (freeShift (compositeH_isHermitian hA hC) G
          ((scaledTrainF_periodic c).deriv_periodic.lift 0) (prodRay p q) s) ((((1 / 12 : ℝ) :
              CircleFibre)), (0 : AddCircle (1 : ℝ))) :=
  coincFlow_snd _ _ hA hC Matrix.isHermitian_zero hG trainF_periodic
    (scaledTrainF_periodic c) contDiff_trainF (contDiff_scaledTrainF c) s _ _
    trainF_lift_zero (scaledTrainF_lift_zero c)

/-- ★★ **Six pairs of carriers and six pointers in one flow.** If each pair's own flow, from
its product ray on the fibre where its profiles vanish, has the tick count `N_i` at `t_i`, then
the six pointers of the one flow of the twelve carriers have the tick counts `N_i` at `t_i`. -/
theorem sixPair_tickCounts (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hA₃ : A₃.IsHermitian)
    (hA₄ : A₄.IsHermitian) (hA₅ : A₅.IsHermitian) (hA₆ : A₆.IsHermitian)
    (hC₁ : C₁.IsHermitian) (hC₂ : C₂.IsHermitian) (hC₃ : C₃.IsHermitian) (hC₄ : C₄.IsHermitian)
        (hC₅ : C₅.IsHermitian) (hC₆ : C₆.IsHermitian)
    (hG₁ : G₁.IsHermitian) (hG₂ : G₂.IsHermitian) (hG₃ : G₃.IsHermitian) (hG₄ : G₄.IsHermitian)
        (hG₅ : G₅.IsHermitian) (hG₆ : G₆.IsHermitian)
    (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) (p₁ p₂ p₃ p₄ p₅ p₆ : GenArena ι) (q₁ q₂ q₃ q₄ q₅ q₆ : GenArena κ)
    {t₁ t₂ t₃ t₄ t₅ t₆ : ℝ} {N₁ N₂ N₃ N₄ N₅ N₆ : ℕ}
    (h₁ : IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (fun s => coincFlow e₁ e₂ A₁ C₁ 0 G₁ trainF_periodic (scaledTrainF_periodic c₁)
        contDiff_trainF (contDiff_scaledTrainF c₁) s
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p₁ q₁), arrivalFibre), ((((1 / 12 : ℝ) :
            CircleFibre)), (0 : AddCircle (1 : ℝ))))) t₁ N₁)
    (h₂ : IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (fun s => coincFlow e₁ e₂ A₂ C₂ 0 G₂ trainF_periodic (scaledTrainF_periodic c₂)
        contDiff_trainF (contDiff_scaledTrainF c₂) s
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p₂ q₂), arrivalFibre), ((((1 / 12 : ℝ) :
            CircleFibre)), (0 : AddCircle (1 : ℝ))))) t₂ N₂)
    (h₃ : IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (fun s => coincFlow e₁ e₂ A₃ C₃ 0 G₃ trainF_periodic (scaledTrainF_periodic c₃)
        contDiff_trainF (contDiff_scaledTrainF c₃) s
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p₃ q₃), arrivalFibre), ((((1 / 12 : ℝ) :
            CircleFibre)), (0 : AddCircle (1 : ℝ))))) t₃ N₃)
    (h₄ : IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (fun s => coincFlow e₁ e₂ A₄ C₄ 0 G₄ trainF_periodic (scaledTrainF_periodic c₄)
        contDiff_trainF (contDiff_scaledTrainF c₄) s
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p₄ q₄), arrivalFibre), ((((1 / 12 : ℝ) :
            CircleFibre)), (0 : AddCircle (1 : ℝ))))) t₄ N₄)
    (h₅ : IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (fun s => coincFlow e₁ e₂ A₅ C₅ 0 G₅ trainF_periodic (scaledTrainF_periodic c₅)
        contDiff_trainF (contDiff_scaledTrainF c₅) s
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p₅ q₅), arrivalFibre), ((((1 / 12 : ℝ) :
            CircleFibre)), (0 : AddCircle (1 : ℝ))))) t₅ N₅)
    (h₆ : IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (fun s => coincFlow e₁ e₂ A₆ C₆ 0 G₆ trainF_periodic (scaledTrainF_periodic c₆)
        contDiff_trainF (contDiff_scaledTrainF c₆) s
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p₆ q₆), arrivalFibre), ((((1 / 12 : ℝ) :
            CircleFibre)), (0 : AddCircle (1 : ℝ))))) t₆ N₆) :
    IsTickCount {x : HexaSigma n | x.1.1.1.1.1.2 ∈ readyArc 2}
        {x : HexaSigma n | x.1.1.1.1.1.2 ∈ displayArc}
        (sixPairRun e A₁ A₂ A₃ A₄ A₅ A₆ C₁ C₂ C₃ C₄ C₅ C₆ G₁ G₂ G₃ G₄ G₅ G₆ c₁ c₂ c₃ c₄ c₅ c₆
          p₁ p₂ p₃ p₄ p₅ p₆ q₁ q₂ q₃ q₄ q₅ q₆) t₁ N₁
      ∧ IsTickCount {x : HexaSigma n | x.1.1.1.1.2 ∈ readyArc 2}
        {x : HexaSigma n | x.1.1.1.1.2 ∈ displayArc}
        (sixPairRun e A₁ A₂ A₃ A₄ A₅ A₆ C₁ C₂ C₃ C₄ C₅ C₆ G₁ G₂ G₃ G₄ G₅ G₆ c₁ c₂ c₃ c₄ c₅ c₆
          p₁ p₂ p₃ p₄ p₅ p₆ q₁ q₂ q₃ q₄ q₅ q₆) t₂ N₂
      ∧ IsTickCount {x : HexaSigma n | x.1.1.1.2 ∈ readyArc 2}
        {x : HexaSigma n | x.1.1.1.2 ∈ displayArc}
        (sixPairRun e A₁ A₂ A₃ A₄ A₅ A₆ C₁ C₂ C₃ C₄ C₅ C₆ G₁ G₂ G₃ G₄ G₅ G₆ c₁ c₂ c₃ c₄ c₅ c₆
          p₁ p₂ p₃ p₄ p₅ p₆ q₁ q₂ q₃ q₄ q₅ q₆) t₃ N₃
      ∧ IsTickCount {x : HexaSigma n | x.1.1.2 ∈ readyArc 2}
        {x : HexaSigma n | x.1.1.2 ∈ displayArc}
        (sixPairRun e A₁ A₂ A₃ A₄ A₅ A₆ C₁ C₂ C₃ C₄ C₅ C₆ G₁ G₂ G₃ G₄ G₅ G₆ c₁ c₂ c₃ c₄ c₅ c₆
          p₁ p₂ p₃ p₄ p₅ p₆ q₁ q₂ q₃ q₄ q₅ q₆) t₄ N₄
      ∧ IsTickCount {x : HexaSigma n | x.1.2 ∈ readyArc 2}
        {x : HexaSigma n | x.1.2 ∈ displayArc}
        (sixPairRun e A₁ A₂ A₃ A₄ A₅ A₆ C₁ C₂ C₃ C₄ C₅ C₆ G₁ G₂ G₃ G₄ G₅ G₆ c₁ c₂ c₃ c₄ c₅ c₆
          p₁ p₂ p₃ p₄ p₅ p₆ q₁ q₂ q₃ q₄ q₅ q₆) t₅ N₅
      ∧ IsTickCount {x : HexaSigma n | x.2 ∈ readyArc 2}
        {x : HexaSigma n | x.2 ∈ displayArc}
        (sixPairRun e A₁ A₂ A₃ A₄ A₅ A₆ C₁ C₂ C₃ C₄ C₅ C₆ G₁ G₂ G₃ G₄ G₅ G₆ c₁ c₂ c₃ c₄ c₅ c₆
          p₁ p₂ p₃ p₄ p₅ p₆ q₁ q₂ q₃ q₄ q₅ q₆) t₆ N₆ := by
  have hrun := fun s => sixCarrier_run (compositeH_isHermitian hA₁ hC₁)
    (compositeH_isHermitian hA₂ hC₂) (compositeH_isHermitian hA₃ hC₃)
    (compositeH_isHermitian hA₄ hC₄) (compositeH_isHermitian hA₅ hC₅)
    (compositeH_isHermitian hA₆ hC₆)
    (prodRay p₁ q₁) (prodRay p₂ q₂) (prodRay p₃ q₃) (prodRay p₄ q₄) (prodRay p₅ q₅)
    (prodRay p₆ q₆) s e (G₃ := G₃) (G₄ := G₄) (G₅ := G₅) (G₆ := G₆) hG₁ hG₂
    (scaledTrainF_periodic c₁) (scaledTrainF_periodic c₂) (scaledTrainF_periodic c₃)
    (scaledTrainF_periodic c₄) (scaledTrainF_periodic c₅) (scaledTrainF_periodic c₆)
    (contDiff_scaledTrainF c₁) (contDiff_scaledTrainF c₂) (contDiff_scaledTrainF c₃)
    (contDiff_scaledTrainF c₄) (contDiff_scaledTrainF c₅) (contDiff_scaledTrainF c₆)
    (θ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) (ψ := ((((1 / 12 : ℝ) :
        CircleFibre)), (0 : AddCircle (1 : ℝ)))) (χ := ((((1 / 12 : ℝ) : CircleFibre)), (0 :
            AddCircle (1 : ℝ)))) (ξ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 :
                ℝ)))) (ζ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) (η :=
                    ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero c₁) (scaledTrainF_lift_zero c₂) (scaledTrainF_lift_zero c₃)
    (scaledTrainF_lift_zero c₄) (scaledTrainF_lift_zero c₅) (scaledTrainF_lift_zero c₆)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma n => x.1.1.1.1.1.2)
      (γ' := sixPairRun e A₁ A₂ A₃ A₄ A₅ A₆ C₁ C₂ C₃ C₄ C₅ C₆ G₁ G₂ G₃ G₄ G₅ G₆ c₁ c₂ c₃ c₄ c₅ c₆
          p₁ p₂ p₃ p₄ p₅ p₆ q₁ q₂ q₃ q₄ q₅ q₆)
      (fun s _ _ => (coincFlow_pair_snd e₁ e₂ hA₁ hC₁ hG₁ c₁ p₁ q₁ s).trans
        (congrArg (fun x : HexaSigma n => x.1.1.1.1.1.2) (hrun s)).symm) N₁).1 h₁
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma n => x.1.1.1.1.2)
      (γ' := sixPairRun e A₁ A₂ A₃ A₄ A₅ A₆ C₁ C₂ C₃ C₄ C₅ C₆ G₁ G₂ G₃ G₄ G₅ G₆ c₁ c₂ c₃ c₄ c₅ c₆
          p₁ p₂ p₃ p₄ p₅ p₆ q₁ q₂ q₃ q₄ q₅ q₆)
      (fun s _ _ => (coincFlow_pair_snd e₁ e₂ hA₂ hC₂ hG₂ c₂ p₂ q₂ s).trans
        (congrArg (fun x : HexaSigma n => x.1.1.1.1.2) (hrun s)).symm) N₂).1 h₂
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma n => x.1.1.1.2)
      (γ' := sixPairRun e A₁ A₂ A₃ A₄ A₅ A₆ C₁ C₂ C₃ C₄ C₅ C₆ G₁ G₂ G₃ G₄ G₅ G₆ c₁ c₂ c₃ c₄ c₅ c₆
          p₁ p₂ p₃ p₄ p₅ p₆ q₁ q₂ q₃ q₄ q₅ q₆)
      (fun s _ _ => (coincFlow_pair_snd e₁ e₂ hA₃ hC₃ hG₃ c₃ p₃ q₃ s).trans
        (congrArg (fun x : HexaSigma n => x.1.1.1.2) (hrun s)).symm) N₃).1 h₃
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma n => x.1.1.2)
      (γ' := sixPairRun e A₁ A₂ A₃ A₄ A₅ A₆ C₁ C₂ C₃ C₄ C₅ C₆ G₁ G₂ G₃ G₄ G₅ G₆ c₁ c₂ c₃ c₄ c₅ c₆
          p₁ p₂ p₃ p₄ p₅ p₆ q₁ q₂ q₃ q₄ q₅ q₆)
      (fun s _ _ => (coincFlow_pair_snd e₁ e₂ hA₄ hC₄ hG₄ c₄ p₄ q₄ s).trans
        (congrArg (fun x : HexaSigma n => x.1.1.2) (hrun s)).symm) N₄).1 h₄
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma n => x.1.2)
      (γ' := sixPairRun e A₁ A₂ A₃ A₄ A₅ A₆ C₁ C₂ C₃ C₄ C₅ C₆ G₁ G₂ G₃ G₄ G₅ G₆ c₁ c₂ c₃ c₄ c₅ c₆
          p₁ p₂ p₃ p₄ p₅ p₆ q₁ q₂ q₃ q₄ q₅ q₆)
      (fun s _ _ => (coincFlow_pair_snd e₁ e₂ hA₅ hC₅ hG₅ c₅ p₅ q₅ s).trans
        (congrArg (fun x : HexaSigma n => x.1.2) (hrun s)).symm) N₅).1 h₅
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma n => x.2)
      (γ' := sixPairRun e A₁ A₂ A₃ A₄ A₅ A₆ C₁ C₂ C₃ C₄ C₅ C₆ G₁ G₂ G₃ G₄ G₅ G₆ c₁ c₂ c₃ c₄ c₅ c₆
          p₁ p₂ p₃ p₄ p₅ p₆ q₁ q₂ q₃ q₄ q₅ q₆)
      (fun s _ _ => (coincFlow_pair_snd e₁ e₂ hA₆ hC₆ hG₆ c₆ p₆ q₆ s).trans
        (congrArg (fun x : HexaSigma n => x.2) (hrun s)).symm) N₆).1 h₆

end SixPairs

/-! ### The event read by reception and by radar -/

section Run

variable {L : ℕ} [NeZero L]

/-- A gate of a messenger and a two-level clock, through the clock's quadrature, is
Hermitian. -/
theorem tickGate_isHermitian (σ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (c : Fin 3 → ZMod L) (w : ℝ) :
    (gateOp σ (fun _ : Fin 2 => c) (fun k' k'' => ¬ torusNear L (fun _ => w) k' k'')
      tickClockY).IsHermitian :=
  gateOp_isHermitian _ _ _ tickClockY_isHermitian (fun _ _ hij => absurd rfl hij)

/-- The gate of the resting clock `j` of the second event (UD-344). -/
def restLaterGate (L : ℕ) [NeZero L] (Q k : ℕ) (j : Fin 4) :
    Matrix (ChartIdx L) (ChartIdx L) ℂ :=
  gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famLaterStart L Q k j)
    (fun _ : Fin 2 => famRestLaterSite L Q k j)
    (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY

/-- The gate of the fifth resting clock of the second event. -/
def meetLaterGate (L : ℕ) [NeZero L] (Q k : ℕ) : Matrix (ChartIdx L) (ChartIdx L) ℂ :=
  gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famLaterStart L Q k 0)
    (fun _ : Fin 2 => famMeetLaterSite L Q k)
    (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY

/-- Where the returning messenger is prepared: `7680 Q k` sites up the first axis from the
radar clock, which stands at `famLaterStart L Q k 0`, so that it crosses the second event at
the flow time `960 Q k`. -/
def radarReturnStart (L Q k : ℕ) : Fin 3 → ZMod L :=
  famLaterStart L Q k 0
    - famMovSite L Q k (fun l => -((![7680, 0, 0] : Fin 3 → ℕ) l : ℤ))

/-- The gate of the radar clock and the returning messenger. -/
def radarGate (L : ℕ) [NeZero L] (Q k : ℕ) : Matrix (ChartIdx L) (ChartIdx L) ℂ :=
  gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + radarReturnStart L Q k)
    (fun _ : Fin 2 => famLaterStart L Q k 0)
    (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY

/-- **The one run**: the resting group's five clocks of the second event with their messengers
(UD-344) and the radar clock with the returning messenger, twelve carriers in one composite
with six gated pointers. -/
def radarReceptionRun {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {n : ℕ}
    (e : ((ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L)) × (ChartIdx L × ChartIdx L)
      ≃ Fin (n + 1)) (s : ℝ) : HexaSigma n :=
  sixPairRun e
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (tickClockH (50 / (Q : ℝ))) (tickClockH (50 / (Q : ℝ))) (tickClockH (50 / (Q : ℝ)))
    (tickClockH (50 / (Q : ℝ))) (tickClockH (50 / (Q : ℝ))) (tickClockH (50 / (Q : ℝ)))
    (restLaterGate L Q k 0) (restLaterGate L Q k 1) (restLaterGate L Q k 2)
    (restLaterGate L Q k 3) (meetLaterGate L Q k) (radarGate L Q k)
    (50 / (8 * (Q : ℝ))) (50 / (8 * (Q : ℝ))) (50 / (8 * (Q : ℝ))) (50 / (8 * (Q : ℝ)))
    (50 / (8 * (Q : ℝ))) (50 / (8 * (Q : ℝ)))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 2))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
    (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero) s

set_option maxHeartbeats 3200000 in
/-- ★★★ **One event read by reception and by radar, in one run.** The lattice
`L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`. In the one flow `radarReceptionRun` the resting group's four
clocks of the second event are read within `6144 Q k/(46000 k)` of `6144 Q k`, its fifth within
`5120 Q k/(46000 k)` of `5120 Q k`, and the radar clock within `1920 Q k/(46000 k)` of
`1920 Q k`. The six pointers of that one flow line have tick counts; the five reception
readings are within `24 Q` of `3840 Q k` plus the group's distances from the event; the radar
reading is within `24 Q` of `7680 Q k`; and every `(T, z)`, `z` the place relative to the
event, that fits the five receptions within `24 Q` has `T` within `228 Q` of half the radar
reading and its distance from the radar clock within `540 Q` of half the radar reading. -/
theorem torus_reception_and_radar_one_run {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {n : ℕ}
    (e : ((ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L)) × (ChartIdx L × ChartIdx L)
      ≃ Fin (n + 1)) (s : Fin 4 → ℝ)
    (hs1 : ∀ j, (6144 : ℕ) * (Q : ℝ) * k - (6144 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ s j)
    (hs2 : ∀ j, s j ≤ (6144 : ℕ) * (Q : ℝ) * k + (6144 : ℕ) * (Q : ℝ) * k / (46000 * k))
    {sF sR : ℝ}
    (hsF1 : (5120 : ℕ) * (Q : ℝ) * k - (5120 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ sF)
    (hsF2 : sF ≤ (5120 : ℕ) * (Q : ℝ) * k + (5120 : ℕ) * (Q : ℝ) * k / (46000 * k))
    (hsR1 : (1920 : ℕ) * (Q : ℝ) * k - (1920 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ sR)
    (hsR2 : sR ≤ (1920 : ℕ) * (Q : ℝ) * k + (1920 : ℕ) * (Q : ℝ) * k / (46000 * k)) :
    ∃ (M : Fin 4 → ℕ) (MF NR : ℕ),
      IsTickCount {x : HexaSigma n | x.1.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma n | x.1.1.1.1.1.2 ∈ displayArc} (radarReceptionRun hk hQ hL e)
          (s 0) (M 0)
        ∧ IsTickCount {x : HexaSigma n | x.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma n | x.1.1.1.1.2 ∈ displayArc} (radarReceptionRun hk hQ hL e)
          (s 1) (M 1)
        ∧ IsTickCount {x : HexaSigma n | x.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma n | x.1.1.1.2 ∈ displayArc} (radarReceptionRun hk hQ hL e)
          (s 2) (M 2)
        ∧ IsTickCount {x : HexaSigma n | x.1.1.2 ∈ readyArc 2}
          {x : HexaSigma n | x.1.1.2 ∈ displayArc} (radarReceptionRun hk hQ hL e)
          (s 3) (M 3)
        ∧ IsTickCount {x : HexaSigma n | x.1.2 ∈ readyArc 2}
          {x : HexaSigma n | x.1.2 ∈ displayArc} (radarReceptionRun hk hQ hL e) sF MF
        ∧ IsTickCount {x : HexaSigma n | x.2 ∈ readyArc 2}
          {x : HexaSigma n | x.2 ∈ displayArc} (radarReceptionRun hk hQ hL e) sR NR
        ∧ FiveReadingsNear ![restReading Q (M 0), restReading Q (M 1), restReading Q (M 2),
            restReading Q (M 3), restReading Q MF] (restDistsSecond ((Q : ℝ) * k))
            (3840 * ((Q : ℝ) * k)) (24 * Q)
        ∧ |restReading Q NR - 7680 * ((Q : ℝ) * k)| ≤ 24 * Q
        ∧ ∀ T z, FitsFive (restPlacesSecond ((Q : ℝ) * k))
            ![restReading Q (M 0), restReading Q (M 1), restReading Q (M 2),
              restReading Q (M 3), restReading Q MF] (24 * Q) T z →
            |T - restReading Q NR / 2| ≤ 228 * Q
              ∧ |‖fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z
                    - fivePlace ((Q : ℝ) * k) (-3 / 2) 0 0‖ - restReading Q NR / 2|
                  ≤ 540 * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hu : (0 : ℝ) < (Q : ℝ) * k := by positivity
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := (Fin 3 → ZMod L) × (Fin 2 × Fin 2)))
  obtain ⟨M, MF, hM, hMF, hnear, hchart⟩ := torus_rest_family_second_event (a := a) hk hQ hL
    (Fintype.equivFinOfCardEq ha) s hs1 hs2 hsF1 hsF2
  obtain ⟨NR, hNR, hNRb⟩ := torus_family_return_count (a := a) (τ := 1920) hk hQ hL
    (Fintype.equivFinOfCardEq ha) (![7680, 0, 0] : Fin 3 → ℕ)
    (fun l => by fin_cases l <;> simp [isoDir]) (by norm_num) 0 (by simp [isoDir]) hsR1 hsR2
  have hNR' : IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
      (fun s => coincFlow (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2))
        (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
        (tickClockH (50 / (Q : ℝ))) 0 (radarGate L Q k)
        trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
        (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
        ((idxArenaEquiv (prodIdx (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2)))
          (prodRay (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
            (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) sR NR := by
    unfold radarGate
    rw [gateOp_translate_sites (S := Fin 2 × Fin 2) _ _
      (τ := fun _ : Fin 2 =>
        famMovSite L Q k (fun l => -((![7680, 0, 0] : Fin 3 → ℕ) l : ℤ)))
      (τ' := fun _ : Fin 2 => famLaterStart L Q k 0)
      (s := radarReturnStart L Q k) (fun _ => by simp [radarReturnStart])]
    exact hNR
  have hD := latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)
  have hC := tickClockH_isHermitian (50 / (Q : ℝ))
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := sixPair_tickCounts (Fintype.equivFinOfCardEq ha)
    (Equiv.refl (Fin 2)) e hD hD hD hD hD hD hC hC hC hC hC hC
    (G₁ := restLaterGate L Q k 0) (G₂ := restLaterGate L Q k 1)
    (G₃ := restLaterGate L Q k 2) (G₄ := restLaterGate L Q k 3)
    (G₅ := meetLaterGate L Q k) (G₆ := radarGate L Q k)
    (tickGate_isHermitian _ _ _) (tickGate_isHermitian _ _ _) (tickGate_isHermitian _ _ _)
    (tickGate_isHermitian _ _ _) (tickGate_isHermitian _ _ _) (tickGate_isHermitian _ _ _)
    (50 / (8 * (Q : ℝ))) (50 / (8 * (Q : ℝ))) (50 / (8 * (Q : ℝ))) (50 / (8 * (Q : ℝ)))
    (50 / (8 * (Q : ℝ))) (50 / (8 * (Q : ℝ)))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 2))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
    (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
    (hM 0) (hM 1) (hM 2) (hM 3) hMF hNR'
  have hR := return_reading_le hk hQ0 (by norm_num : 1920 ≤ 2048) hNRb
  have hR' : |restReading Q NR - 7680 * ((Q : ℝ) * k)| ≤ 24 * Q := by
    convert hR using 2
    push_cast
    ring
  refine ⟨M, MF, NR, k₁, k₂, k₃, k₄, k₅, k₆, hnear, hR', fun T z hf => ?_⟩
  obtain ⟨hz, hT⟩ := hchart T z hf
  have aR := abs_le.1 hR'
  have aT := abs_le.1 hT
  have ep : fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z - fivePlace ((Q : ℝ) * k) (-3 / 2) 0 0
      = fivePlace ((Q : ℝ) * k) (15 / 4) 0 0 + z := by
    have h1 : fivePlace ((Q : ℝ) * k) (9 / 4) 0 0
        = fivePlace ((Q : ℝ) * k) (-3 / 2) 0 0 + fivePlace ((Q : ℝ) * k) (15 / 4) 0 0 := by
      rw [fivePlace_add]
      norm_num
    rw [h1]
    abel
  have nd : ‖fivePlace ((Q : ℝ) * k) (15 / 4) 0 0‖ = 1024 * ((Q : ℝ) * k) * (15 / 4) :=
    norm_fivePlace hu.le (by norm_num) (by norm_num)
  have hd := abs_norm_sub_norm_le (fivePlace ((Q : ℝ) * k) (15 / 4) 0 0 + z)
    (fivePlace ((Q : ℝ) * k) (15 / 4) 0 0)
  rw [add_sub_cancel_left, nd] at hd
  have ad := abs_le.1 (hd.trans hz)
  rw [ep]
  constructor
  · rw [abs_le]
    constructor <;> linarith [aR.1, aR.2, aT.1, aT.2]
  · rw [abs_le]
    constructor <;> linarith [aR.1, aR.2, ad.1, ad.2]

end Run

end CSD.RecordLayer

end
