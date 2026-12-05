/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedSecondReading
public import CsdLean4.RecordLayer.UnifiedWallRelay

/-!
# The second relay on the walled chain: two readings of the rest clock's pointer

**Category:** 7-SigmaLayer (the record layer). BACKLOG #443 (obligations UO-27 and UO-30;
assumptions UA-18 and its clause (e′); link L1 of the skeleton for a second event,
`specs/unified-record-spacetime-plan.md` §9.1; criteria 4 and 5 of §9.6).

UD-311 gave a pointer two readings from hypotheses on its displacement. Here those
hypotheses are derived from where the carriers are, and then for the carriers of the wall
run: the light messenger's wall state and the clock at rest at the far wall.

* **From the carriers.** A pointer coupled to `gateOp r Y`. If the two carriers are in the
  relation up to `t_a`, out of it on `[t_b, t_c]`, in it again on `[t_b', t₃]` and out of it
  on `[t₄, t₅]`, each within the weight `ε`, and the second carrier's own displacement is
  within `δ₀` of `(1/4)(1 − cos R t)` up to `t₃`, the pointer has the two readings of
  UD-311. The offset of the second swing is the displacement at `t_b'` of the pointer
  coupled to the complementary gate.
* **On the walled chain.** The wall state of the messenger is a packet on the ring with its
  mirror image, so its predicted angle `wallAngle` runs on and the conditions "apart from
  `A`'s place" and "near `A`'s place" are conditions on a cosine at each flow time. The
  bounds of `wall_relay_gate_weights` hold at every flow time, so they hold at the second
  arrival: `wall_relay_gate_weight_at`. With them the relay pointer of UD-191 has two
  readings in one run, `wall_relay_second_reading`.

## Declarations

* ★★★ `coincShift_second_reading` — two readings of a gated pointer, from where the carriers
  are;
* ★★ `wall_relay_gate_weight_at` — the wall gate's two weights at one flow time;
* ★★★ `wall_relay_second_reading` — **the relay pointer on the walled chain has counts
  `N₁ ≤ N₂` in two windows of one run, `2π (N₂ − N₁)` within a stated error of
  `R₀ (t₃ − t_b')`**, under conditions on the messenger's angle at four stretches of the
  flow time.

## Honest scope

⚠️ **The four stretches of flow time are hypotheses.** `hapart`, `hnear`, `hapart2`,
`hnear2` say where the messenger's predicted angle is, against `A`'s place, on `[0, t_a]`,
`[t_b, t_c]`, `[t_b', t₃]`, `[t₄, t₅]`. No values of the parameters are shown to meet them
together with the budget and the band. For the family of UD-201 that is arithmetic not
done here: the messenger's angle advances at `vRel 1 μ p₀` times a constant, so the second
arrival is one more turn of the ring after the first.

⚠️ **The clock's swing is supposed up to `t₃`**, within `1/(24 j)`, on the horizon
`2π n/(j R₀)` of `wall_relay_history`. The second arrival has to fall inside it. The budget
`lightBudget` grows with the flow time, so `ε` is larger than for the first relay.

⚠️ **The band is a hypothesis**, on the displacement at `t_b'` of the pointer coupled to the
complementary gate (the ticks the relay pointer missed while its gate was shut).

⚠️ **One pointer on the fibres where the profiles vanish.** `coincShift` is the displacement
from a product ray there. The five-pointer run, the other four pointers' second readings,
the open set of pointer angles, and the comparison of the two clocks' second readings are
not treated. Criteria 4 and 5 of §9.6 are not met.

Assumptions: UA-18, with its clause (e′).

References: `specs/BACKLOG.md` #443, ~~#419~~, ~~#421~~; `specs/unified-record-spacetime-plan.md`
(UA-18 (e′), UO-27, UO-30, UD-191, UD-310, UD-311);
`RecordLayer/UnifiedSecondReading.lean` (`IsGatedHistory.exists_second_count`);
`RecordLayer/UnifiedWallHistories.lean` (`isGatedHistory_coincShift`,
`arenaObs_coincProj_prodRay_le_one`, `coincProj_not_not`);
`RecordLayer/UnifiedWallRelay.lean` (`gate_weight_le`, `wall_relay_gate_weights`,
`wall_relay_history`); `RecordLayer/UnifiedGatedReading.lean` (`abs_coincShift_sub_le`);
`RecordLayer/UnifiedCoincidenceFlow.lean` (`coincShift_gateOp_add_not`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

section Carriers

variable {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]
  [DecidableEq S] (σ : ι → S) (τ : κ → S) (r : S → S → Prop) [DecidableRel r]
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {Y : Matrix κ κ ℂ}

/-- ★★★ **Two readings of a gated pointer, from where the carriers are** (UA-18 (e′)). On a
product ray, a pointer coupled to `gateOp r Y` with profile derivative `z`, read through
`π` and started at `1/12`. If the two carriers have weight at most `ε` outside the relation
up to `t_a` and on `[t_b', t₃]`, weight at most `ε` inside it on `[t_b, t_c]` and on
`[t₄, t₅]`, and the second carrier's own displacement is within `δ₀` of `(1/4)(1 − cos R t)`
up to `t₃`, with the band for the offset `c`, the displacement at `t_b'` of the pointer
coupled to the complementary gate: for every flow time `t₁` of `[t_b, t_c]` and `t₂` of
`[t₄, t₅]` the pointer has counts `N₁ ≤ N₂` with the bounds of
`IsGatedHistory.exists_second_count`, both speeds `2|z|`. -/
theorem coincShift_second_reading (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (z : ℝ) (p : GenArena ι) (q : GenArena κ) {R δ₀ ε ta tb tc tb' t3 t4 t5 : ℝ} (hR : 0 < R)
    (hδ₀ : 0 ≤ δ₀) (hε : 0 ≤ ε) (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hcb : tc ≤ tb') (hb3 : tb' ≤ t3) (h34 : t3 ≤ t4) (h45 : t4 ≤ t5)
    (hclock : ∀ t, 0 ≤ t → t ≤ t3 →
      |-2 * z * (∫ s in (0 : ℝ)..t, arenaObs Y (arenaKick (idxFreeU hC s) q))
          - 1 / 4 * (1 - Real.cos (R * t))| ≤ δ₀)
    (hopen : ∀ s, 0 ≤ s → s ≤ ta →
      arenaObs (coincProj σ τ fun x y => ¬ r x y)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hclosed : ∀ s, tb ≤ s → s ≤ tc →
      arenaObs (coincProj σ τ r)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hopen2 : ∀ s, tb' ≤ s → s ≤ t3 →
      arenaObs (coincProj σ τ fun x y => ¬ r x y)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hclosed2 : ∀ s, t4 ≤ s → s ≤ t5 →
      arenaObs (coincProj σ τ r)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hsmall : 2 * |z| * ε * (tc - tb) ≤ 1 / 6) (hδ : δ₀ + 2 * |z| * ε * ta < 1 / 12)
    (hη : δ₀ + 2 * |z| * ε * (t3 - tb') < 1 / 12)
    (hsmall2 : 2 * |z| * ε * (t5 - t4) ≤ 1 / 6)
    (hband : (-1 / 6 + (δ₀ + 2 * |z| * ε * (t3 - tb'))
          < 1 / 12 - coincShift hA hC (gateOp σ τ (fun x y => ¬ r x y) Y) z p q tb'
        ∧ 1 / 12 - coincShift hA hC (gateOp σ τ (fun x y => ¬ r x y) Y) z p q tb'
          ≤ 1 / 6 - (δ₀ + 2 * |z| * ε * (t3 - tb')))
      ∨ (-1 / 2 + (δ₀ + 2 * |z| * ε * (t3 - tb'))
          < 1 / 12 - coincShift hA hC (gateOp σ τ (fun x y => ¬ r x y) Y) z p q tb'
        ∧ 1 / 12 - coincShift hA hC (gateOp σ τ (fun x y => ¬ r x y) Y) z p q tb'
          < -1 / 6 - (δ₀ + 2 * |z| * ε * (t3 - tb'))))
    {X : Type*} {π : X → KTorus} {γ : ℝ → X} {qp : KTorus} (hq : rep qp.1 = 1 / 12)
    (hγ : ∀ t, 0 ≤ t → t ≤ t5 →
      π (γ t) = pshift (coincShift hA hC (gateOp σ τ r Y) z p q t) qp) :
    ∀ t₁, tb ≤ t₁ → t₁ ≤ tc → ∀ t₂, t4 ≤ t₂ → t₂ ≤ t5 →
      ∃ N₁ N₂ : ℕ,
        IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ t₁ N₁
        ∧ IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ t₂ N₂
        ∧ N₁ ≤ N₂
        ∧ |(N₁ : ℝ) * (2 * Real.pi) - R * ta|
            ≤ 2 * Real.pi * (3 * (2 * |z|) * (tb - ta) + 7 / 2)
        ∧ |((N₂ : ℝ) - N₁) * (2 * Real.pi) - R * (t3 - tb')|
            ≤ 2 * (2 * Real.pi * (3 * (2 * |z|) * (tb - ta) + 7 / 2))
              + 2 * Real.pi * (3 * (2 * |z|) * ((tb' - tc) + (t4 - t3)) + 7) := by
  have hz0 : 0 ≤ |z| := abs_nonneg z
  have h0b' : 0 ≤ tb' := hta.trans (hab.trans (hbc.trans hcb))
  have H := isGatedHistory_coincShift σ τ r hA hC hY z p q hR hδ₀ hε hta hab hbc
    (fun t h0 h1 => hclock t h0 (h1.trans (hab.trans (hbc.trans (hcb.trans hb3)))))
    hopen hclosed hsmall hδ
  have hmid : ∀ a b : ℝ, a ≤ b →
      |coincShift hA hC (gateOp σ τ r Y) z p q b - coincShift hA hC (gateOp σ τ r Y) z p q a|
        ≤ 2 * |z| * (b - a) := by
    intro a b hab'
    have h := abs_coincShift_sub_le hA hC (gateOp σ τ r Y) z p q (ε := 1) hab'
      (fun u _ _ => (abs_arenaObs_gateOp_prodRay_le σ τ r hY _ _).trans
        (arenaObs_coincProj_prodRay_le_one σ τ r _ _))
    linarith
  refine H.exists_second_count hq hcb hb3 h34 h45 hγ (fun a b _ hab' _ => hmid a b hab')
    (η := δ₀ + 2 * |z| * ε * (t3 - tb'))
    (add_nonneg hδ₀ (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hz0) hε)
      (sub_nonneg.2 hb3))) hη (fun t hbt ht3 => ?_) hband
    (fun a b _ hab' _ => hmid a b hab') (fun a b h4a hab' hb5 => ?_)
  · have e := coincShift_gateOp_add_not σ τ r hA hC Y z p q t
    have hnot := abs_coincShift_sub_le hA hC (gateOp σ τ (fun x y => ¬ r x y) Y) z p q
      (ε := ε) hbt (fun u hu0 hut =>
        (abs_arenaObs_gateOp_prodRay_le σ τ (fun x y => ¬ r x y) hY _ _).trans
          (hopen2 u hu0 (hut.trans ht3)))
    have hcl := hclock t (h0b'.trans hbt) ht3
    have hmono : 2 * |z| * ε * (t - tb') ≤ 2 * |z| * ε * (t3 - tb') :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [abs_le] at hnot hcl ⊢
    constructor <;> linarith [hnot.1, hnot.2, hcl.1, hcl.2]
  · have h := abs_coincShift_sub_le hA hC (gateOp σ τ r Y) z p q (ε := ε) hab'
      (fun u hsu hut => (abs_arenaObs_gateOp_prodRay_le σ τ r hY _ _).trans
        (hclosed2 u (h4a.trans hsu) (hut.trans hb5)))
    have hmono : 2 * |z| * ε * (b - a) ≤ 2 * |z| * ε * (t5 - t4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

end Carriers

section Wall

variable {n N M : ℕ}

/-- ★★ **The wall gate's two weights at one flow time.** The light messenger's wall state
and the clock at rest translated by `h`, at a flow time `s` at which the gate's budget is at
most `ε (1 − cos δ)`: if the messenger's predicted angle is more than `w + 2δ` from `A`'s
place and from its mirror image, the weight inside `wallNear w` is at most `ε`; if it is
within `w − 2δ` of `A`'s place, the weight outside is at most `ε`. -/
theorem wall_relay_gate_weight_at (hn : 0 < n) (hN : 0 < N) (hM : 210000 * n ^ 2 * N ≤ M)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {Δ : ℝ} (hΔ0 : 0 < Δ) {lo : ℤ} (hlo : 0 < lo)
    (hhi : 2 * (lo + N) ≤ M) {p₀ : ℝ} (hp₀ : |p₀| ≤ 1 / 2)
    (hWD : ∀ m ∈ Finset.Ico lo (lo + N),
      |2 * Real.pi * m / ringLen (1200 * n * N) - p₀| ≤ 1 / (600 * n)) (t₀ t₁ : ℝ)
    (h : ZMod (M + 1))
    (hψ : oddWall (L := M + 1) 1 μ (ringLen (1200 * n * N)) (Finset.Ico lo (lo + N))
      (flatAmpN N) t₀ ≠ 0)
    (hΨ : devicePacket (L := M + 1) (ringHop (1200 * n * N) M) 1 (1 + Δ)
      (wallWindow N ∪ negWin (wallWindow N)) (oddExt (wallWindow N) (flatAmpN N)) t₁ ≠ 0)
    {w δ ε s : ℝ} (hδ0 : 0 ≤ δ) (hδ : Real.cos δ < 1) (hw : 2 * δ ≤ w)
    (hwπ : w + 2 * δ ≤ Real.pi)
    (hbudget : 4 * lightBudget n N μ (t₀ + s) + 4 * lightBudget n N 1 (t₁ + s)
      ≤ ε * (1 - Real.cos δ)) :
    ((Real.cos (wallAngle n N μ p₀ (t₀ + s) - (0 + 2 * Real.pi * h.val / (M + 1 : ℕ)))
          < Real.cos (w + 2 * δ)
        ∧ Real.cos (wallAngle n N μ p₀ (t₀ + s) + (0 + 2 * Real.pi * h.val / (M + 1 : ℕ)))
          < Real.cos (w + 2 * δ)) →
      arenaObs (coincProj (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
          (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (wallNear (M + 1) w))
        (prodRay
          (arenaKick (idxFreeU (diracHam_isHermitian (L := M + 1)
            (ringHop (1200 * n * N) M) μ) s) (chainRay _ hψ))
          (arenaKick (idxFreeU (deviceHam_isHermitian (L := M + 1)
            (ringHop (1200 * n * N) M) 1 (1 + Δ)) s)
            (deviceRay (deviceShift h _) (deviceShift_ne_zero h hΨ)))) ≤ ε)
    ∧ (Real.cos (w - 2 * δ)
          ≤ Real.cos (wallAngle n N μ p₀ (t₀ + s) - (0 + 2 * Real.pi * h.val / (M + 1 : ℕ))) →
      arenaObs (coincProj (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
          (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
          fun k k' => ¬ wallNear (M + 1) w k k')
        (prodRay
          (arenaKick (idxFreeU (diracHam_isHermitian (L := M + 1)
            (ringHop (1200 * n * N) M) μ) s) (chainRay _ hψ))
          (arenaKick (idxFreeU (deviceHam_isHermitian (L := M + 1)
            (ringHop (1200 * n * N) M) 1 (1 + Δ)) s)
            (deviceRay (deviceShift h _) (deviceShift_ne_zero h hΨ)))) ≤ ε) := by
  have hcos : 0 < 1 - Real.cos δ := by linarith only [hδ]
  refine ⟨fun hap => ?_, fun hne => ?_⟩
  · unfold wallAngle at hap
    exact gate_weight_le hcos
      (wallGate_le hδ0 (by linarith only [hw, hδ0]) hwπ hap.1 hap.2 hap.1 hap.2 _ _)
      (one_sub_sum_arenaObs_wallArc_lightWall_le hn hN hM hμ0 hμ1 hlo hhi hp₀ hWD t₀ hψ hδ s)
      (far_wall_clock_outside_wallArcs_le hn hN hM hΔ0 h t₁ hΨ hδ s) hbudget
  · unfold wallAngle at hne
    exact gate_weight_le hcos
      (wallGate_not_le hδ0 hw (by linarith only [hw, hwπ, hδ0]) hne hne _ _)
      (one_sub_sum_arenaObs_wallArc_lightWall_le hn hN hM hμ0 hμ1 hlo hhi hp₀ hWD t₀ hψ hδ s)
      (far_wall_clock_outside_wallArcs_le hn hN hM hΔ0 h t₁ hΨ hδ s) hbudget

/-- ★★★ **The second relay on the walled chain: two readings of the rest clock's pointer**
(UA-18 (e′)). The light messenger's wall state and the clock at rest translated by `h`,
prepared a quarter turn early, with a pointer of strength `0 < g ≤ R₀/5` coupled to `A`'s
clock through "the messenger is not near `A`", read through `π` and started at `1/12`.
Suppose the messenger's predicted angle is apart from `A`'s place on `[0, t_a]` and on
`[t_b', t₃]`, near it on `[t_b, t_c]` and on `[t₄, t₅]`; the budget is at most
`ε (1 − cos δ)` up to `t₅`; `t₃` is inside the clock's horizon `2π n/(j R₀)`; and the band
holds for the ticks missed while the gate was shut. Then for every flow time `t₁` of
`[t_b, t_c]` and `t₂` of `[t₄, t₅]` the pointer has counts `N₁ ≤ N₂`, with `2π N₁` near
`R₀ t_a` and `2π (N₂ − N₁)` near `R₀ (t₃ − t_b')`, within the errors of
`IsGatedHistory.exists_second_count` at the speed `2 g`. -/
theorem wall_relay_second_reading {j : ℕ} (hn : 0 < n) (hN : 0 < N)
    (hM : 210000 * n ^ 2 * N ≤ M) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {Δ : ℝ}
    (hΔ0 : 0 < Δ) {lo : ℤ} (hlo : 0 < lo) (hhi : 2 * (lo + N) ≤ M)
    {p₀ : ℝ} (hp₀ : |p₀| ≤ 1 / 2)
    (hWD : ∀ m ∈ Finset.Ico lo (lo + N),
      |2 * Real.pi * m / ringLen (1200 * n * N) - p₀| ≤ 1 / (600 * n)) (t₀ : ℝ)
    (h : ZMod (M + 1))
    (hψ : oddWall (L := M + 1) 1 μ (ringLen (1200 * n * N)) (Finset.Ico lo (lo + N))
      (flatAmpN N) t₀ ≠ 0) {w δ ε ta tb tc tb' t3 t4 t5 : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : Real.cos δ < 1) (hw : 2 * δ ≤ w) (hwπ : w + 2 * δ ≤ Real.pi) (hε : 0 ≤ ε)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc) (hcb : tc ≤ tb') (hb3 : tb' ≤ t3)
    (h34 : t3 ≤ t4) (h45 : t4 ≤ t5)
    (hT : t3 ≤ 2 * Real.pi * n / (j * ringRate (1200 * n * N) M 0 Δ))
    (hbudget : ∀ s, 0 ≤ s → s ≤ t5 →
      4 * lightBudget n N μ (t₀ + s)
          + 4 * lightBudget n N 1 (-(Real.pi / (2 * ringRate (1200 * n * N) M 0 Δ)) + s)
        ≤ ε * (1 - Real.cos δ))
    (hapart : ∀ s, 0 ≤ s → s ≤ ta →
      Real.cos (wallAngle n N μ p₀ (t₀ + s) - (0 + 2 * Real.pi * h.val / (M + 1 : ℕ)))
          < Real.cos (w + 2 * δ)
        ∧ Real.cos (wallAngle n N μ p₀ (t₀ + s) + (0 + 2 * Real.pi * h.val / (M + 1 : ℕ)))
          < Real.cos (w + 2 * δ))
    (hnear : ∀ s, tb ≤ s → s ≤ tc →
      Real.cos (w - 2 * δ)
        ≤ Real.cos (wallAngle n N μ p₀ (t₀ + s) - (0 + 2 * Real.pi * h.val / (M + 1 : ℕ))))
    (hapart2 : ∀ s, tb' ≤ s → s ≤ t3 →
      Real.cos (wallAngle n N μ p₀ (t₀ + s) - (0 + 2 * Real.pi * h.val / (M + 1 : ℕ)))
          < Real.cos (w + 2 * δ)
        ∧ Real.cos (wallAngle n N μ p₀ (t₀ + s) + (0 + 2 * Real.pi * h.val / (M + 1 : ℕ)))
          < Real.cos (w + 2 * δ))
    (hnear2 : ∀ s, t4 ≤ s → s ≤ t5 →
      Real.cos (w - 2 * δ)
        ≤ Real.cos (wallAngle n N μ p₀ (t₀ + s) - (0 + 2 * Real.pi * h.val / (M + 1 : ℕ))))
    {g : ℝ} (hg0 : 0 < g)
    (hE : 1 / (24 * (j : ℝ)) + 2 * g * ε * ta < 1 / 12)
    (hcl : 2 * g * ε * (tc - tb) ≤ 1 / 6)
    (hE2 : 1 / (24 * (j : ℝ)) + 2 * g * ε * (t3 - tb') < 1 / 12)
    (hcl2 : 2 * g * ε * (t5 - t4) ≤ 1 / 6)
    (hΨ : devicePacket (L := M + 1) (ringHop (1200 * n * N) M) 1 (1 + Δ)
          (wallWindow N ∪ negWin (wallWindow N)) (oddExt (wallWindow N) (flatAmpN N))
          (-(Real.pi / (2 * ringRate (1200 * n * N) M 0 Δ))) ≠ 0)
    (hsw : ∀ t, 0 ≤ t → t ≤ 2 * Real.pi * n / (j * ringRate (1200 * n * N) M 0 Δ) →
      |clockPointerShift (ringHop (1200 * n * N) M) 1 (1 + Δ) g trainF_periodic
            (0 : AddCircle (1 : ℝ))
            (deviceRay (deviceShift h _) (deviceShift_ne_zero h hΨ)) t
          - 1 / 4 * (1 - Real.cos (ringRate (1200 * n * N) M 0 Δ * t))|
        ≤ 1 / (24 * j))
    (hband : (-1 / 6 + (1 / (24 * (j : ℝ)) + 2 * g * ε * (t3 - tb'))
          < 1 / 12 - coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * n * N) M) μ)
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * n * N) M) 1 (1 + Δ))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun k k' => ¬ ¬ wallNear (M + 1) w k k')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-g) (chainRay _ hψ)
            (deviceRay (deviceShift h _) (deviceShift_ne_zero h hΨ)) tb'
        ∧ 1 / 12 - coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * n * N) M) μ)
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * n * N) M) 1 (1 + Δ))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun k k' => ¬ ¬ wallNear (M + 1) w k k')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-g) (chainRay _ hψ)
            (deviceRay (deviceShift h _) (deviceShift_ne_zero h hΨ)) tb'
          ≤ 1 / 6 - (1 / (24 * (j : ℝ)) + 2 * g * ε * (t3 - tb')))
      ∨ (-1 / 2 + (1 / (24 * (j : ℝ)) + 2 * g * ε * (t3 - tb'))
          < 1 / 12 - coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * n * N) M) μ)
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * n * N) M) 1 (1 + Δ))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun k k' => ¬ ¬ wallNear (M + 1) w k k')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-g) (chainRay _ hψ)
            (deviceRay (deviceShift h _) (deviceShift_ne_zero h hΨ)) tb'
        ∧ 1 / 12 - coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * n * N) M) μ)
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * n * N) M) 1 (1 + Δ))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun k k' => ¬ ¬ wallNear (M + 1) w k k')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-g) (chainRay _ hψ)
            (deviceRay (deviceShift h _) (deviceShift_ne_zero h hΨ)) tb'
          < -1 / 6 - (1 / (24 * (j : ℝ)) + 2 * g * ε * (t3 - tb'))))
    {X : Type*} {π : X → KTorus} {γ : ℝ → X} {qp : KTorus} (hq : rep qp.1 = 1 / 12)
    (hγ : ∀ t, 0 ≤ t → t ≤ t5 →
      π (γ t) = pshift (coincShift (diracHam_isHermitian (L := M + 1)
            (ringHop (1200 * n * N) M) μ)
          (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * n * N) M) 1 (1 + Δ))
          (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
            (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
            (fun k k' => ¬ wallNear (M + 1) w k k')
            (levelSwap (ZMod (M + 1) × Fin 2))) (-g) (chainRay _ hψ)
          (deviceRay (deviceShift h _) (deviceShift_ne_zero h hΨ)) t) qp) :
    ∀ t₁, tb ≤ t₁ → t₁ ≤ tc → ∀ t₂, t4 ≤ t₂ → t₂ ≤ t5 →
      ∃ N₁ N₂ : ℕ,
        IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ t₁ N₁
        ∧ IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ t₂ N₂
        ∧ N₁ ≤ N₂
        ∧ |(N₁ : ℝ) * (2 * Real.pi) - ringRate (1200 * n * N) M 0 Δ * ta|
            ≤ 2 * Real.pi * (3 * (2 * g) * (tb - ta) + 7 / 2)
        ∧ |((N₂ : ℝ) - N₁) * (2 * Real.pi) - ringRate (1200 * n * N) M 0 Δ * (t3 - tb')|
            ≤ 2 * (2 * Real.pi * (3 * (2 * g) * (tb - ta) + 7 / 2))
              + 2 * Real.pi * (3 * (2 * g) * ((tb' - tc) + (t4 - t3)) + 7) := by
  have hR0 : 0 < ringRate (1200 * n * N) M 0 Δ := by
    rw [ringRate_zero _ _ hΔ0.le]
    exact hΔ0
  set R := ringRate (1200 * n * N) M 0 Δ with hRd
  have hz : (scaledTrainF_periodic g).deriv_periodic.lift (0 : AddCircle (1 : ℝ)) = -g :=
    scaledTrainF_deriv_lift_zero g
  have hzabs : |(-g : ℝ)| = g := by rw [abs_neg, abs_of_pos hg0]
  have he0 : (0 : ℝ) ≤ 1 / (24 * (j : ℝ)) := by positivity
  have h0b' : 0 ≤ tb' := hta.trans (hab.trans (hbc.trans hcb))
  have h05 : ∀ s, tb' ≤ s → 0 ≤ s := fun s hs => h0b'.trans hs
  have key : ∀ s, 0 ≤ s → s ≤ t5 → _ :=
    fun s hs0 hs5 => wall_relay_gate_weight_at hn hN hM hμ0 hμ1 hΔ0 hlo hhi hp₀ hWD
      t₀ (-(Real.pi / (2 * R))) h hψ hΨ (s := s) hδ0 hδ hw hwπ (hbudget s hs0 hs5)
  have hclock : ∀ t, 0 ≤ t → t ≤ t3 →
      |-2 * -g * (∫ s in (0 : ℝ)..t, arenaObs (levelSwap (ZMod (M + 1) × Fin 2))
            (arenaKick (idxFreeU (deviceHam_isHermitian (L := M + 1)
              (ringHop (1200 * n * N) M) 1 (1 + Δ)) s)
              (deviceRay (deviceShift h _) (deviceShift_ne_zero h hΨ))))
          - 1 / 4 * (1 - Real.cos (R * t))| ≤ 1 / (24 * (j : ℝ)) := by
    intro t ht0 ht3
    have h1 := hsw t ht0 (ht3.trans hT)
    rw [clockPointerShift_trainF_eq, hz] at h1
    exact h1
  have hY : ∀ s' (q : GenArena ((ZMod (M + 1) × Fin 2) × Fin 2)),
      |arenaObs (siteSel (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) s'
          * levelSwap (ZMod (M + 1) × Fin 2)) q|
        ≤ arenaObs (siteSel (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) s') q :=
    fun s' q => abs_arenaObs_siteSel_mul_levelSwap_le
      (fun x : ZMod (M + 1) × Fin 2 => x.1) s' q
  have h3 : t3 ≤ t5 := h34.trans h45
  have hc5 : tc ≤ t5 := hcb.trans (hb3.trans h3)
  have H := coincShift_second_reading (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
    (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k k' => ¬ wallNear (M + 1) w k k')
    (diracHam_isHermitian (L := M + 1) (ringHop (1200 * n * N) M) μ)
    (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * n * N) M) 1 (1 + Δ)) hY (-g)
    (chainRay _ hψ) (deviceRay (deviceShift h _) (deviceShift_ne_zero h hΨ)) (R := R)
    (δ₀ := 1 / (24 * (j : ℝ))) (ε := ε) hR0 he0 hε hta hab hbc hcb hb3 h34 h45 hclock
    (fun s hs0 hs => by
      have h1 := (key s hs0 (hs.trans (hab.trans (hbc.trans hc5)))).1 (hapart s hs0 hs)
      rw [← coincProj_not_not (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
        (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (wallNear (M + 1) w)] at h1
      exact h1)
    (fun s hbs hs =>
      (key s (hta.trans (hab.trans hbs)) (hs.trans hc5)).2 (hnear s hbs hs))
    (fun s hbs hs => by
      have h1 := (key s (h05 s hbs) (hs.trans h3)).1 (hapart2 s hbs hs)
      rw [← coincProj_not_not (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
        (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (wallNear (M + 1) w)] at h1
      exact h1)
    (fun s h4s hs =>
      (key s (h05 s (hb3.trans (h34.trans h4s))) hs).2 (hnear2 s h4s hs))
    (by rw [hzabs]; exact hcl) (by rw [hzabs]; exact hE) (by rw [hzabs]; exact hE2)
    (by rw [hzabs]; exact hcl2) (by rw [hzabs]; exact hband) hq hγ
  rw [hzabs] at H
  exact H

end Wall

end CSD.RecordLayer

end
