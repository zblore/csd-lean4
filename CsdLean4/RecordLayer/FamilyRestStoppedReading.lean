/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordStoppedReading

/-!
# A resting clock of the family, stopped by the record of the messenger's arrival

**Category:** 7-SigmaLayer (the record layer). BACKLOG #448 (SP2, item (b): a reading
triggered by a record, for the charts' readings), #447. Assumptions UA-18 (c′), UA-20,
UA-22 (d); no new assumption.

`torus_family_count` (UD-343) reads a resting clock of the family at a flow time chosen in a
window about the messenger's arrival. Here the same clock, at the same site, with the same
messenger, is read by a pointer that a detector pointer switches off: the reading is of the
record's own time and stays while the window is shut.

* `RestStopFacts` — the three recorded facts for the resting clock at `y`, with the
  messenger's place read through `σ`;
* `restStopFacts_translate` — a messenger prepared at `s` and the clock at `y + s` give the
  facts of the messenger at the origin and the clock at `y`;
* ★★★ `torus_family_rest_stopped_reading` — **for the messenger `j`, the clock at `sv Q k`
  with `3 sv = 4 τ n̂_j`, `τ ≤ 6144`, and `T = τ Q k`: there is an open set of starts around the
  prepared one from each of which, at every `t` in `[T + T/(46000 k), T + (11/10) T/(46000 k)]`,
  "the detector pointer counted `0` at `T − T/(5900 k)`", "it counted `1` at
  `T + (11/10) T/(46000 k)`" and "the reading pointer counted `n` at `t`" are recorded facts of
  the one run, and the reading `4 n · 2π/(50/Q)` is within `30 Q` of `4 τ Q k`.**

## Exact scope

* **The detector's strength is `2116/(τ Q)`**, chosen for the arrival time `τ Q k`: supplied
  with the clock's place, as the reading window was in UD-343.
* **The frozen count is stated on a stretch of length `T/(460000 k)`**; after it the detector
  pointer is not bounded here.
* **`30 Q`, not `24 Q`**: the record forms over the whole of the lead and the arrival's
  window, where UD-343 read inside the window.
* **One clock, one run, one arena of three pointers**; open set with no radius.

References: `specs/BACKLOG.md` #448, #447; `specs/operational-spacetime-architecture.md`
(§10, SP2 task 3); `specs/unified-record-spacetime-plan.md` (UA-18, UA-20, UA-22, UD-343,
UD-390, UD-520, UD-521); `RecordLayer/RecordStoppedReading.lean` (`record_stops_reading`,
`coincProj_translate_sites`); `RecordLayer/TorusRemoteRecordSpeed.lean`
(`torus_family_aimed_obs`); `RecordLayer/UnifiedTorusRestFamily.lean` (`torus_family_count`);
`RecordLayer/UnifiedTorusPinnedClock.lean` (`tickClock_swing`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Rest

variable {L : ℕ} [NeZero L]

set_option synthInstance.maxSize 4096 in
/-- **The three recorded facts for a resting clock of the family** at the site `y`, the
messenger's place read through `σ`, the arrival at `τ Q k`: "the detector pointer counted `0`
at `T − T/(5900 k)`", "it counted `1` at `T + (11/10) T/(46000 k)`", "the reading pointer
counted `n` at `t`". The detector's strength is `2116/(τ Q)`. -/
def RestStopFacts (L Q k τ : ℕ) (σ : MsgIdx L → Fin 3 → ZMod L)
    (y : Fin 3 → ZMod L) {N : ℕ} (e : ClkIdx L ≃ Fin (N + 1)) (z : TriSigma N) (t : ℝ)
    (n : ℕ) : Prop :=
  StopFacts e (compositeH (famMsgH L k) (tickClockH (50 / (Q : ℝ))))
    (coincProj σ (fun _ : Fin 2 => y) (torusNear L (fun _ => Real.pi / (20000 * k))))
    ((1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ tickClockY)
    (2116 / ((τ : ℝ) * Q)) (50 / (8 * (Q : ℝ))) z
    ((τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (5900 * k))
    ((τ : ℝ) * Q * k + 11 / 10 * ((τ : ℝ) * Q * k / (46000 * k))) t n

set_option synthInstance.maxSize 4096 in
/-- **A messenger prepared at `s` and the clock at `y + s`** give the facts of the messenger at
the origin and the clock at `y`. -/
theorem restStopFacts_translate (Q k τ : ℕ) (y s : Fin 3 → ZMod L) {N : ℕ}
    (e : ClkIdx L ≃ Fin (N + 1)) (z : TriSigma N) (t : ℝ) (n : ℕ) :
    RestStopFacts L Q k τ (fun p : MsgIdx L => p.1 + s) (y + s) e z t n
      ↔ RestStopFacts L Q k τ Prod.fst y e z t n := by
  unfold RestStopFacts
  rw [coincProj_translate_sites (S := Fin 2 × Fin 2) (fun _ : Fin 3 => Real.pi / (20000 * k))
    (τ := fun _ : Fin 2 => y) (τ' := fun _ : Fin 2 => y + s) (s := s) (fun _ => rfl)]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **A resting clock of the family, stopped by the record of the arrival.** The family's
messenger `j` with a two-level clock of rate `50/Q` at the site `sv Q k`, `3 sv = 4 τ n̂_j`,
`τ ≤ 6144`, one axis `i₀` with `τ n̂_{j,i₀} ≥ 12288`; a detector pointer on "the messenger is
within `π/(20000 k)` of the clock" and a reading pointer on the clock's quadrature through a
window of the detector pointer's angle; one energy. With `T = τ Q k` there is an open set of
starts around the prepared one from each of which, at every `t` in
`[T + T/(46000 k), T + (11/10) T/(46000 k)]`, the three facts of `RestStopFacts` are recorded
in the one run for some `n`, and the reading `4 n · 2π/(50/Q)` is within `30 Q` of
`4 τ Q k`. -/
theorem torus_family_rest_stopped_reading {Q k τ : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (sv : Fin 3 → ℕ)
    (hsv : ∀ l, 3 * sv l = 4 * τ * isoDir j l) (hτ : τ ≤ 6144) (i₀ : Fin 3)
    (hi₀ : 12288 ≤ τ * isoDir j i₀) {N : ℕ} (e : ClkIdx L ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ stopStart e (prodRay (Projectivization.mk ℂ (famVec L Q k j) (famVec_ne_zero hk hQ hL j))
          tickRay) ∈ U
      ∧ ∀ z ∈ U, ∀ t, (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (46000 * k) ≤ t →
          t ≤ (τ : ℝ) * Q * k + 11 / 10 * ((τ : ℝ) * Q * k / (46000 * k)) → ∃ n : ℕ,
          RestStopFacts L Q k τ Prod.fst (famSite L Q k sv) e z t n
            ∧ |restReading Q n - 4 * ((τ : ℝ) * Q * k)| ≤ 30 * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQ0 : (0 : ℝ) < Q := one_Q_pos hk hQ
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hτ0 : (0 : ℝ) < τ := by
    have : 0 < τ := Nat.pos_of_ne_zero fun h => by simp [h] at hi₀
    exact_mod_cast this
  have hu0 : (0 : ℝ) < τ * Q := by positivity
  have huk : (τ : ℝ) * Q ≤ τ * Q * k := le_mul_of_one_le_right hu0.le hk1
  have e59 : (τ : ℝ) * Q * k / (5900 * k) = τ * Q / 5900 := by field_simp
  have e46 : (τ : ℝ) * Q * k / (46000 * k) = τ * Q / 46000 := by field_simp
  have hM := famMsgH_isHermitian L k
  have hTc := tickClockH_isHermitian (50 / (Q : ℝ))
  have hHc := compositeH_isHermitian hM hTc
  obtain ⟨hlo, hhi⟩ := torus_family_aimed_obs (L := L) (τ := τ) hk hQ hL j sv hsv hτ i₀ hi₀
    hTc tickRay
  have hGh := coincProj_isHermitian (Prod.fst : MsgIdx L → Fin 3 → ZMod L)
    (fun _ : Fin 2 => famSite L Q k sv) (torusNear L (fun _ => Real.pi / (20000 * k)))
  have hGG := coincProj_mul_self (Prod.fst : MsgIdx L → Fin 3 → ZMod L)
    (fun _ : Fin 2 => famSite L Q k sv) (torusNear L (fun _ => Real.pi / (20000 * k)))
  have hY1 : ∀ p : GenArena (ClkIdx L),
      |arenaObs ((1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ tickClockY) p| ≤ 1 := fun p =>
    (abs_arenaObs_le_norm _ p).trans (norm_le_one_of_isHermitian_invol
      (kronecker_isHermitian Matrix.isHermitian_one tickClockY_isHermitian)
      (by rw [← Matrix.mul_kronecker_mul, one_mul, tickClockY_mul_self',
        Matrix.one_kronecker_one]))
  have hv : 2 * (50 / (8 * (Q : ℝ))) < 13 / (Q : ℝ) := by
    have e1 : 2 * (50 / (8 * (Q : ℝ))) = 25 / 2 / Q := by
      field_simp
      ring
    rw [e1]
    exact div_lt_div_of_pos_right (by norm_num) hQ0
  have h99 : (99 : ℝ) / 100 ≤ 1 - 1 / (10 ^ 6 * (k : ℝ)) := by
    have : 1 / (10 ^ 6 * (k : ℝ)) ≤ 1 / 10 ^ 6 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  have h2g : (0 : ℝ) ≤ 2 * (2116 / ((τ : ℝ) * Q)) := by positivity
  have hε0 : (0 : ℝ) ≤ 1 / (10 ^ 6 * (k : ℝ)) := by positivity
  have b0 : 1 / (10 ^ 6 * (k : ℝ)) * ((τ : ℝ) * Q * k) = τ * Q / 10 ^ 6 := by field_simp
  have a1 : 1 / (10 ^ 6 * (k : ℝ)) * ((τ : ℝ) * Q * k - τ * Q / 5900) ≤ τ * Q / 10 ^ 6 := by
    rw [← b0]
    exact mul_le_mul_of_nonneg_left (by linarith) hε0
  have gu : ∀ c : ℝ, 2 * (2116 / ((τ : ℝ) * Q)) * ((τ : ℝ) * Q * c) = 4232 * c := fun c => by
    field_simp
    ring
  obtain ⟨U, hU, hmem, hall⟩ := record_stops_reading e
    (A := compositeH (famMsgH L k) (tickClockH (50 / (Q : ℝ))))
    (G := coincProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L) (fun _ : Fin 2 => famSite L Q k sv)
      (torusNear L (fun _ => Real.pi / (20000 * k))))
    (M := (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ tickClockY) hHc
    (fun x => arenaObs_proj_nonneg hGh hGG x) (fun x => arenaObs_proj_le_one hGh hGG x) hY1
    (prodRay (Projectivization.mk ℂ (famVec L Q k j) (famVec_ne_zero hk hQ hL j)) tickRay)
    (g := 2116 / ((τ : ℝ) * Q)) (c₃ := 50 / (8 * (Q : ℝ))) (R := 50 / (Q : ℝ)) (Amp := 1 / 4)
    (δ := 0) (ε := 1 / (10 ^ 6 * (k : ℝ))) (m := 99 / 100) (v := 13 / (Q : ℝ))
    (ta := (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (5900 * k))
    (tb₀ := (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (46000 * k))
    (tb := (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (46000 * k))
    (tc := (τ : ℝ) * Q * k + 11 / 10 * ((τ : ℝ) * Q * k / (46000 * k)))
    (by positivity) (by positivity) hv (by positivity) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [e59]; linarith) (by rw [e59, e46]; linarith) (by rw [e46]; linarith)
    (by rw [e46]; linarith)
    (fun s h0 h1 => by
      rw [arenaKick_idxFreeU_composite hM hTc]
      exact hlo s h0 h1)
    (fun s h0 h1 => by
      rw [arenaKick_idxFreeU_composite hM hTc]
      exact le_trans h99 (hhi s h0 h1))
    (by
      rw [e59]
      have a3 := mul_le_mul_of_nonneg_left a1 h2g
      have a4 := gu (1 / 10 ^ 6)
      have a5 : (τ : ℝ) * Q * (1 / 10 ^ 6) = τ * Q / 10 ^ 6 := by ring
      rw [a5] at a4
      linarith)
    (by
      rw [e46]
      have a4 := gu (99 / 100 * (2 / 46000))
      have a5 : (τ : ℝ) * Q * (99 / 100 * (2 / 46000))
          = 99 / 100 * ((τ : ℝ) * Q * k + τ * Q / 46000 - (τ * Q * k - τ * Q / 46000)) := by ring
      rw [a5] at a4
      rw [a4]
      norm_num)
    (by
      rw [e59, e46]
      have a2 : 1 / (10 ^ 6 * (k : ℝ)) * ((τ : ℝ) * Q * k - τ * Q / 5900)
            + ((τ : ℝ) * Q * k + 11 / 10 * (τ * Q / 46000) - (τ * Q * k - τ * Q / 5900))
          ≤ (τ : ℝ) * Q * (1 / 10 ^ 6 + 11 / 460000 + 1 / 5900) := by linarith
      have a3 := mul_le_mul_of_nonneg_left a2 h2g
      rw [gu] at a3
      refine a3.trans ?_
      norm_num)
    (fun t _ _ => by
      simp only [arenaKick_idxFreeU_composite hM hTc, arenaObs_one_kronecker]
      rw [tickClock_swing (by positivity : (50 / (Q : ℝ)) ≠ 0)]
      have e1 : -2 * -(50 / (8 * (Q : ℝ))) / (50 / (Q : ℝ)) = 1 / 4 := by
        field_simp
        ring
      rw [e1, sub_self, abs_zero])
  refine ⟨U, hU, hmem, fun z hz t ht1 ht2 => ?_⟩
  obtain ⟨n, hfacts, hb⟩ := hall z hz t ht1 ht2
  refine ⟨n, hfacts, ?_⟩
  rw [e59, e46] at hb
  have c1 : 3 * (13 / (Q : ℝ)) * ((τ : ℝ) * Q * k + τ * Q / 46000 - (τ * Q * k - τ * Q / 5900))
      = 39 * τ * (1 / 46000 + 1 / 5900) := by
    field_simp
    ring
  rw [c1] at hb
  have c2 : 2 * Real.pi * (39 * (τ : ℝ) * (1 / 46000 + 1 / 5900) + 7 / 2)
      ≤ 2 * 3.15 * (39 * 6144 * (1 / 46000 + 1 / 5900) + 7 / 2) := by
    have h1 : 39 * (τ : ℝ) * (1 / 46000 + 1 / 5900) + 7 / 2
        ≤ 39 * 6144 * (1 / 46000 + 1 / 5900) + 7 / 2 := by linarith
    have h0 : (0 : ℝ) ≤ 39 * (τ : ℝ) * (1 / 46000 + 1 / 5900) + 7 / 2 := by positivity
    nlinarith
  obtain ⟨l, r⟩ := abs_le.1 (hb.trans c2)
  have eR : restReading Q n - 4 * ((τ : ℝ) * Q * k)
      = 4 * ((Q : ℝ) / 50) * ((n : ℝ) * (2 * Real.pi) - 50 / (Q : ℝ) * (τ * Q * k - τ * Q / 5900))
        - 4 * (τ * Q / 5900) := by
    unfold restReading
    field_simp
    ring
  have hc0 : (0 : ℝ) ≤ 4 * ((Q : ℝ) / 50) := by positivity
  have p1 := mul_le_mul_of_nonneg_left r hc0
  have p2 := mul_le_mul_of_nonneg_left l hc0
  have q1 : (τ : ℝ) * Q ≤ 6144 * Q := mul_le_mul_of_nonneg_right hτr hQ0.le
  rw [eR, abs_le]
  constructor <;> linarith

end Rest

end CSD.RecordLayer

end
