/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RadarFamilyHistories

/-!
# The moving clock passes the mid clock: two histories and the arithmetic of their counts

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8: a third event for the released
radar run. Assumption UA-18. Plan row UD-414 of `specs/unified-record-spacetime-plan.md`; the
route is `specs/future-work.md` §9.6, criterion 5.

`released_radar_family` (UD-410) has two events, each a messenger at a rest clock. A boost with
a fixed origin has one parameter, so two events are one more than fix it. A third event of
another kind is at hand in the same arena: the moving clock passes the clock at rest at the
quarter turn. Both clocks can read it directly, each with a pointer gated by "the two clocks
are not near one another", as the wall family reads the meeting at the far wall (#422).

* ★★ `mid_meeting_conditions` — the angle conditions of a clock in straight motion and a site
  at `d ≤ π/2` (real arithmetic);
* `midTM`, `midTbM`, `midTcM` — the gate times of the passing;
* ★★★ `mid_meeting_histories` — **for every `k ≥ 100` and every ring with `4Q` sites: the moving
  clock's and the mid clock's gate displacements are gated histories at those times, with
  their margins; any two counts within their errors plus a slack `σ ≤ 1` are within
  `(28 + σ) K/k` of the moving clock's proper time `√(1 − v²) · (π/2) K/v` of the passing and
  within `(27 + σ) K/k` of its rest time `(π/2) K/v`.**

## Exact scope

* **No run.** The statement is about real functions of the flow time and natural numbers.
* **The times in the comparison are the lattice's**: `(π/2) K/v`, `v` the band velocity.
* The two strengths exist and are not given by a formula. `1 + 1` dimensions.

References: `specs/BACKLOG.md` #447 (RS8), #422; `specs/unified-record-spacetime-plan.md` (UA-18,
§9.6, UD-409, UD-410); `RecordLayer/UnifiedWallMeeting.lean` (`wall_meeting_history_moving`,
`wall_meeting_history_rest`, `wall_meeting_gate_weights`); `RecordLayer/UnifiedTriFibre.lean`
(`coincShift_closed_le`); `RecordLayer/UnifiedRadarRun.lean` (`radar_error_pieces`,
`gatedErr_div_le`); `RecordLayer/RadarFamilyHistories.lean` (`radar_family_histories`);
`RecordLayer/UnifiedRadarSkeleton.lean` (`abs_div_sub_le_of_rate`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-- ★★ **A clock in straight motion and a site.** The clock's two levels are at the angles
`b s − b τ` and `b' s − b' τ`, `0 < b' ≤ b`; the site is at `d ≤ π/2` with `6δ ≤ d − b τ`. Up to
`τ + (d − 6δ)/b` both levels and their mirror images are more than `5δ` from the site; from
`τ + (d − δ)/b'` to `τ + (d + δ)/b` both levels are within `δ` of it. -/
theorem mid_meeting_conditions {b b' τ d δ : ℝ} (hb' : 0 < b') (h21 : b' ≤ b) (hτ : 0 ≤ τ)
    (hδ : 0 < δ) (hd : d ≤ Real.pi / 2) (hstart : 6 * δ ≤ d - b * τ) :
    (∀ s, 0 ≤ s → s ≤ τ + (d - 6 * δ) / b →
        Real.cos (d - (b * s - b * τ)) < Real.cos (3 * δ + 2 * δ)
          ∧ Real.cos (d + (b * s - b * τ)) < Real.cos (3 * δ + 2 * δ)
          ∧ Real.cos (d - (b' * s - b' * τ)) < Real.cos (3 * δ + 2 * δ)
          ∧ Real.cos (d + (b' * s - b' * τ)) < Real.cos (3 * δ + 2 * δ))
      ∧ ∀ s, τ + (d - δ) / b' ≤ s → s ≤ τ + (d + δ) / b →
        Real.cos (3 * δ - 2 * δ) ≤ Real.cos (d - (b * s - b * τ))
          ∧ Real.cos (3 * δ - 2 * δ) ≤ Real.cos (d - (b' * s - b' * τ)) := by
  have hb : 0 < b := hb'.trans_le h21
  have hπ := Real.pi_gt_three
  have hbτ : 0 ≤ b * τ := mul_nonneg hb.le hτ
  have key : ∀ x : ℝ, -(b * τ) ≤ x → x ≤ d - 6 * δ →
      Real.cos (d - x) < Real.cos (3 * δ + 2 * δ) ∧ Real.cos (d + x) < Real.cos (3 * δ + 2 * δ) :=
    fun x h1 h2 =>
      ⟨cos_lt_cos_of_between (by linarith only [hδ]) (by linarith only [h2, hδ])
          (by linarith only [h1, hd, hstart, hδ, hπ]),
        cos_lt_cos_of_between (by linarith only [hδ]) (by linarith only [h1, hstart, hδ])
          (by linarith only [h2, hd, hδ, hπ])⟩
  constructor
  · intro s hs0 hs
    have h1 : b * (s - τ) ≤ d - 6 * δ := by
      have := (le_div_iff₀ hb).1 (by linarith only [hs] : s - τ ≤ (d - 6 * δ) / b)
      linarith only [this, mul_comm (s - τ) b]
    have hd6 : 0 ≤ d - 6 * δ := by linarith only [hstart, hbτ]
    have x1 : -(b * τ) ≤ b * s - b * τ := by linarith only [mul_nonneg hb.le hs0]
    have x2 : b * s - b * τ ≤ d - 6 * δ := by linarith only [h1, mul_sub b s τ]
    have y1 : -(b * τ) ≤ b' * s - b' * τ := by
      have := mul_nonneg hb'.le hs0
      have := mul_le_mul_of_nonneg_right h21 hτ
      linarith only [mul_nonneg hb'.le hs0, mul_le_mul_of_nonneg_right h21 hτ]
    have y2 : b' * s - b' * τ ≤ d - 6 * δ := by
      rcases le_total s τ with h | h
      · have := mul_le_mul_of_nonneg_left h hb'.le
        linarith only [this, hd6]
      · have := mul_le_mul_of_nonneg_right h21 (sub_nonneg.2 h)
        linarith only [this, h1, mul_sub b' s τ]
    exact ⟨(key _ x1 x2).1, (key _ x1 x2).2, (key _ y1 y2).1, (key _ y1 y2).2⟩
  · intro s hs1 hs2
    have e : 3 * δ - 2 * δ = δ := by ring
    rw [e]
    have hdδ : 0 ≤ d - δ := by linarith only [hstart, hbτ, hδ]
    have l1 : d - δ ≤ b' * (s - τ) := by
      have := (div_le_iff₀ hb').1 (by linarith only [hs1] : (d - δ) / b' ≤ s - τ)
      linarith only [this, mul_comm (s - τ) b']
    have u1 : b * (s - τ) ≤ d + δ := by
      have := (le_div_iff₀ hb).1 (by linarith only [hs2] : s - τ ≤ (d + δ) / b)
      linarith only [this, mul_comm (s - τ) b]
    have hsτ : 0 ≤ s - τ := by
      by_contra h
      rw [not_le] at h
      have := mul_neg_of_pos_of_neg hb' h
      linarith only [this, l1, hdδ]
    have m1 : b' * (s - τ) ≤ b * (s - τ) := mul_le_mul_of_nonneg_right h21 hsτ
    constructor
    · exact cos_le_cos_of_abs_le (abs_le.2 ⟨by linarith only [u1, mul_sub b s τ],
        by linarith only [l1, m1, mul_sub b s τ]⟩) (by linarith only [hd, hstart, hbτ, hπ])
    · exact cos_le_cos_of_abs_le (abs_le.2 ⟨by linarith only [u1, m1, mul_sub b' s τ],
        by linarith only [l1, mul_sub b' s τ]⟩) (by linarith only [hd, hstart, hbτ, hπ])

/-- **The passing gate begins to close**: the moving clock is `6δ` short of the mid clock. -/
def midTM (k M : ℕ) : ℝ := radarTau k M + (Real.pi / 2 - 6 * wallDelta k) / radarRateB k

/-- **The passing's reading window opens.** -/
def midTbM (k M : ℕ) : ℝ := radarTau k M + (Real.pi / 2 - wallDelta k) / radarRateB' k

/-- **The passing's reading window closes.** -/
def midTcM (k M : ℕ) : ℝ := radarTau k M + (Real.pi / 2 + wallDelta k) / radarRateB k

set_option maxHeartbeats 3200000 in
/-- ★★★ **The two histories of the passing.** For every `k ≥ 100` and every ring with
`M + 1 = 4Q` sites, `M ≥ 210000 N³`: with the clock at rest at the quarter turn and the moving
clock of the wall family, there are strengths such that the moving clock's and the mid clock's
displacements, each gated by "the two clocks are not near one another", are gated histories
that close at `midTM`, with the reading window `[midTbM, midTcM]`, which ends by `8K`; their
errors are at most `1/100` and each moves by at most `1/100` while its gate is closed. Any two
counts within the gated errors of `R_B · midTM` and `R₀ · midTM` plus a slack `σ ≤ 1` are
within `(28 + σ) K/k` of `√(1 − v²) · (π/2) K/v` and within `(27 + σ) K/k` of `(π/2) K/v`. -/
theorem mid_meeting_histories {k : ℕ} (hk : 100 ≤ k) {M Q : ℕ}
    (hM : 210000 * wallN k ^ 2 * wallN k ≤ M) (hQ : M + 1 = 4 * Q) :
    ∃ (gP gV : ℝ)
      (hΨA : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (wallWindow (wallN k) ∪ negWin (wallWindow (wallN k)))
        (oddExt (wallWindow (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) ≠ 0)
      (hΨB : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (flatWindow (wallN k) (wallN k) ∪ negWin (flatWindow (wallN k) (wallN k)))
        (oddExt (flatWindow (wallN k) (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)))) ≠ 0),
      0 < gP ∧ 0 < gV
      ∧ IsGatedHistory
          (coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              1 (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gV)
            (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨA))
                (deviceRay _ hΨB))
          (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k))
          (1 / (24 * (k : ℝ)) + 2 * gV * (1 / (500 * (k : ℝ))) * midTM k M) (2 * gV)
          (midTM k M) (midTbM k M) (midTcM k M)
      ∧ IsGatedHistory
          (coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              1 (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k'' k')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gP)
            (deviceRay _ hΨB) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                (deviceShift_ne_zero _ hΨA)))
          (ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))
          (1 / (24 * (k : ℝ)) + 2 * gP * (1 / (500 * (k : ℝ))) * midTM k M) (2 * gP)
          (midTM k M) (midTbM k M) (midTcM k M)
      ∧ midTcM k M ≤ 8 * wallK k
      ∧ 1 / (24 * (k : ℝ)) + 2 * gV * (1 / (500 * (k : ℝ))) * midTM k M ≤ 1 / 100
      ∧ 1 / (24 * (k : ℝ)) + 2 * gP * (1 / (500 * (k : ℝ))) * midTM k M ≤ 1 / 100
      ∧ (∀ s t, midTbM k M ≤ s → s ≤ t → t ≤ midTcM k M →
          |coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              1 (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gV)
            (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨA))
                (deviceRay _ hΨB) t
            - coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k)
                M) 1 (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gV)
            (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨA))
                (deviceRay _ hΨB) s| ≤ 1 / 100)
      ∧ (∀ s t, midTbM k M ≤ s → s ≤ t → t ≤ midTcM k M →
          |coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              1 (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k'' k')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gP)
            (deviceRay _ hΨB) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                (deviceShift_ne_zero _ hΨA)) t
            - coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k)
                M) 1 (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k'' k')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gP)
            (deviceRay _ hΨB) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                (deviceShift_ne_zero _ hΨA)) s| ≤ 1 / 100)
      ∧ ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ Nq Np : ℕ,
          |(Nq : ℝ) * (2 * Real.pi) - ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) *
              midTM k M|
              ≤ gatedErr (2 * gV) (midTM k M) (midTbM k M) + σ →
          |(Np : ℝ) * (2 * Real.pi) - ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) * midTM
              k M|
              ≤ gatedErr (2 * gP) (midTM k M) (midTbM k M) + σ →
          |(Nq : ℝ) * (2 * Real.pi) / wallGap k
                - Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) * (Real.pi / 2 * wallK k / vRel 1 1 (1 / 2))|
              ≤ (28 + σ) * (wallK k / k)
            ∧ |(Np : ℝ) * (2 * Real.pi) / wallGap k - Real.pi / 2 * wallK k / vRel 1 1 (1 / 2)|
              ≤ (27 + σ) * (wallK k / k) := by
  obtain ⟨H, hH⟩ : ∃ H : ℕ, M + 1 = 2 * H := ⟨2 * Q, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hX : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have hX0 : (0 : ℝ) < k := by linarith only [hX]
  have hπ := Real.pi_gt_three
  obtain ⟨hK0, hKX, hΔK, ha1, ha2, hb1, hb2, hb3, hb4, hR1, hR2⟩ := radar_family_rates hk M
  obtain ⟨c_b₂, c_21, c_2a, c_fast, c_τ, c_δ, c_δπ, c_start, c_η, c_lev⟩ :=
    radar_family_gate_conditions hk M
  obtain ⟨s5, sR, sM, sτ, st₀, sHB, sHA, sclB, sclA, sband⟩ := radar_family_all_conditions hk M
  unfold famT5 at s5
  unfold famTcR at sR
  unfold famTcM at sM
  unfold famTE famTb famT3 at sband
  obtain ⟨⟨o1, o2, o3, o4, o5⟩, ⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩, i1, i2, i3, i4, i5, i6, i7, i8,
    i9, i10, i11, i12, i13⟩ := radar_gate_times c_b₂ c_21 c_2a c_fast c_τ c_δ c_δπ c_start
      c_η c_lev
  have hb₁0 : 0 < radarRateB k := c_b₂.trans_le c_21
  have ha0 : 0 < radarRateA k := by linarith only [c_2a, hb₁0]
  have ht₀ : radarRateA k * (radarRateB k * radarTau k M / radarRateA k)
      = radarRateB k * radarTau k M := mul_div_cancel₀ _ ha0.ne'
  have I := radar_gate_intervals (t₀ := radarRateB k * radarTau k M / radarRateA k)
    (w := 3 * wallDelta k) c_b₂ c_21 (by linarith only [c_2a, hb₁0]) c_τ ht₀ c_δ.le
    (by linarith only [c_δ]) (by linarith only [c_δπ, c_δ]) (o1.trans o2)
    ((o1.trans o2).trans (o3.trans o4)) q1 q2 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13
  obtain ⟨I1, I2, I3, I4, I5, I6, I7⟩ := I
  -- the carriers
  have hNpos : 0 < wallN k := by
    rw [wallN]
    positivity
  have hkN : k ≤ wallN k := by
    rw [wallN]
    calc k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
      _ ≤ 10 ^ 16 * k ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨-, -, -, -, ⟨hμ0, hμ1⟩, ⟨hΔ0, hΔ12⟩⟩ := wall_values hk1 (t := 0) (t' := 0)
    (by rw [abs_zero]; linarith only [hK0]) (by rw [abs_zero]; linarith only [hK0])
  have hMz : (210000 : ℤ) * (wallN k : ℤ) ^ 2 * wallN k ≤ M := by exact_mod_cast hM
  have hn1 : (1 : ℤ) ≤ wallN k := by exact_mod_cast hNpos
  have hnN : (0 : ℤ) ≤ (wallN k : ℤ) * wallN k := by positivity
  have hsq : (wallN k : ℤ) * wallN k ≤ (wallN k : ℤ) ^ 2 * wallN k := by
    nlinarith only [hn1, hnN]
  have hNle : (wallN k : ℤ) ≤ (wallN k : ℤ) * wallN k := by nlinarith only [hn1]
  have hlo : (0 : ℤ) < 600 * (wallN k : ℤ) * wallN k := by nlinarith only [hn1]
  have hhi : 2 * (600 * (wallN k : ℤ) * wallN k + wallN k) ≤ M := by
    linarith only [hMz, hsq, hNle, hnN]
  have hp₀ : |(1 / 2 : ℝ)| ≤ 1 / 2 := by rw [abs_of_pos (by norm_num)]
  have hWD : ∀ m ∈ Finset.Ico (600 * (wallN k : ℤ) * wallN k)
      (600 * (wallN k : ℤ) * wallN k + wallN k),
      |2 * Real.pi * m / ringLen (1200 * wallN k * wallN k) - 1 / 2|
        ≤ 1 / (600 * (wallN k : ℕ)) := by
    intro m hm
    have hK' : (0 : ℝ) < ((1200 * wallN k * wallN k : ℕ) : ℝ) := by
      exact_mod_cast (by positivity : 0 < 1200 * wallN k * wallN k)
    have e : 2 * Real.pi * (m : ℝ) / ringLen (1200 * wallN k * wallN k)
        = (m : ℝ) / ((1200 * wallN k * wallN k : ℕ) : ℝ) := by
      rw [ringLen]
      field_simp
    rw [e]
    exact flatWindow_width hNpos hNpos m hm
  have hψ : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
      (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
      (flatAmpN (wallN k)) (radarRateB k * radarTau k M / radarRateA k) ≠ 0 := by
    have hnorm := chainInner_icoWall (M := M) hNpos hNpos hμ0 hlo hhi hp₀ hWD
      (radarRateB k * radarTau k M / radarRateA k)
    intro h0
    rw [h0] at hnorm
    simp [chainInner] at hnorm
  -- sizes
  have hRB0 : 0 < ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) := by
    linarith only [hR1, hΔ0]
  have hRA : ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) = wallGap k :=
    ringRate_zero _ _ hΔ0.le
  have hδ1 : wallDelta k ≤ 1 := by linarith only [c_δπ, c_δ, Real.pi_lt_four]
  have hcos : Real.cos (wallDelta k) < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by linarith only [c_δπ, c_δ] : wallDelta k ≤ Real.pi) c_δ
    rw [Real.cos_zero] at h
    exact h
  have h24 : 1 / (24 * (k : ℝ)) ≤ 1 / 2400 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hX]
  have hLB : ∀ (μ t : ℝ), 0 < μ → 0 ≤ lightBudget (wallN k) (wallN k) μ t := by
    intro μ t hμ
    unfold lightBudget
    positivity
  have hτA0 : 0 ≤ Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)) := by
    rw [hRA]
    exact div_nonneg Real.pi_pos.le (by linarith only [hΔ0])
  have hτAK : Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))
      ≤ wallK k := by
    rw [hRA, div_le_iff₀ (by linarith only [hΔ0])]
    nlinarith only [hΔK, hX, Real.pi_lt_four]
  have ht₀0 : 0 ≤ radarRateB k * radarTau k M / radarRateA k :=
    div_nonneg (mul_nonneg hb₁0.le c_τ) ha0.le
  have hbud : ∀ s, 0 ≤ s → s ≤ 8 * wallK k →
      4 * lightBudget (wallN k) (wallN k) (wallMu k)
          (radarRateB k * radarTau k M / radarRateA k + s)
        ≤ 1 / (500 * (k : ℝ)) * (1 - Real.cos (wallDelta k)) / 2
      ∧ 4 * lightBudget (wallN k) (wallN k) 1
          (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))) + s)
        ≤ 1 / (500 * (k : ℝ)) * (1 - Real.cos (wallDelta k)) / 2
      ∧ 4 * lightBudget (wallN k) (wallN k) 1
          (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k))) + s)
        ≤ 1 / (500 * (k : ℝ)) * (1 - Real.cos (wallDelta k)) / 2 := by
    intro s hs0 hs
    have e : 1 / (500 * (k : ℝ)) * (1 - Real.cos (wallDelta k)) / 2
        = 1 / (1000 * (k : ℝ)) * (1 - Real.cos (wallDelta k)) := by
      field_simp
      ring
    rw [e]
    have b1 : |radarRateB k * radarTau k M / radarRateA k + s| ≤ 10 * wallK k := by
      rw [abs_of_nonneg (by linarith only [ht₀0, hs0])]
      linarith only [st₀, hs, hK0]
    have b2 : |-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))) + s|
        ≤ 10 * wallK k := by
      rw [abs_le]
      constructor <;> linarith only [hτA0, hτAK, hs0, hs, hK0]
    have b3 : |-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)))
        + s| ≤ 10 * wallK k := by
      have h1 : 0 ≤ radarTau k M := c_τ
      have h2 : radarTau k M ≤ wallK k := sτ
      unfold radarTau at h1 h2
      rw [abs_le]
      constructor <;> linarith only [h1, h2, hs0, hs, hK0]
    have b0 : |(0 : ℝ)| ≤ 10 * wallK k := by rw [abs_zero]; linarith only [hK0]
    have v1 := (wall_values hk1 b1 b0).1
    have v2 := (wall_values hk1 b0 b2).1
    have v3 := (wall_values hk1 b0 b3).1
    have n1 := hLB 1 0 one_pos
    have n2 := hLB (wallMu k) 0 hμ0
    exact ⟨by linarith only [v1, n1], by linarith only [v2, n2], by linarith only [v3, n2]⟩
  -- the theorem of #423
  have t30 : 0 ≤ 6 * wallDelta k / (radarRateA k - radarRateB k) := o1.trans o2
  have t40 : 0 ≤ (2 * Real.pi - wallDelta k) / (radarRateA k + radarRateB' k) :=
    t30.trans (o3.trans o4)
  have tM0 : 0 ≤ radarTau k M + (Real.pi - 6 * wallDelta k) / radarRateB k := c_τ.trans q1
  have hφQ : (0 : ℝ) + 2 * Real.pi * (ZMod.val (((Q : ℕ) : ZMod (M + 1))))
      / ((M + 1 : ℕ) : ℝ) = Real.pi / 2 := by
    have hQpos : 0 < Q := by omega
    have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQpos
    rw [ZMod.val_natCast_of_lt (by omega), hQ]
    push_cast
    field_simp
    ring
  have hy0 : ∀ s : ℝ, wallAngle (wallN k) (wallN k) 1 (1 / 2)
      (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k))) + s)
      = radarRateB k * s - radarRateB k * radarTau k M := fun s => by
    show radarRateB k * (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap
        k))) + s) = _
    unfold radarTau
    ring
  have hy1 : ∀ s : ℝ, wallAngle (wallN k) (wallN k) (1 + wallGap k) (1 / 2)
      (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k))) + s)
      = radarRateB' k * s - radarRateB' k * radarTau k M := fun s => by
    show radarRateB' k * (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap
        k))) + s) = _
    unfold radarTau
    ring
  obtain ⟨cap, cnr⟩ := mid_meeting_conditions (d := Real.pi / 2) c_b₂ c_21 c_τ c_δ le_rfl
    (by linarith only [c_start, c_δ, Real.pi_pos])
  have hε0 : (0 : ℝ) ≤ 1 / (500 * (k : ℝ)) := by positivity
  have hw1 : 2 * wallDelta k ≤ 3 * wallDelta k := by linarith only [c_δ]
  have hw2 : 3 * wallDelta k + 2 * wallDelta k ≤ Real.pi := by linarith only [c_δπ, c_δ]
  have hbK := radarRateB_mul_wallK hk1
  have hv2 := two_fifths_le_vRel_half_one
  have hnum0 : 0 ≤ Real.pi / 2 - 6 * wallDelta k := by linarith only [c_δπ, c_δ]
  have tM0 : 0 ≤ midTM k M := by
    unfold midTM
    exact add_nonneg c_τ (div_nonneg hnum0 hb₁0.le)
  have tMb : midTM k M ≤ midTbM k M := by
    unfold midTM midTbM
    have h1 : (Real.pi / 2 - 6 * wallDelta k) / radarRateB k
        ≤ (Real.pi / 2 - 6 * wallDelta k) / radarRateB' k :=
      div_le_div_of_nonneg_left hnum0 c_b₂ c_21
    have h2 : (Real.pi / 2 - 6 * wallDelta k) / radarRateB' k
        ≤ (Real.pi / 2 - wallDelta k) / radarRateB' k :=
      div_le_div_of_nonneg_right (by linarith only [c_δ]) c_b₂.le
    linarith only [h1, h2]
  have tbc : midTbM k M ≤ midTcM k M := by
    unfold midTbM midTcM
    have h1 : (Real.pi / 2 - wallDelta k) / radarRateB' k
        ≤ (Real.pi / 2 + wallDelta k) / radarRateB k := by
      rw [div_le_div_iff₀ c_b₂ hb₁0]
      nlinarith only [c_lev, c_δ, c_b₂, hπ, c_21]
    linarith only [h1]
  have tc8 : midTcM k M ≤ 8 * wallK k := by
    unfold midTcM
    have h1 : (Real.pi / 2 + wallDelta k) / radarRateB k ≤ 5 * wallK k := by
      rw [div_le_iff₀ hb₁0]
      have e : 5 * wallK k * radarRateB k = 5 * (radarRateB k * wallK k) := by ring
      rw [e, hbK]
      linarith only [hv2, c_δπ, c_δ, Real.pi_lt_d2]
    linarith only [h1, sτ, hK0]
  obtain ⟨gV, hΨB, hgV0, hgV5, hswV⟩ :=
    wall_moving_clock_swing_fine (j := k) (M := M) (by omega) hkN hNpos hM hΔ0 hΔ12
  obtain ⟨gP, hΨA, hgP0, hgP5, hswP⟩ :=
    far_wall_clock_swing_fine (j := k) (M := M) (by omega) hkN hNpos hM hΔ0 hΔ12
      (((Q : ℕ) : ZMod (M + 1)))
  have hbudM : ∀ s, 0 ≤ s → s ≤ midTcM k M →
      4 * lightBudget (wallN k) (wallN k) 1 (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k)
          M 0 (wallGap k))) + s)
        + 4 * lightBudget (wallN k) (wallN k) 1 (-(Real.pi / (2 * ringRate (1200 * wallN k *
            wallN k) M (1 / 2) (wallGap k))) + s)
        ≤ 1 / (500 * (k : ℝ)) * (1 - Real.cos (wallDelta k)) := fun s h0 h1 => by
    obtain ⟨-, b, c⟩ := hbud s h0 (h1.trans tc8)
    linarith only [b, c]
  have hap : ∀ s, 0 ≤ s → s ≤ midTM k M → _ := fun s h0 h1 => cap s h0 h1
  have Hq := wall_meeting_history_moving (j := k) hNpos hNpos hM hΔ0
    (((Q : ℕ) : ZMod (M + 1))) (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap
        k)))) hΨA (w := 3 * wallDelta k)
    (δ := wallDelta k) (ε := 1 / (500 * (k : ℝ))) (ta := midTM k M) (tb := midTbM k M)
    (tc := midTcM k M) c_δ.le hcos hw1 hw2 hε0 tM0 tMb tbc
    ((tMb.trans tbc).trans (tc8.trans sHB)) hbudM
    (fun s h0 h1 => by
      rw [hφQ, hy0, hy1]
      exact cap s h0 h1)
    (fun s h0 h1 => by
      rw [hφQ, hy0, hy1]
      exact cnr s h0 h1)
    (by
      have := sclB _ ((tMb.trans tbc).trans tc8)
      linarith only [this, h24])
    ((sclB _ (by linarith only [tc8, tM0, tMb])).trans (by norm_num)) hgV0 hgV5 hΨB hswV
  have Hp := wall_meeting_history_rest (j := k) hNpos hNpos hM hΔ0
    (((Q : ℕ) : ZMod (M + 1))) (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2)
        (wallGap k)))) hΨB (w := 3 * wallDelta k)
    (δ := wallDelta k) (ε := 1 / (500 * (k : ℝ))) (ta := midTM k M) (tb := midTbM k M)
    (tc := midTcM k M) c_δ.le hcos hw1 hw2 hε0 tM0 tMb tbc
    ((tMb.trans tbc).trans (tc8.trans sHA)) hbudM
    (fun s h0 h1 => by
      rw [hφQ, hy0, hy1]
      exact cap s h0 h1)
    (fun s h0 h1 => by
      rw [hφQ, hy0, hy1]
      exact cnr s h0 h1)
    (by
      have := sclA _ ((tMb.trans tbc).trans tc8)
      linarith only [this, h24])
    ((sclA _ (by linarith only [tc8, tM0, tMb])).trans (by norm_num)) hgP0 hgP5 hΨA hswP
  obtain ⟨-, wM⟩ := wall_meeting_gate_weights (ε := 1 / (500 * (k : ℝ))) hNpos hNpos hM hΔ0
    (((Q : ℕ) : ZMod (M + 1))) (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap
        k))))
    (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)))) hΨA hΨB c_δ.le
        hcos hw1 hw2 tM0 tMb tbc hbudM
    (fun s h0 h1 => by
      rw [hφQ, hy0, hy1]
      exact cap s h0 h1)
    (fun s h0 h1 => by
      rw [hφQ, hy0, hy1]
      exact cnr s h0 h1)
  have hYs : ∀ s' (q : GenArena ((ZMod (M + 1) × Fin 2) × Fin 2)),
      |arenaObs (siteSel (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) s' * levelSwap (ZMod
          (M + 1) × Fin 2)) q|
        ≤ arenaObs (siteSel (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) s') q :=
    fun s' q => abs_arenaObs_siteSel_mul_levelSwap_le (fun x : ZMod (M + 1) × Fin 2 => x.1) s' q
  have mV : 1 / (24 * (k : ℝ)) + 2 * gV * (1 / (500 * (k : ℝ))) * midTM k M ≤ 1 / 100 := by
    have h1 := sclB (midTM k M) ((tMb.trans tbc).trans tc8)
    have h2 : 2 * gV * (1 / (500 * (k : ℝ))) * midTM k M ≤ 2 * (ringRate (1200 * wallN k * wallN
        k) M (1 / 2) (wallGap k) / 5) * (1 / (500 * (k : ℝ))) * midTM k M := by
      have : 0 ≤ (1 / (500 * (k : ℝ))) * midTM k M := mul_nonneg hε0 tM0
      nlinarith only [this, hgV5]
    linarith only [h1, h2, h24]
  have mP : 1 / (24 * (k : ℝ)) + 2 * gP * (1 / (500 * (k : ℝ))) * midTM k M ≤ 1 / 100 := by
    have h1 := sclA (midTM k M) ((tMb.trans tbc).trans tc8)
    have h2 : 2 * gP * (1 / (500 * (k : ℝ))) * midTM k M ≤ 2 * (ringRate (1200 * wallN k * wallN
        k) M 0 (wallGap k) / 5) * (1 / (500 * (k : ℝ))) * midTM k M := by
      have : 0 ≤ (1 / (500 * (k : ℝ))) * midTM k M := mul_nonneg hε0 tM0
      nlinarith only [this, hgP5]
    linarith only [h1, h2, h24]
  have clQ : ∀ s t, midTbM k M ≤ s → s ≤ t → t ≤ midTcM k M →
      |coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1
          + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gV)
            (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨA))
                (deviceRay _ hΨB) t
        - coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
            (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gV)
            (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨA))
                (deviceRay _ hΨB) s| ≤ 1 / 100 := by
    intro s t hs hst ht
    have h := coincShift_closed_le (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
      (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1) (3 *
          wallDelta k) k' k'')
      (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap k))
      (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap
          k)) hYs (-gV)
      (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨA))
          (deviceRay _ hΨB) hε0 wM s t hs hst ht
    rw [abs_neg, abs_of_pos hgV0] at h
    have h1 := sclB (midTcM k M - midTbM k M) (by linarith only [tc8, tM0, tMb])
    have h2 : 2 * gV * (1 / (500 * (k : ℝ))) * (midTcM k M - midTbM k M)
        ≤ 2 * (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) / 5) * (1 / (500 * (k :
            ℝ))) * (midTcM k M - midTbM k M) := by
      have : 0 ≤ (1 / (500 * (k : ℝ))) * (midTcM k M - midTbM k M) := mul_nonneg hε0
          (sub_nonneg.2 tbc)
      nlinarith only [this, hgV5]
    linarith only [h, h1, h2]
  have clP : ∀ s t, midTbM k M ≤ s → s ≤ t → t ≤ midTcM k M →
      |coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1
          + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k'' k')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gP)
            (deviceRay _ hΨB) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                (deviceShift_ne_zero _ hΨA)) t
        - coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
            (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k'' k')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gP)
            (deviceRay _ hΨB) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                (deviceShift_ne_zero _ hΨA)) s| ≤ 1 / 100 := by
    intro s t hs hst ht
    have h := coincShift_closed_le (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
      (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1) (3 *
          wallDelta k) k'' k')
      (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap k))
      (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap
          k)) hYs (-gP)
      (deviceRay _ hΨB) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
          (deviceShift_ne_zero _ hΨA)) hε0
      (fun u hbu hu => by
        have h1 := wM u hbu hu
        rw [← arenaObs_coincProj_prodRay_swap (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
          (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1) (3
              * wallDelta k) k' k'')] at h1
        exact h1) s t hs hst ht
    rw [abs_neg, abs_of_pos hgP0] at h
    have h1 := sclA (midTcM k M - midTbM k M) (by linarith only [tc8, tM0, tMb])
    have h2 : 2 * gP * (1 / (500 * (k : ℝ))) * (midTcM k M - midTbM k M)
        ≤ 2 * (ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) / 5) * (1 / (500 * (k : ℝ))) *
            (midTcM k M - midTbM k M) := by
      have : 0 ≤ (1 / (500 * (k : ℝ))) * (midTcM k M - midTbM k M) := mul_nonneg hε0
          (sub_nonneg.2 tbc)
      nlinarith only [this, hgP5]
    linarith only [h, h1, h2]
  refine ⟨gP, gV, hΨA, hΨB, hgP0, hgV0, Hq, Hp, tc8, mV, mP, clQ, clP,
    fun σ hσ0 hσ1 Nq Np bq bp => ?_⟩
  -- the error
  have hv := vRel_half_one
  have hs : 89 / 100 ≤ Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hv.1, hv.2])
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := radar_error_pieces hK0 hX hKX hΔK ha1 ha2 hb1 hb2
    hb3 hb4 c_τ (by
      have h1 : radarTau k M * wallGap k
          = Real.pi * (wallGap k / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2)
            (wallGap k))) := by
        rw [radarTau]
        ring
      rw [h1]
      have h2 : wallGap k / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k))
          ≤ 1 := by
        rw [div_le_one (by linarith only [hRB0])]
        linarith only [hR1]
      nlinarith only [h2, Real.pi_pos]) (radarRateB_mul_wallK hk1) (δ := wallDelta k) rfl
  -- the rate tolerance
  have hκ0 : 0 ≤ wallGap k
      + (ringLen (1200 * wallN k * wallN k) / (M + 1 : ℕ)) ^ 2 * (1 / 2) ^ 3 / 6 := by
    have := hΔ0
    positivity
  have hκ : (wallGap k
      + (ringLen (1200 * wallN k * wallN k) / (M + 1 : ℕ)) ^ 2 * (1 / 2) ^ 3 / 6)
        * (8 * wallK k) ≤ 8 * (k : ℝ) + 1 := by
    have hN1 : (1 : ℝ) ≤ wallN k := by exact_mod_cast hNpos
    have hKc : ((1200 * wallN k * wallN k : ℕ) : ℝ) = wallK k := by
      rw [wallK]
      push_cast
      ring
    have hKe : wallK k = 1200 * (wallN k : ℝ) * wallN k := rfl
    have hL : 210000 * (wallN k : ℝ) ^ 2 * wallN k ≤ ((M + 1 : ℕ) : ℝ) := by
      have : 210000 * wallN k ^ 2 * wallN k ≤ M + 1 := by omega
      exact_mod_cast this
    have hL0 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    set x : ℝ := ringLen (1200 * wallN k * wallN k) / ((M + 1 : ℕ) : ℝ) with hx
    have hx0 : 0 ≤ x := by
      rw [hx, ringLen]
      positivity
    have hxL : x * ((M + 1 : ℕ) : ℝ) = 2 * Real.pi * wallK k := by
      rw [hx, ringLen, hKc]
      field_simp
    have hxN : x * wallN k ≤ 1 / 25 := by
      have h1 : x * (210000 * (wallN k : ℝ) ^ 2 * wallN k) ≤ 2 * Real.pi * wallK k := by
        rw [← hxL]
        exact mul_le_mul_of_nonneg_left hL hx0
      have h2 : 2 * Real.pi * wallK k ≤ 8400 * ((wallN k : ℝ) * wallN k) := by
        rw [hKe]
        nlinarith only [Real.pi_lt_d2, mul_pos (lt_of_lt_of_le one_pos hN1)
          (lt_of_lt_of_le one_pos hN1)]
      have h3 : x * wallN k * (210000 * ((wallN k : ℝ) * wallN k))
          ≤ 1 / 25 * (210000 * ((wallN k : ℝ) * wallN k)) := by
        nlinarith only [h1, h2]
      exact le_of_mul_le_mul_right h3 (by nlinarith only [hN1])
    have hxN0 : 0 ≤ x * wallN k := mul_nonneg hx0 (by linarith only [hN1])
    have hsq2 : (x * wallN k) ^ 2 ≤ (1 / 25) ^ 2 := pow_le_pow_left₀ hxN0 hxN 2
    have e : (wallGap k + x ^ 2 * (1 / 2) ^ 3 / 6) * (8 * wallK k)
        = 8 * (wallGap k * wallK k) + 200 * (x * wallN k) ^ 2 := by
      rw [hKe]
      ring
    rw [e, hΔK]
    nlinarith only [hsq2]
  have hRA0 : 0 < ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) := by
    rw [hRA]
    exact hΔ0
  have hs0 : 0 ≤ Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one, by nlinarith only [sq_nonneg (vRel 1 1 (1 / 2))]⟩
  have hκr := wall_observer_clock_rate_relation (K := 1200 * wallN k * wallN k)
    (by positivity) M hΔ0 (p := 1 / 2) (by norm_num)
  have hκA : |ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) - 1 * ringRate (1200 * wallN k
      * wallN k) M 0 (wallGap k)| ≤ 0 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) := by
          simp
  have hq0 : 0 < wallK k / (k : ℝ) := div_pos hK0 hX0
  have hkin : midTM k M - Real.pi / 2 * wallK k / vRel 1 1 (1 / 2)
      = radarTau k M + (Real.pi - 6 * wallDelta k) / radarRateB k
        - Real.pi * wallK k / vRel 1 1 (1 / 2) := by
    unfold midTM
    rw [← hbK]
    have hb' := hb₁0.ne'
    have hK' := hK0.ne'
    field_simp
    ring
  have g7' : |midTM k M - Real.pi / 2 * wallK k / vRel 1 1 (1 / 2)| ≤ 16 / 5 * (wallK k / k) := by
    rw [hkin]
    exact g7
  have hgap : midTbM k M - midTM k M ≤ 18 * (wallK k / (10 ^ 5 * (k : ℝ))) := by
    have h1 : Real.pi / 2 / radarRateB k ≤ Real.pi / 2 / radarRateB' k :=
      div_le_div_of_nonneg_left (by positivity) c_b₂ c_21
    have e : midTbM k M - midTM k M
        = radarTau k M + (Real.pi - wallDelta k) / radarRateB' k
          - (radarTau k M + (Real.pi - 6 * wallDelta k) / radarRateB k)
          - (Real.pi / 2 / radarRateB' k - Real.pi / 2 / radarRateB k) := by
      unfold midTbM midTM
      have hb' := hb₁0.ne'
      have hb2' := c_b₂.ne'
      field_simp
      ring
    rw [e]
    linarith only [g3, h1]
  have hκk : 8 * (k : ℝ) + 1 ≤ wallK k / k := by
    rw [le_div_iff₀ hX0]
    nlinarith only [hKX, hX]
  have hκt : (wallGap k + (ringLen (1200 * wallN k * wallN k) / (M + 1 : ℕ)) ^ 2 * (1 / 2) ^ 3 /
      6) * midTM k M ≤ wallK k / k :=
    ((mul_le_mul_of_nonneg_left ((tMb.trans tbc).trans tc8) hκ0).trans hκ).trans hκk
  have hgV5' : gV ≤ wallGap k / 5 := by linarith only [hgV5, hR2]
  have hgP5' : gP ≤ wallGap k / 5 := by linarith only [hgP5, hRA]
  have gQ := gatedErr_div_le hK0 hX hΔK hgV0.le hgV5' tMb hgap
  have gPm := gatedErr_div_le hK0 hX hΔK hgP0.le hgP5' tMb hgap
  have hσq : σ / wallGap k = σ * (wallK k / k) := by
    have hK0' := hK0.ne'
    have hΔ0' := hΔ0.ne'
    rw [← hΔK]
    field_simp
  have hq := abs_div_sub_le_of_rate hRA0 hs0 hs1 hκr tM0
    (le_refl |midTM k M - Real.pi / 2 * wallK k / vRel 1 1 (1 / 2)|) bq
  have hp := abs_div_sub_le_of_rate hRA0 zero_le_one le_rfl hκA tM0
    (le_refl |midTM k M - Real.pi / 2 * wallK k / vRel 1 1 (1 / 2)|) bp
  rw [one_mul, zero_mul, add_zero] at hp
  rw [hRA, add_div, hσq] at hq hp
  have hσk : 0 ≤ σ * (wallK k / k) := mul_nonneg hσ0 hq0.le
  exact ⟨hq.trans (by linarith only [gQ, hκt, g7', hq0, hσk]),
    hp.trans (by linarith only [gPm, g7', hq0, hσk])⟩

end CSD.RecordLayer

end
