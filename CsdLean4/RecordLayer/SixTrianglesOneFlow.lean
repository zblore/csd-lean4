/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TowerRun
public import CsdLean4.RecordLayer.CopiesCarrier
public import CsdLean4.RecordLayer.TriangleOpenPreparation
public import CsdLean4.RecordLayer.ClockReadingSixTriangles
public import CsdLean4.LF4.TowerVolume

/-!
# Six triangles of clocks in one flow

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (work packages 1 and 2; the edge N8 → N9 of
`specs/operational-spacetime-architecture.md` in `3 + 1`, in one system), towards #298 and
#446. No new assumption.

`torus_family_form_of_six_triangles` (`RecordLayer/ClockReadingSixTriangles.lean`) builds a
form on `3 + 1` dimensions from thirty-six tick counts of thirty-six separate runs, and nothing
there says that the resting clock of one triangle is that of another. Here there is one run:
thirteen copies of the family's clock in one carrier (`RecordLayer/CopiesCarrier.lean`), one at
rest and two for each of the six directions, with thirty-six gated pointers in one flow
(`RecordLayer/TowerRun.lean`), from a set of starts of non-zero volume.

* `famClockH`, `ThirteenIdx`;
* ★★★ `copies_pointer_robust_reading` — one pointer of the thirty-six, off the fibre where the
  profiles vanish: if its two clocks alone have the history of a meeting, the pointer in the
  one flow has a count within `(c_B + 1) Q` of the reading;
* `famRay`, `sixDirN`, `clockRayN`, `sixClockRays` — the thirteen placed clocks; `kindA`,
  `kindA2`, `kindB`, `kA`, `kB`, `sixGates` — the thirty-six gates; `sixTrianglesRun`,
  `IsPtrCount`;
* ★★★ `six_triangles_dir` — the triangle in the direction `sixDir i`, in the one flow: its
  three readings are within `17 Q`, `18 Q`, `21 Q` of `(4/5) T`, `(4/5) T`, `2 T`;
* ★★★ `torus_family_six_triangles_one_flow` — **in the one flow the form of the eighteen
  readings is within `47/(100 k)` of the Minkowski form in every entry, the six readings of the
  one resting clock are within `42 Q` of each other, and for `k ≥ 2` the form has signature
  `(1, 3)`**;
* `gatedStart_coords`, `nearStartTower`, `towerMu_nearStartTower_pos`, `sixStartSet`,
  ★★ `towerVolume_sixStartSet_pos` — **the starts have non-zero symplectic volume**.

## Exact scope

* **One carrier, no term between clocks.** The thirteen clocks are copies with the same
  matrix; the carrier's matrix is their sum. The only coupling is each pointer's term,
  "these two clocks are near" times the second clock's level swap times the pointer's profile.
  The pointers act back on the carrier: the statement is off the fibre where the profiles
  vanish, with the carrier's matrix changed by at most `36 (16/(10 Q)) ρ`.
* **The clocks are placed, not sent.** The clock along `sixDir i` starts at `−800 Q k · sixDir i`
  and the clock along its reverse at `4896 Q k · sixDir i`; all twelve pass the resting clock
  near the flow time `1000 Q k`, and the six returning clocks pass it near `6120 Q k`. Each
  triangle's out and back legs are two clocks, as in `torus_family_triangle_three_clocks`.
* **The region of starts shrinks with `k`**: the ray within `1/(5 · 10⁶ k)` of the placed
  clocks' ray and the pointer angles within `1/(2 · 10¹² k²)` of `(1/12, 0)` (against
  `1/(2 · 10¹¹ k²)` for six pointers: the bound on the back-reaction counts the pointers).
  It has non-zero volume at each `k`; that is not robustness uniform in `k`.
* **The one resting clock is read by twelve pointers**, two for each triangle. The agreement
  of its six readings within `42 Q` follows from each being within `21 Q` of `2 T`; it is a
  consequence of the bounds, not a new test.
* **Supplied:** the unit `T = 2560 Q k` of time and of length, the legs' speed `3/5`, the rest
  tick, and the relabelling `e` of the carrier's index. The comparison is with the Minkowski
  entries. The signature needs `k ≥ 2`.
* **One speed**, six of the thirty directions of length `3`.

References: `specs/BACKLOG.md` #447, #446, #298; `specs/operational-spacetime-architecture.md`
(N8, N9); `RecordLayer/TowerRun.lean` (`towerGatedRun_pointer`, `norm_fibreHn_sub_le`);
`RecordLayer/CopiesCarrier.lean` (`freeShift_copies_pair`);
`RecordLayer/TriangleOpenPreparation.lean` (`family_pointer_robust_reading`,
`torus_family_triangle_robust`); `RecordLayer/TorusFamilyMeetingHistory.lean`
(`torus_family_meeting_history`); `RecordLayer/TriangleVelocityFamily.lean` (`dirRate_mem`,
`dirLo`); `RecordLayer/ClockReadingSixTriangles.lean` (`sixDir`,
`torus_family_form_of_six_triangles`); `RecordLayer/FormFromTriangles.lean` (`gram6`,
`form4_lorentzian_of_near`); `LF4/TowerVolume.lean` (`towerVolume_apply`, `towerMu`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

variable {L : ℕ} [NeZero L]

/-- **The family's clock**: the device of rest energies `μ₀ = π/(2048 k)` and `μ₀ + 16/Q`. -/
abbrev famClockH (L : ℕ) (Q k : ℕ) : Matrix (ChartIdx L) (ChartIdx L) ℂ :=
  deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
    (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ))

theorem famClockH_isHermitian (L : ℕ) (Q k : ℕ) : (famClockH L Q k).IsHermitian :=
  deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ))

/-- The index of thirteen clocks. -/
abbrev ThirteenIdx (L : ℕ) : Type := CopiesIdx (ChartIdx L) (11 + 2)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **One pointer of thirteen clocks with thirty-six pointers, off the fibre where the
profiles vanish.** Thirteen copies of the family's clock with any rays `p`, thirty-six Hermitian
observables `Gs` of norm at most `1`, in the one flow from the product ray turned by `V` within
`1/(5 · 10⁶ k)` of the identity and pointer angles within `1/(2 · 10¹² k²)` of `(1/12, 0)`. If
observable `j` is "the two clocks are near" for the copies `a` and `a.succAbove b`, those two
are clocks placed at `Q k · c₁` and `Q k · c₂`, and for the two clocks alone the pointer of the
gate with offset `c₂ − c₁` has the history of a meeting at `T = τ Q k` (rate `R`, amplitude
`A`): then at every reading time within `T/(W k)` of `T` pointer `j` has a count whose product
with the rest tick is within `(c_B + 1) Q` of `ρ T`. -/
theorem copies_pointer_robust_reading {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    {N : ℕ} (e : ThirteenIdx L ≃ Fin (N + 1)) (p : Fin (11 + 2) → GenArena (ChartIdx L))
    (Gs : ℕ → Matrix (ThirteenIdx L) (ThirteenIdx L) ℂ) (hGs : ∀ j, (Gs j).IsHermitian)
    (hGn : ∀ j, ‖Gs j‖ ≤ 1) (θ : ℕ → KTorus)
    (hθ : ∀ j, NearStart (1 / (2 * 10 ^ 12 * (k : ℝ) ^ 2)) (θ j))
    (V : Matrix.unitaryGroup (ThirteenIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (5 * 10 ^ 6 * (k : ℝ)))
    (j : Fin (35 + 1)) (a : Fin (11 + 2)) (b : Fin (11 + 1)) (c₁ c₂ cv : Fin 3 → ℤ)
    (hcv : cv = c₂ - c₁) (p₁ p₂ : GenArena (ChartIdx L))
    (hpa : p a = placedRay L Q k c₁ p₁) (hpb : p (a.succAbove b) = placedRay L Q k c₂ p₂)
    (hGj : Gs j = pairObs (copiesPairEquiv (ChartIdx L) 11 a b) (clocksNearGate L k))
    {τ D W ρ R A cB : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 6120) (hD : 1 ≤ D) (hDW : D ≤ W)
    (hW : 1000 ≤ W) (hR : 0 < R) (hr1 : ρ * (16 / (Q : ℝ)) ≤ R)
    (hr2 : R ≤ (ρ + 1 / (10 ^ 6 * (k : ℝ))) * (16 / (Q : ℝ))) (hρ : 4 / 5 ≤ ρ)
    (hAl : 19 / 100 ≤ A) (hAu : A ≤ 1 / 4)
    (hS : ∀ t, 0 ≤ t → t ≤ τ * Q * k - τ * Q * k / (D * k) →
      |coincShift (famClockH_isHermitian L Q k) (famClockH_isHermitian L Q k)
          (clocksGate L Q k cv) (-(16 / (10 * (Q : ℝ)))) p₁ p₂ t - A * (1 - Real.cos (R * t))|
        ≤ 41 / 1000)
    (hC : ∀ s t, τ * Q * k - τ * Q * k / (W * k) ≤ s → s ≤ t →
      t ≤ τ * Q * k + τ * Q * k / (W * k) →
      |coincShift (famClockH_isHermitian L Q k) (famClockH_isHermitian L Q k)
          (clocksGate L Q k cv) (-(16 / (10 * (Q : ℝ)))) p₁ p₂ t
        - coincShift (famClockH_isHermitian L Q k) (famClockH_isHermitian L Q k)
          (clocksGate L Q k cv) (-(16 / (10 * (Q : ℝ)))) p₁ p₂ s| ≤ 1 / 1000)
    (hB : famMovB τ D W + (ρ - 4 / 5) * (τ / D) ≤ cB) {t : ℝ}
    (ht : |t - τ * Q * k| ≤ τ * Q * k / (W * k)) :
    ∃ n : ℕ, IsTickCount {x : Tower N 35 | towerPointers N 35 x j ∈ readyArc 2}
        {x : Tower N 35 | towerPointers N 35 x j ∈ displayArc}
        (towerGatedRun e (copiesH (famClockH L Q k) (11 + 2)) Gs
          (f := fun _ => scaledTrainF (16 / (10 * (Q : ℝ))))
          (fun _ => scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
          (fun _ => contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) 35
          (arenaKick V (copiesRay (11 + 2) p)) θ) t n
      ∧ |(n : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - ρ * (τ * Q * k)| ≤ (cB + 1) * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  set g : ℝ := 16 / (10 * (Q : ℝ)) with hg
  have hg0 : 0 < g := by rw [hg]; positivity
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : ℝ, ρ' = 1 / (2 * 10 ^ 12 * (k : ℝ) ^ 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ' := by rw [hρ']; positivity
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  have hρ1000 : ρ' ≤ 1 / 1000 := by
    rw [hρ', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [← hρ'] at hθ
  have hgabs : |g| ≤ g := (abs_of_pos hg0).le
  have hnear : ∀ i, |(scaledTrainF_periodic g).lift (θ i).2| ≤ g * ρ'
      ∧ |(scaledTrainF_periodic g).deriv_periodic.lift (θ i).2| ≤ g
      ∧ |(scaledTrainF_periodic g).deriv_periodic.lift (θ i).2 - -g| ≤ g * (7 * ρ') :=
    fun i => by
      obtain ⟨η, x, hη, hx, h1, h2⟩ := hθ i
      exact scaledTrainF_near (g := g) h2 hgabs hx.le
  obtain ⟨η, x, hη, hx, hθ1, hθ2⟩ := hθ j
  have hDev := famClockH_isHermitian L Q k
  have hPmm := compositeH_isHermitian hDev hDev
  have hH := copiesH_isHermitian hDev (11 + 2)
  set P : GenArena (ThirteenIdx L) := copiesRay (11 + 2) p with hP
  have hF := fibreHn_isHermitian hH hGs (fun i => (scaledTrainF_periodic g).lift (θ i).2) 35
  have hrun := fun t => towerGatedRun_pointer e hH hGs
    (f := fun _ => scaledTrainF g) (fun _ => scaledTrainF_periodic g)
    (fun _ => contDiff_scaledTrainF g) 35 (arenaKick V P) θ hF t j
  have hDsp : ∀ s, coincShift hDev hDev (clocksGate L Q k cv) (-g) p₁ p₂ s
      = freeShift hH (Gs j) (-g) P s := fun s => by
    rw [coincShift_eq_freeShift, hGj, hP,
      freeShift_copies_pair hDev (clocksNearGate L k) (-g) 11 a b p s, hpa, hpb,
      freeShift_clocksNearGate_placed hDev c₁ c₂, hcv]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 6200 * (Q : ℝ) * k := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hgT : g * T = 9920 * k := by
    rw [hg, hT]
    field_simp
    ring
  have htc0 : 0 ≤ τ * Q * k + τ * Q * k / (W * k) := by positivity
  have htcT : τ * Q * k + τ * Q * k / (W * k) ≤ T := by
    have hQk : 0 < (Q : ℝ) * k := by positivity
    have h1 : τ * Q * k / (W * k) ≤ τ * Q * k / 1000 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    have h2 : τ * Q * k = τ * (Q * k) := by ring
    rw [hT]
    nlinarith
  have hE : ‖fibreHn (copiesH (famClockH L Q k) (11 + 2)) Gs
      (fun i => (scaledTrainF_periodic g).lift (θ i).2) 35
        - copiesH (famClockH L Q k) (11 + 2)‖ ≤ 36 * (g * ρ') := by
    refine (norm_fibreHn_sub_le _ _ _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => g * ρ') fun i _ => ?_).trans (le_of_eq ?_)
    · have := mul_le_mul (hnear i).1 (hGn i) (norm_nonneg _) (by positivity)
      linarith
    · simp
  obtain ⟨vb, hvb⟩ : ∃ vb : ℝ, vb = 1 / (5 * 10 ^ 6 * (k : ℝ)) := ⟨_, rfl⟩
  have hvb0 : 0 ≤ vb := by rw [hvb]; positivity
  rw [← hvb] at hV
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = ρ' * (144 * g ^ 2 * T + 14 * g) + 4 * g * vb :=
    ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hz0 := abs_nonneg ((scaledTrainF_periodic g).deriv_periodic.lift (θ j).2)
  have hG0 := norm_nonneg (Gs j)
  have hE0 := norm_nonneg (fibreHn (copiesH (famClockH L Q k) (11 + 2)) Gs
      (fun i => (scaledTrainF_periodic g).lift (θ i).2) 35
        - copiesH (famClockH L Q k) (11 + 2))
  have s1 : |(scaledTrainF_periodic g).deriv_periodic.lift (θ j).2| * ‖Gs j‖ ≤ g * 1 :=
    mul_le_mul (hnear j).2.1 (hGn j) hG0 hg0.le
  have s2 := mul_le_mul s1 htcT htc0 (by positivity : (0 : ℝ) ≤ g * 1)
  have s3 := mul_le_mul s2 hE hE0 (by positivity : (0 : ℝ) ≤ g * 1 * T)
  have s4 : |(scaledTrainF_periodic g).deriv_periodic.lift (θ j).2 - -g| * ‖Gs j‖
      ≤ g * (7 * ρ') * 1 := mul_le_mul (hnear j).2.2 (hGn j) hG0 (by positivity)
  have s5 : ‖Gs j‖ * ‖V.val - 1‖ ≤ 1 * vb := mul_le_mul (hGn j) hV (norm_nonneg _) zero_le_one
  have s6 := mul_le_mul_of_nonneg_left s5 (by positivity : (0 : ℝ) ≤ 4 * g)
  have hrate : 4 * |(scaledTrainF_periodic g).deriv_periodic.lift (θ j).2| * ‖Gs j‖
        * (τ * Q * k + τ * Q * k / (W * k))
        * ‖fibreHn (copiesH (famClockH L Q k) (11 + 2)) Gs
            (fun i => (scaledTrainF_periodic g).lift (θ i).2) 35
          - copiesH (famClockH L Q k) (11 + 2)‖
      + 2 * |(scaledTrainF_periodic g).deriv_periodic.lift (θ j).2 - -g| * ‖Gs j‖
      + 4 * g * ‖Gs j‖ * ‖V.val - 1‖ ≤ lam := by
    have e : 4 * (g * 1 * T * (36 * (g * ρ'))) + 2 * (g * (7 * ρ') * 1) + 4 * g * (1 * vb)
        = lam := by rw [hlam]; ring
    linarith only [s3, s4, s6, e]
  have hlamT : lam * (τ * Q * k + τ * Q * k / (W * k)) ≤ 1 / 50 := by
    refine (mul_le_mul_of_nonneg_left htcT hlam0).trans ?_
    have e : lam * T = ρ' * (144 * (g * T) ^ 2 + 14 * (g * T)) + 4 * (g * T) * vb := by
      rw [hlam]; ring
    have e1 : ρ' * (144 * (g * T) ^ 2 + 14 * (g * T)) ≤ 8 / 1000 := by
      rw [hgT, hρ', one_div, inv_mul_le_iff₀ (by positivity)]
      nlinarith
    have e2 : 4 * (g * T) * vb ≤ 8 / 1000 := by
      rw [hgT, hvb, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    rw [e]
    linarith
  obtain ⟨n, hn, rd⟩ := family_pointer_robust_reading hH hF (Gs j) P V
    (π := fun x : Tower N 35 => towerPointers N 35 x j)
    (γ := towerGatedRun e (copiesH (famClockH L Q k) (11 + 2)) Gs
      (f := fun _ => scaledTrainF g) (fun _ => scaledTrainF_periodic g)
      (fun _ => contDiff_scaledTrainF g) 35 (arenaKick V P) θ)
    (θ := θ j) (Q := Q) (k := k) (τ := τ) (D := D) (W := W) (ρ := ρ)
    (lam := lam) (cB := cB) hQ0 hk1 hτ0 hD hDW hrun hθ1 (hGn j) hR hr1 hr2 hρ hAl hAu
    (fun t h0 h1 => by rw [← hDsp]; exact hS t h0 h1)
    (fun s t h0 h1 h2 => by rw [← hDsp, ← hDsp]; exact hC s t h0 h1 h2)
    hrate (hη.le.trans hρ1000) hlamT hB ht
  exact ⟨n, hn, rd⟩

/-! ### The thirteen clocks and the thirty-six gates -/

/-- A clock of the family in the window `lo`, as a ray. -/
abbrev famRay {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (lo : Fin 3 → ℤ) : GenArena (ChartIdx L) :=
  Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo)

/-- The six directions, indexed by `ℕ`. -/
def sixDirN (m : ℕ) : Fin 3 → ℤ := if h : m < 6 then sixDir ⟨m, h⟩ else ![3, 0, 0]

theorem sixDirN_val (i : Fin 6) : sixDirN i = sixDir i := by
  simp [sixDirN, i.isLt]

/-- **The thirteen clocks, by number**: `0` the resting clock at the origin; `2 i + 1` the clock
along `sixDir i`, placed at `−800 Q k · sixDir i`; `2 i + 2` the clock along `−sixDir i`,
placed at `4896 Q k · sixDir i`. -/
def clockRayN {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (m : ℕ) : GenArena (ChartIdx L) :=
  if m = 0 then placedRay L Q k 0 (famRay hk hQ hL 0)
  else if m % 2 = 1 then
    placedRay L Q k (fun l => -800 * sixDirN ((m - 1) / 2) l)
      (famRay hk hQ hL (dirLo Q (sixDirN ((m - 1) / 2))))
  else
    placedRay L Q k (fun l => 4896 * sixDirN ((m - 2) / 2) l)
      (famRay hk hQ hL (dirLo Q (-sixDirN ((m - 2) / 2))))

/-- **The thirteen clocks.** -/
def sixClockRays {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k) :
    Fin (11 + 2) → GenArena (ChartIdx L) := fun x => clockRayN hk hQ hL x.val

section Rays

variable {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)

theorem clockRayN_zero (_i : Fin 6) :
    clockRayN hk hQ hL 0 = placedRay L Q k 0 (famRay hk hQ hL 0) := by
  simp [clockRayN]

theorem clockRayN_out (i : Fin 6) :
    clockRayN hk hQ hL (2 * i + 1)
      = placedRay L Q k (fun l => -800 * sixDir i l) (famRay hk hQ hL (dirLo Q (sixDir i))) := by
  have h1 : ¬ (2 * (i : ℕ) + 1 = 0) := by omega
  have h2 : (2 * (i : ℕ) + 1) % 2 = 1 := by omega
  have h3 : (2 * (i : ℕ) + 1 - 1) / 2 = i := by omega
  simp only [clockRayN, h1, h2, h3, ↓reduceIte, sixDirN_val]

theorem clockRayN_back (i : Fin 6) :
    clockRayN hk hQ hL (2 * i + 2)
      = placedRay L Q k (fun l => 4896 * sixDir i l)
          (famRay hk hQ hL (dirLo Q (-sixDir i))) := by
  have h1 : ¬ (2 * (i : ℕ) + 2 = 0) := by omega
  have h2 : ¬ ((2 * (i : ℕ) + 2) % 2 = 1) := by omega
  have h3 : (2 * (i : ℕ) + 2 - 2) / 2 = i := by omega
  simp only [clockRayN, h1, h2, h3, ↓reduceIte, sixDirN_val]

end Rays

/-- The first clock of pointer `κ` of triangle `i`: the pairs are (rest, out), (out, rest),
(back, out), (out, back), (rest, back), (back, rest). -/
def kindA (i κ : ℕ) : ℕ :=
  if κ = 0 then 0 else if κ = 1 then 2 * i + 1 else if κ = 2 then 2 * i + 2
  else if κ = 3 then 2 * i + 1 else if κ = 4 then 0 else 2 * i + 2

/-- The second clock of pointer `κ` of triangle `i`. -/
def kindA2 (i κ : ℕ) : ℕ :=
  if κ = 0 then 2 * i + 1 else if κ = 1 then 0 else if κ = 2 then 2 * i + 1
  else if κ = 3 then 2 * i + 2 else if κ = 4 then 2 * i + 2 else 0

/-- The second clock's position among the other twelve. -/
def kindB (i κ : ℕ) : ℕ :=
  if κ = 0 then 2 * i else if κ = 1 then 0 else if κ = 2 then 2 * i + 1
  else if κ = 3 then 2 * i + 1 else if κ = 4 then 2 * i + 1 else 0

/-- The first clock, as one of thirteen. -/
def kA (i κ : ℕ) : Fin (11 + 2) := ⟨kindA i κ % 13, Nat.mod_lt _ (by norm_num)⟩

/-- The second clock's position, as one of twelve. -/
def kB (i κ : ℕ) : Fin (11 + 1) := ⟨kindB i κ % 12, Nat.mod_lt _ (by norm_num)⟩

theorem kA_val (i : Fin 6) (κ : ℕ) : ((kA i κ : Fin (11 + 2)) : ℕ) = kindA i κ := by
  have hi := i.isLt
  refine Nat.mod_eq_of_lt ?_
  unfold kindA
  split_ifs <;> omega

theorem kAB_val (i : Fin 6) (κ : ℕ) (hκ : κ < 6) :
    (((kA i κ).succAbove (kB i κ) : Fin (11 + 2)) : ℕ) = kindA2 i κ := by
  have hi := i.isLt
  have hA : ((kA i κ : Fin (11 + 2)) : ℕ) = kindA i κ := kA_val i κ
  have hB : ((kB i κ : Fin (11 + 1)) : ℕ) = kindB i κ := by
    refine Nat.mod_eq_of_lt ?_
    unfold kindB
    split_ifs <;> omega
  unfold Fin.succAbove
  split_ifs with h
  · rw [Fin.lt_def, Fin.val_castSucc, hA, hB] at h
    rw [Fin.val_castSucc, hB]
    unfold kindA kindB at h
    unfold kindA2 kindB
    interval_cases κ <;> simp at h ⊢
  · rw [Fin.lt_def, Fin.val_castSucc, hA, hB] at h
    rw [Fin.val_succ, hB]
    unfold kindA kindB at h
    unfold kindA2 kindB
    interval_cases κ <;> simp at h ⊢

/-- **The thirty-six gates**: gate `6 i + κ` is "the two clocks are near" for pointer `κ` of
triangle `i`, read in the composite of thirteen. -/
def sixGates (L : ℕ) [NeZero L] (k : ℕ) (j : ℕ) : Matrix (ThirteenIdx L) (ThirteenIdx L) ℂ :=
  pairObs (copiesPairEquiv (ChartIdx L) 11 (kA (j / 6) (j % 6)) (kB (j / 6) (j % 6)))
    (clocksNearGate L k)

theorem sixGates_eq (k : ℕ) (i : Fin 6) (κ : ℕ) (hκ : κ < 6) :
    sixGates L k (6 * i + κ)
      = pairObs (copiesPairEquiv (ChartIdx L) 11 (kA i κ) (kB i κ)) (clocksNearGate L k) := by
  have h1 : (6 * (i : ℕ) + κ) / 6 = i := by omega
  have h2 : (6 * (i : ℕ) + κ) % 6 = κ := by omega
  rw [sixGates, h1, h2]

theorem sixGates_isHermitian (k : ℕ) (j : ℕ) : (sixGates L k j).IsHermitian :=
  pairObs_isHermitian _ (clocksNearGate_isHermitian k)

set_option synthInstance.maxSize 4096 in
theorem norm_sixGates_le (k : ℕ) (j : ℕ) : ‖sixGates L k j‖ ≤ 1 :=
  norm_pairObs_idem_invol_le_one _ (coincProj_isHermitian _ _ _) (coincProj_mul_self _ _ _)
    (kronecker_isHermitian Matrix.isHermitian_one (levelSwap_isHermitian _))
    (by rw [← Matrix.mul_kronecker_mul, one_mul, levelSwap_mul_self,
      Matrix.one_kronecker_one])

/-- **The one run of thirteen clocks with thirty-six gated pointers**, from the thirteen placed
clocks' ray turned by `V` and the pointer angles `θ`. -/
def sixTrianglesRun {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    {N : ℕ} (e : ThirteenIdx L ≃ Fin (N + 1)) (V : Matrix.unitaryGroup (ThirteenIdx L) ℂ)
    (θ : ℕ → KTorus) : ℝ → Tower N 35 :=
  towerGatedRun e (copiesH (famClockH L Q k) (11 + 2)) (sixGates L k)
    (f := fun _ => scaledTrainF (16 / (10 * (Q : ℝ))))
    (fun _ => scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (fun _ => contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) 35
    (arenaKick V (copiesRay (11 + 2) (sixClockRays hk hQ hL))) θ

/-- Pointer `j` of the tower has the tick count `n` at the flow time `t`. -/
def IsPtrCount {N : ℕ} (γ : ℝ → Tower N 35) (j : Fin (35 + 1)) (t : ℝ) (n : ℕ) : Prop :=
  IsTickCount {x : Tower N 35 | towerPointers N 35 x j ∈ readyArc 2}
    {x : Tower N 35 | towerPointers N 35 x j ∈ displayArc} γ t n

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **One triangle of the six, in the one flow.** For the direction `sixDir i`: the six
pointers `6 i`, …, `6 i + 5` have tick counts at the reading times; with the rest tick the
moving clock's reading, the returning clock's and the resting clock's are within `17 Q`, `18 Q`
and `21 Q` of `(4/5) T`, `(4/5) T` and `2 T`, `T = 2560 Q k`. -/
theorem six_triangles_dir {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : ThirteenIdx L ≃ Fin (N + 1))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (θ : ℕ → KTorus) (hθ : ∀ j, NearStart (1 / (2 * 10 ^ 12 * (k : ℝ) ^ 2)) (θ j))
    (V : Matrix.unitaryGroup (ThirteenIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (5 * 10 ^ 6 * (k : ℝ))) (i : Fin 6) :
    ∃ N0 N1 N2 N3 N4 N5 : ℕ,
      IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 0, by omega⟩ tAp N0
      ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 1, by omega⟩ tCp N1
      ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 2, by omega⟩ tAq N2
      ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 3, by omega⟩ tBq N3
      ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 4, by omega⟩ tBs N4
      ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 5, by omega⟩ tCs N5
      ∧ |((N2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (N0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - 4 / 5 * (2560 * (Q : ℝ) * k)| ≤ (17 : ℝ) * Q
      ∧ |((N4 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (N3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - 4 / 5 * (2560 * (Q : ℝ) * k)| ≤ (18 : ℝ) * Q
      ∧ |((N5 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (N1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - 2 * (2560 * (Q : ℝ) * k)| ≤ (21 : ℝ) * Q := by
  have hi := i.isLt
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hd := sixDir_sq i
  have hi₀ := sixAxis_two i
  -- pointer 0: Ap
  have hc30 : ∀ l, |((((fun l => -800 * sixDir i l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 2400 := fun l => by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc20 : 1600 ≤ |((((fun l => -800 * sixDir i l) : Fin 3 → ℤ) (sixAxis i) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨R0, A0, hR0, r10, r20, hAl0, hAu0, hS0, hC0⟩ :=
    torus_family_meeting_history (τ := 1000) (D := 580) (W := 4600)
      hk hQ hL 0 (dirLo Q (sixDir i)) 0 (dirMom k (sixDir i))
      (fun l => by simp) (fun l => dirMom_eq_angle hk hQ1 hL (sixDir i) l)
      (4 / 5) le_rfl (by norm_num)
      (fun h1 h2 => dirRate_mem hk hd h1 h2) (fun l => -(4 / 5) * (sixDir i l : ℝ))
      (rest_dir_rel_le hk hd) (fun l => -800 * sixDir i l) (by norm_num) (by norm_num)
      (fun l => by push_cast; ring)
      (fun l => by
        have h2 := div_le_div_of_nonneg_right (hc30 l) (by norm_num : (0 : ℝ) ≤ 4600)
        push_cast at h2 ⊢
        linarith)
      (sixAxis i) ((hc30 (sixAxis i)).trans (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num)
      (by
        have h2 := div_le_div_of_nonneg_right hc20 (by norm_num : (0 : ℝ) ≤ 580)
        push_cast at h2 ⊢
        linarith)
  simp only [Nat.cast_ofNat] at hS0 hC0
  obtain ⟨N0, hN0, rd0⟩ := copies_pointer_robust_reading hk hQ e (sixClockRays hk hQ hL)
    (sixGates L k) (sixGates_isHermitian k) (norm_sixGates_le k) θ hθ V hV
    ⟨6 * i + 0, by omega⟩ (kA i 0) (kB i 0) 0 (fun l => -800 * sixDir i l) (fun l => -800 * sixDir
        i l)
    (by funext l; simp; try ring)
    (famRay hk hQ hL 0) (famRay hk hQ hL (dirLo Q (sixDir i)))
    (by rw [sixClockRays, kA_val i 0]; exact clockRayN_zero hk hQ hL i)
    (by rw [sixClockRays, kAB_val i 0 (by norm_num)]; exact clockRayN_out hk hQ hL i)
    (sixGates_eq k i 0 (by norm_num))
    (τ := 1000) (D := 580) (W := 4600) (ρ := 4 / 5) (cB := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR0 r10 r20 (by norm_num) hAl0 hAu0
    hS0 hC0 (by have := famMovB_dir_p; norm_num at this ⊢; linarith) hAp
  -- pointer 1: Cp
  have hc31 : ∀ l, |((((fun l => 800 * sixDir i l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 2400 := fun l => by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc21 : 1600 ≤ |((((fun l => 800 * sixDir i l) : Fin 3 → ℤ) (sixAxis i) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨R1, A1, hR1, r11, r21, hAl1, hAu1, hS1, hC1⟩ :=
    torus_family_meeting_history (τ := 1000) (D := 580) (W := 4600)
      hk hQ hL (dirLo Q (sixDir i)) 0 (dirMom k (sixDir i)) 0
      (fun l => dirMom_eq_angle hk hQ1 hL (sixDir i) l) (fun l => by simp)
      1 (by norm_num) le_rfl
      (fun h1 _ => restRate_mem hk h1) (fun l => 4 / 5 * (sixDir i l : ℝ))
      (dir_rest_rel_le hk hd) (fun l => 800 * sixDir i l) (by norm_num) (by norm_num)
      (fun l => by push_cast; ring)
      (fun l => by
        have h2 := div_le_div_of_nonneg_right (hc31 l) (by norm_num : (0 : ℝ) ≤ 4600)
        push_cast at h2 ⊢
        linarith)
      (sixAxis i) ((hc31 (sixAxis i)).trans (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num)
      (by
        have h2 := div_le_div_of_nonneg_right hc21 (by norm_num : (0 : ℝ) ≤ 580)
        push_cast at h2 ⊢
        linarith)
  simp only [Nat.cast_ofNat] at hS1 hC1
  obtain ⟨N1, hN1, rd1⟩ := copies_pointer_robust_reading hk hQ e (sixClockRays hk hQ hL)
    (sixGates L k) (sixGates_isHermitian k) (norm_sixGates_le k) θ hθ V hV
    ⟨6 * i + 1, by omega⟩ (kA i 1) (kB i 1) (fun l => -800 * sixDir i l) 0 (fun l => 800 * sixDir
        i l)
    (by funext l; simp; try ring)
    (famRay hk hQ hL (dirLo Q (sixDir i))) (famRay hk hQ hL 0)
    (by rw [sixClockRays, kA_val i 1]; exact clockRayN_out hk hQ hL i)
    (by rw [sixClockRays, kAB_val i 1 (by norm_num)]; exact clockRayN_zero hk hQ hL i)
    (sixGates_eq k i 1 (by norm_num))
    (τ := 1000) (D := 580) (W := 4600) (ρ := 1) (cB := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR1 r11 r21 (by norm_num) hAl1 hAu1
    hS1 hC1 famMovB_dir_p hCp
  -- pointer 2: Aq
  have hc32 : ∀ l, |((((fun l => -5696 * sixDir i l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 17088 := fun l =>
      by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc22 : 11392 ≤ |((((fun l => -5696 * sixDir i l) : Fin 3 → ℤ) (sixAxis i) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨R2, A2, hR2, r12, r22, hAl2, hAu2, hS2, hC2⟩ :=
    torus_family_meeting_history (τ := 3560) (D := 4000) (W := 35000)
      hk hQ hL (dirLo Q (-sixDir i)) (dirLo Q (sixDir i)) (dirMom k (-sixDir i)) (dirMom k (sixDir
          i))
      (fun l => dirMom_eq_angle hk hQ1 hL (-sixDir i) l) (fun l => dirMom_eq_angle hk hQ1 hL
          (sixDir i) l)
      (4 / 5) le_rfl (by norm_num)
      (fun h1 h2 => dirRate_mem hk hd h1 h2) (fun l => -(8 / 5) * (sixDir i l : ℝ))
      (dirBack_dir_rel_le hk hd) (fun l => -5696 * sixDir i l) (by norm_num) (by norm_num)
      (fun l => by push_cast; ring)
      (fun l => by
        have h2 := div_le_div_of_nonneg_right (hc32 l) (by norm_num : (0 : ℝ) ≤ 35000)
        push_cast at h2 ⊢
        linarith)
      (sixAxis i) ((hc32 (sixAxis i)).trans (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num)
      (by
        have h2 := div_le_div_of_nonneg_right hc22 (by norm_num : (0 : ℝ) ≤ 4000)
        push_cast at h2 ⊢
        linarith)
  simp only [Nat.cast_ofNat] at hS2 hC2
  obtain ⟨N2, hN2, rd2⟩ := copies_pointer_robust_reading hk hQ e (sixClockRays hk hQ hL)
    (sixGates L k) (sixGates_isHermitian k) (norm_sixGates_le k) θ hθ V hV
    ⟨6 * i + 2, by omega⟩ (kA i 2) (kB i 2) (fun l => 4896 * sixDir i l) (fun l => -800 * sixDir i
        l) (fun l => -5696 * sixDir i l)
    (by funext l; simp; try ring)
    (famRay hk hQ hL (dirLo Q (-sixDir i))) (famRay hk hQ hL (dirLo Q (sixDir i)))
    (by rw [sixClockRays, kA_val i 2]; exact clockRayN_back hk hQ hL i)
    (by rw [sixClockRays, kAB_val i 2 (by norm_num)]; exact clockRayN_out hk hQ hL i)
    (sixGates_eq k i 2 (by norm_num))
    (τ := 3560) (D := 4000) (W := 35000) (ρ := 4 / 5) (cB := 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR2 r12 r22 (by norm_num) hAl2 hAu2
    hS2 hC2 (by have := famMovB_dir_q; norm_num at this ⊢; linarith) hAq
  -- pointer 3: Bq
  have hc33 : ∀ l, |((((fun l => 5696 * sixDir i l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 17088 := fun l => by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc23 : 11392 ≤ |((((fun l => 5696 * sixDir i l) : Fin 3 → ℤ) (sixAxis i) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨R3, A3, hR3, r13, r23, hAl3, hAu3, hS3, hC3⟩ :=
    torus_family_meeting_history (τ := 3560) (D := 4000) (W := 35000)
      hk hQ hL (dirLo Q (sixDir i)) (dirLo Q (-sixDir i)) (dirMom k (sixDir i)) (dirMom k (-sixDir
          i))
      (fun l => dirMom_eq_angle hk hQ1 hL (sixDir i) l) (fun l => dirMom_eq_angle hk hQ1 hL
          (-sixDir i) l)
      (4 / 5) le_rfl (by norm_num)
      (fun h1 h2 => dirRate_mem hk (sq_sum_neg hd) h1 h2) (fun l => 8 / 5 * (sixDir i l : ℝ))
      (dir_dirBack_rel_le hk hd) (fun l => 5696 * sixDir i l) (by norm_num) (by norm_num)
      (fun l => by push_cast; ring)
      (fun l => by
        have h2 := div_le_div_of_nonneg_right (hc33 l) (by norm_num : (0 : ℝ) ≤ 35000)
        push_cast at h2 ⊢
        linarith)
      (sixAxis i) ((hc33 (sixAxis i)).trans (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num)
      (by
        have h2 := div_le_div_of_nonneg_right hc23 (by norm_num : (0 : ℝ) ≤ 4000)
        push_cast at h2 ⊢
        linarith)
  simp only [Nat.cast_ofNat] at hS3 hC3
  obtain ⟨N3, hN3, rd3⟩ := copies_pointer_robust_reading hk hQ e (sixClockRays hk hQ hL)
    (sixGates L k) (sixGates_isHermitian k) (norm_sixGates_le k) θ hθ V hV
    ⟨6 * i + 3, by omega⟩ (kA i 3) (kB i 3) (fun l => -800 * sixDir i l) (fun l => 4896 * sixDir i
        l) (fun l => 5696 * sixDir i l)
    (by funext l; simp; try ring)
    (famRay hk hQ hL (dirLo Q (sixDir i))) (famRay hk hQ hL (dirLo Q (-sixDir i)))
    (by rw [sixClockRays, kA_val i 3]; exact clockRayN_out hk hQ hL i)
    (by rw [sixClockRays, kAB_val i 3 (by norm_num)]; exact clockRayN_back hk hQ hL i)
    (sixGates_eq k i 3 (by norm_num))
    (τ := 3560) (D := 4000) (W := 35000) (ρ := 4 / 5) (cB := 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR3 r13 r23 (by norm_num) hAl3 hAu3
    hS3 hC3 (by have := famMovB_dir_q; norm_num at this ⊢; linarith) hBq
  -- pointer 4: Bs
  have hc34 : ∀ l, |((((fun l => 4896 * sixDir i l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 14688 := fun l => by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc24 : 9792 ≤ |((((fun l => 4896 * sixDir i l) : Fin 3 → ℤ) (sixAxis i) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨R4, A4, hR4, r14, r24, hAl4, hAu4, hS4, hC4⟩ :=
    torus_family_meeting_history (τ := 6120) (D := 3400) (W := 32500)
      hk hQ hL 0 (dirLo Q (-sixDir i)) 0 (dirMom k (-sixDir i))
      (fun l => by simp) (fun l => dirMom_eq_angle hk hQ1 hL (-sixDir i) l)
      (4 / 5) le_rfl (by norm_num)
      (fun h1 h2 => dirRate_mem hk (sq_sum_neg hd) h1 h2) (fun l => 4 / 5 * (sixDir i l : ℝ))
      (rest_dirBack_rel_le hk hd) (fun l => 4896 * sixDir i l) (by norm_num) (by norm_num)
      (fun l => by push_cast; ring)
      (fun l => by
        have h2 := div_le_div_of_nonneg_right (hc34 l) (by norm_num : (0 : ℝ) ≤ 32500)
        push_cast at h2 ⊢
        linarith)
      (sixAxis i) ((hc34 (sixAxis i)).trans (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num)
      (by
        have h2 := div_le_div_of_nonneg_right hc24 (by norm_num : (0 : ℝ) ≤ 3400)
        push_cast at h2 ⊢
        linarith)
  simp only [Nat.cast_ofNat] at hS4 hC4
  obtain ⟨N4, hN4, rd4⟩ := copies_pointer_robust_reading hk hQ e (sixClockRays hk hQ hL)
    (sixGates L k) (sixGates_isHermitian k) (norm_sixGates_le k) θ hθ V hV
    ⟨6 * i + 4, by omega⟩ (kA i 4) (kB i 4) 0 (fun l => 4896 * sixDir i l) (fun l => 4896 * sixDir
        i l)
    (by funext l; simp; try ring)
    (famRay hk hQ hL 0) (famRay hk hQ hL (dirLo Q (-sixDir i)))
    (by rw [sixClockRays, kA_val i 4]; exact clockRayN_zero hk hQ hL i)
    (by rw [sixClockRays, kAB_val i 4 (by norm_num)]; exact clockRayN_back hk hQ hL i)
    (sixGates_eq k i 4 (by norm_num))
    (τ := 6120) (D := 3400) (W := 32500) (ρ := 4 / 5) (cB := 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR4 r14 r24 (by norm_num) hAl4 hAu4
    hS4 hC4 (by have := famMovB_dir_s; norm_num at this ⊢; linarith) hBs
  -- pointer 5: Cs
  have hc35 : ∀ l, |((((fun l => -4896 * sixDir i l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 14688 := fun l =>
      by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc25 : 9792 ≤ |((((fun l => -4896 * sixDir i l) : Fin 3 → ℤ) (sixAxis i) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨R5, A5, hR5, r15, r25, hAl5, hAu5, hS5, hC5⟩ :=
    torus_family_meeting_history (τ := 6120) (D := 3400) (W := 32500)
      hk hQ hL (dirLo Q (-sixDir i)) 0 (dirMom k (-sixDir i)) 0
      (fun l => dirMom_eq_angle hk hQ1 hL (-sixDir i) l) (fun l => by simp)
      1 (by norm_num) le_rfl
      (fun h1 _ => restRate_mem hk h1) (fun l => -(4 / 5) * (sixDir i l : ℝ))
      (dirBack_rest_rel_le hk hd) (fun l => -4896 * sixDir i l) (by norm_num) (by norm_num)
      (fun l => by push_cast; ring)
      (fun l => by
        have h2 := div_le_div_of_nonneg_right (hc35 l) (by norm_num : (0 : ℝ) ≤ 32500)
        push_cast at h2 ⊢
        linarith)
      (sixAxis i) ((hc35 (sixAxis i)).trans (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num)
      (by
        have h2 := div_le_div_of_nonneg_right hc25 (by norm_num : (0 : ℝ) ≤ 3400)
        push_cast at h2 ⊢
        linarith)
  simp only [Nat.cast_ofNat] at hS5 hC5
  obtain ⟨N5, hN5, rd5⟩ := copies_pointer_robust_reading hk hQ e (sixClockRays hk hQ hL)
    (sixGates L k) (sixGates_isHermitian k) (norm_sixGates_le k) θ hθ V hV
    ⟨6 * i + 5, by omega⟩ (kA i 5) (kB i 5) (fun l => 4896 * sixDir i l) 0 (fun l => -4896 *
        sixDir i l)
    (by funext l; simp; try ring)
    (famRay hk hQ hL (dirLo Q (-sixDir i))) (famRay hk hQ hL 0)
    (by rw [sixClockRays, kA_val i 5]; exact clockRayN_back hk hQ hL i)
    (by rw [sixClockRays, kAB_val i 5 (by norm_num)]; exact clockRayN_zero hk hQ hL i)
    (sixGates_eq k i 5 (by norm_num))
    (τ := 6120) (D := 3400) (W := 32500) (ρ := 1) (cB := 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR5 r15 r25 (by norm_num) hAl5 hAu5
    hS5 hC5 famMovB_dir_s hCs
  have w0 := abs_le.1 rd0
  have w1 := abs_le.1 rd1
  have w2 := abs_le.1 rd2
  have w3 := abs_le.1 rd3
  have w4 := abs_le.1 rd4
  have w5 := abs_le.1 rd5
  refine ⟨N0, N1, N2, N3, N4, N5, hN0, hN1, hN2, hN3, hN4, hN5, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith [w0.1, w0.2, w2.1, w2.2]
  · rw [abs_le]
    constructor <;> linarith [w3.1, w3.2, w4.1, w4.2]
  · rw [abs_le]
    constructor <;> linarith [w1.1, w1.2, w5.1, w5.2]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **Six triangles in one flow: a Lorentzian form on `3 + 1` dimensions from the records of
one system.** The family `k ≥ 1`, `L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`, `T = 2560 Q k`. Thirteen
copies of one clock in one carrier, with no term between them: one at rest at the origin and,
for each of the six directions `sixDir i`, one along it and one along its reverse, placed so
that all twelve pass the resting clock together at `1000 Q k` and again at `6120 Q k`.
Thirty-six pointers, each gated by "these two clocks are near", in the one flow of the carrier
with all of them coupled. From the thirteen clocks' ray turned by any unitary within
`1/(5 · 10⁶ k)` of the identity and any pointer angles within `1/(2 · 10¹² k²)` of `(1/12, 0)`:
the thirty-six pointers have tick counts at the reading times; every entry of the form of the
eighteen readings is within `47/(100 k)` of the Minkowski entry; the six readings of the one
resting clock are within `42 Q` of each other; and for `k ≥ 2` the form is positive on the time
axis and negative on every nonzero vector orthogonal to it. -/
theorem torus_family_six_triangles_one_flow {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : ThirteenIdx L ≃ Fin (N + 1))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (θ : ℕ → KTorus) (hθ : ∀ j, NearStart (1 / (2 * 10 ^ 12 * (k : ℝ) ^ 2)) (θ j))
    (V : Matrix.unitaryGroup (ThirteenIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (5 * 10 ^ 6 * (k : ℝ))) :
    ∃ N0 N1 N2 N3 N4 N5 : Fin 6 → ℕ,
      (∀ i : Fin 6,
        IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 0, by omega⟩ tAp (N0 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 1, by omega⟩ tCp (N1 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 2, by omega⟩ tAq (N2 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 3, by omega⟩ tBq (N3 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 4, by omega⟩ tBs (N4 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 5, by omega⟩ tCs (N5 i))
      ∧ (∀ x y : Fin 4,
          |gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k) x y - mink4 x y| ≤ 47 / (100 * (k : ℝ)))
      ∧ (∀ i i' : Fin 6,
          |((N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((N5 i' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (N1 i' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))| ≤ (42 : ℝ) * Q)
      ∧ (2 ≤ k →
          0 < form4 (gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) (Pi.single 0 1) (Pi.single 0 1)
          ∧ ∀ w : Fin 4 → ℝ, w ≠ 0 →
            form4 (gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) w (Pi.single 0 1) = 0 →
            form4 (gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) w w < 0) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hT : (0 : ℝ) < 2560 * (Q : ℝ) * k := by positivity
  choose N0 N1 N2 N3 N4 N5 hN using fun i : Fin 6 =>
    six_triangles_dir hk hQ hL e hAp hCp hAq hBq hBs hCs θ hθ V hV i
  have hent : ∀ x y : Fin 4,
      |gram6
          (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
          (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
          (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
          (2560 * (Q : ℝ) * k) x y - mink4 x y| ≤ 47 / (100 * (k : ℝ)) := by
    intro x y
    refine (abs_gram6_sub_le (δ := 21 * Q) hT
      (fun i => (hN i).2.2.2.2.2.2.1.trans (by linarith))
      (fun i => (hN i).2.2.2.2.2.2.2.1.trans (by linarith))
      (fun i => (hN i).2.2.2.2.2.2.2.2) x y).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hQ2 : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
    have e1 : 14 * (21 * (Q : ℝ) * (4 * (2560 * (Q : ℝ) * k) + 21 * Q)) * (100 * k)
        = (Q : ℝ) ^ 2 * (301056000 * (k : ℝ) ^ 2 + 617400 * k) := by ring
    have e2 : 47 * (2560 * (Q : ℝ) * k) ^ 2 = (Q : ℝ) ^ 2 * (308019200 * (k : ℝ) ^ 2) := by
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hQ2.le
  refine ⟨N0, N1, N2, N3, N4, N5,
    fun i => ⟨(hN i).1, (hN i).2.1, (hN i).2.2.1, (hN i).2.2.2.1, (hN i).2.2.2.2.1,
      (hN i).2.2.2.2.2.1⟩, hent, fun i i' => ?_, fun hk2 => ?_⟩
  · have h1 := abs_le.1 (hN i).2.2.2.2.2.2.2.2
    have h2 := abs_le.1 (hN i').2.2.2.2.2.2.2.2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    refine form4_lorentzian_of_near (ε := 47 / (100 * (k : ℝ))) ?_ (gram6_symm _ _ _ _) hent
    rw [div_lt_iff₀ (by positivity)]
    linarith

/-! ### The starts have non-zero volume -/

/-- A point of the tower is the start with its own ray and its own pointer angles. -/
theorem gatedStart_coords (N : ℕ) : ∀ (n : ℕ) (z : Tower N n) (θ : ℕ → KTorus),
    (∀ j : Fin (n + 1), θ j = towerPointers N n z j) →
      gatedStart N n (towerCarrier N n z) θ = z
  | 0, _, _, h => Prod.ext rfl (h 0)
  | n + 1, z, θ, h =>
    Prod.ext
      (gatedStart_coords N n (z : Tower N n × KTorus).1 θ fun j =>
        (h j.castSucc).trans (towerPointers_castSucc n z j))
      ((h (Fin.last (n + 1))).trans (towerPointers_last n z))

/-- **The points of the tower with the ray in `K` and every pointer within `ρ` of
`(1/12, 0)`.** -/
def nearStartTower (N n : ℕ) (K : Set (CPN (N + 1))) (ρ : ℝ) : Set (Tower N n) :=
  {z | towerCarrier N n z ∈ K ∧ ∀ j, NearStart ρ (towerPointers N n z j)}

/-- ★★ **Those points have non-zero measure** for `μ_FS ⊗ vol ⊗ … ⊗ vol`, when `K` has. -/
theorem towerMu_nearStartTower_pos {N : ℕ} (p₀ : CPN (N + 1)) {K : Set (CPN (N + 1))}
    (hK : fsMeasure p₀ K ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ n, 0 < towerMu N p₀ n (nearStartTower N n K ρ)
  | 0 => by
    have hpos : (volume : Measure KTorus).IsOpenPosMeasure := isOpenPosMeasure_volume_prod
    have hB : (volume : Measure KTorus) {θ : KTorus | NearStart ρ θ} ≠ 0 :=
      ((isOpen_nearStart ρ).measure_pos volume ⟨_, nearStart_start hρ⟩).ne'
    have hsub : (K ×ˢ {θ : KTorus | NearStart ρ θ} : Set (KSigma (N + 1)))
        ⊆ nearStartTower N 0 K ρ := fun z hz => ⟨hz.1, fun _ => hz.2⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    show 0 < (kMuL p₀) (K ×ˢ {θ : KTorus | NearStart ρ θ})
    rw [kMuL, Measure.prod_prod]
    exact ENNReal.mul_pos hK hB
  | n + 1 => by
    have hpos : (volume : Measure KTorus).IsOpenPosMeasure := isOpenPosMeasure_volume_prod
    have hB : (volume : Measure KTorus) {θ : KTorus | NearStart ρ θ} ≠ 0 :=
      ((isOpen_nearStart ρ).measure_pos volume ⟨_, nearStart_start hρ⟩).ne'
    have ih := towerMu_nearStartTower_pos p₀ hK hρ n
    have hsub : (nearStartTower N n K ρ ×ˢ {θ : KTorus | NearStart ρ θ}
        : Set (Tower N n × KTorus)) ⊆ nearStartTower N (n + 1) K ρ := by
      rintro z ⟨h1, h2⟩
      refine ⟨h1.1, fun j => ?_⟩
      refine Fin.lastCases ?_ (fun i => ?_) j
      · exact (congrArg (NearStart ρ) (towerPointers_last (N := N) n z)).mpr h2
      · exact (congrArg (NearStart ρ) (towerPointers_castSucc (N := N) n z i)).mpr (h1.2 i)
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    show 0 < ((towerMu N p₀ n).prod (volume : Measure KTorus))
      (nearStartTower N n K ρ ×ˢ {θ : KTorus | NearStart ρ θ})
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos ih.ne' hB

set_option synthInstance.maxSize 4096 in
/-- **The starts near the thirteen placed clocks**: their ray turned by a unitary within `r` of
the identity, with thirty-six pointer angles within `ρ` of `(1/12, 0)`. -/
def sixStartSet {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    {N : ℕ} (e : ThirteenIdx L ≃ Fin (N + 1)) (r ρ : ℝ) : Set (Tower N 35) :=
  {z | ∃ V : Matrix.unitaryGroup (ThirteenIdx L) ℂ, ‖V.val - 1‖ < r ∧ ∃ θ : ℕ → KTorus,
    (∀ j, NearStart ρ (θ j))
      ∧ z = gatedStart N 35
          (idxArenaEquiv e (arenaKick V (copiesRay (11 + 2) (sixClockRays hk hQ hL)))) θ}

set_option synthInstance.maxSize 4096 in
/-- ★★ **The starts near the thirteen placed clocks have non-zero symplectic volume** in the
arena with thirty-six tori. -/
theorem towerVolume_sixStartSet_pos {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : ThirteenIdx L ≃ Fin (N + 1)) {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) : 0 < towerVolume N 35 (sixStartSet hk hQ hL e r ρ) := by
  obtain ⟨p₀⟩ : Nonempty (CPN (N + 1)) := ⟨towerCarrier N 35 (towerOrigin N 35)⟩
  have hK : fsMeasure p₀ (idxArenaEquiv e ''
      turnedRays (copiesRay (11 + 2) (sixClockRays hk hQ hL)) r) ≠ 0 :=
    (fsMeasure_image_turnedRays_pos e p₀ _ hr).ne'
  have hsub : nearStartTower N 35 (idxArenaEquiv e ''
      turnedRays (copiesRay (11 + 2) (sixClockRays hk hQ hL)) r) ρ
      ⊆ sixStartSet hk hQ hL e r ρ := by
    rintro z ⟨⟨y, ⟨V, hV, rfl⟩, hy⟩, hz⟩
    refine ⟨V, hV, fun j => if h : j < 35 + 1 then towerPointers N 35 z ⟨j, h⟩
      else ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))), fun j => ?_, ?_⟩
    · by_cases h : j < 35 + 1
      · simp only [h, ↓reduceDIte]
        exact hz ⟨j, h⟩
      · simp only [h, ↓reduceDIte]
        exact nearStart_start hρ
    · rw [hy]
      exact (gatedStart_coords N 35 z _ fun j => by simp [j.isLt]).symm
  rw [towerVolume_apply N p₀]
  exact ENNReal.mul_pos (towerVolume_univ_ne_zero N 35)
    (lt_of_lt_of_le (towerMu_nearStartTower_pos p₀ hK hρ 35) (measure_mono hsub)).ne'

end CSD.RecordLayer
