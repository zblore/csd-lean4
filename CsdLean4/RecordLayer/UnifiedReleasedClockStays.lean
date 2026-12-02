/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedMeetingEvent

/-!
# The released return: a clock that hops and is shown to stay

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22; link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4, condition
R7; route (γ8j″) of the task plans; contract UD-299; on UA-18 (c′)).

In UD-297 and UD-298 the clock has a place on the surface and any Hermitian hop, and that it
stays within the angle `1/(2k)` of its place for the run is a hypothesis of the four
theorems. It was proved only for a hop so weak that the clock makes less than one hop in the
whole run. Here the hypothesis is **proved for a clock that hops to its neighbours with an
amplitude up to `2`**, started on one site, and removed from the four theorems of UD-298.

**How.** The observable `1 − sin` of the site's angle (`ringDefect`) vanishes at the clock's
place and is `1 − cos` of the angular distance from it. Its reading drifts by at most its
commutator with the energy times the flow time (`abs_arenaObs_free_sub_le`, from the
mean-value bound of #361). For a hop between neighbours that commutator is the observable's
change over one site, at most `4π |h|/(K + 1)` (`norm_ringDefect_comm_ringHopH_le`). A small
reading of the defect forces the weight to be near the place
(`one_sub_div_le_sum_of_moment`).

* ★★ `abs_arenaObs_free_sub_le` — an observable drifts by at most its commutator with the
  energy times the flow time;
* `one_sub_div_le_sum_of_moment` — weights from a moment;
* `ringStep`, `ringStep_conjTranspose_mul`, `norm_ringStep_le`, `ringHopH`,
  `ringHopH_isHermitian` — the hop between neighbouring sites;
* `diagonal_mul_ringStep_sub`, ★★ `norm_diagonal_comm_ringHopH_le`, `sin_siteAngle_add_one`,
  `ringDefect`, ★★ `norm_ringDefect_comm_ringHopH_le`, `arenaObs_ringDefect`;
* ★★★ `clockLocalised_ringHop_of_defect`, ★★★ `clockLocalised_ringHop` — **the clock stays**:
  from a small defect, and from one site;
* `ringHop_run_le` — the run of UD-285 is short enough for `|h| ≤ 2`;
* ★★★ `released_stayingClock_open_starts`, ★★★ `released_stayingClock_measure_pos`,
  ★★★ `released_stayingClock_idle_open_starts`, ★★★ `released_stayingClock_idle_measure_pos`
  — the four statements of UD-298 with this clock and no hypothesis on it.

## Honest scope

⚠️ **The bound is first order, and far from sharp.** It allows the clock a drift of the
defect of `1/(2000 k³)`, which is a ballistic travel of about the angle `1/(2000 k³)`, where
the gate's margin is `1/(2k)`. A second-order bound, or a packet at rest, would allow more.

⚠️ **The clock's hop is small against the carriers'.** `|h| ≤ 2`, while the carriers hop
with `fineHop n (K + 1) = (K + 1)/(4000π n²)`, which is at least `50 n`. The clock makes
many hops in the run (the product of `|h|` and the run's length is of order `n²`), which the
weak hop of UD-297 did not allow, but it is a heavy clock.

⚠️ **The clock starts on one site.** `clockLocalised_ringHop_of_defect` covers any start
whose defect is small, but no packet is exhibited. A clock that moves is not treated.

⚠️ **One kind of hop**: between neighbouring sites, with one real amplitude.

⚠️ **The controls take `m ≤ n`**, which UD-298's did not need: the run's length is bounded
with it.

⚠️ **Everything else as UD-298**: on UA-18 (c′), not confirmed by the author; the target a
marked site, the meeting a quarter ring wide either side; the control switches the event's
term off; a stopped count, fixed late and held on a short window; the clock's rate does not
depend on motion; flow times, the speeds and `c = 1` supplied.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-12,
UA-18 (c′), UA-22, UO-26, UD-297, UD-298, UD-299; §9.4, R7);
`specs/unified-records-spacetime-task-plans.md` (§9, route (γ8j″)); `CV/LiebRobinson.lean`
(`heisenbergFlow`); `RecordLayer/UnifiedCausalOrder.lean`
(`norm_heisenbergFlow_sub_le_of_commutator_le`, `star_exp_smul_mul_exp_smul`);
`CV/ArenaBridge.lean` (`arenaObs_kick_conj`, `arenaObs_sub_le`);
`Mathlib/Analysis/Matrix/L2OpNormDiagonal.lean` (`Matrix.l2_opNorm_diagonal_le`);
`RecordLayer/UnifiedReleasedNarrowGate.lean` (`aheadArc`, `clockSite_angle`);
`RecordLayer/UnifiedReleasedMeetingHop.lean` (`clockLocalised_weakHop`);
`RecordLayer/UnifiedReleasedMeetingEvent.lean` (`released_meetingEvent_open_starts`,
`released_meetingEvent_measure_pos`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### An observable drifts by at most its commutator with the energy -/

section Drift

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- ★★ **An observable drifts by at most its commutator with the energy.** Under the free run
of a Hermitian `T`, up to the flow time `u ≥ 0`, the reading of `F` moves by at most
`‖F T − T F‖ u`. -/
theorem abs_arenaObs_free_sub_le {T : Matrix ι ι ℂ} (hT : T.IsHermitian) (F : Matrix ι ι ℂ)
    {u : ℝ} (hu : 0 ≤ u) (p : GenArena ι) :
    |arenaObs F (arenaKick (idxFreeU hT u) p) - arenaObs F p| ≤ ‖F * T - T * F‖ * u := by
  have hS := idxFreeGen_skew hT
  rw [arenaObs_kick_conj, idxFreeU_val, star_exp_smul_mul_exp_smul hS u F]
  refine (arenaObs_sub_le _ _ p).trans ?_
  have h0 : ∀ v : ℝ, heisenbergFlow (0 : Matrix ι ι ℂ) v F = F := fun v => by
    simp [heisenbergFlow]
  have h := norm_heisenbergFlow_sub_le_of_commutator_le (S' := 0) hS F
    (C := ‖F * T - T * F‖) hu (fun v _ _ => by
      rw [h0, sub_zero, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, norm_smul]
      simp)
  rwa [h0] at h

end Drift

/-! ### Weights from a moment -/

section Moment

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Weights from a moment.** Weights `c ≥ 0` adding up to `1`, a function `f ≥ 0` that is
at least `γ > 0` off a set `C`, and `Σ f c ≤ M`: the weight on `C` is at least `1 − M/γ`. -/
theorem one_sub_div_le_sum_of_moment {c f : S → ℝ} {C : Finset S} {γ M : ℝ}
    (hc0 : ∀ s, 0 ≤ c s) (hc1 : ∑ s, c s = 1) (hf0 : ∀ s, 0 ≤ f s) (hγ : 0 < γ)
    (hf : ∀ s, s ∉ C → γ ≤ f s) (hM : ∑ s, f s * c s ≤ M) :
    1 - M / γ ≤ ∑ s ∈ C, c s := by
  have hsplit : ∑ s ∈ C, c s + ∑ s ∈ Cᶜ, c s = 1 := by
    rw [Finset.sum_add_sum_compl, hc1]
  have h1 : γ * ∑ s ∈ Cᶜ, c s ≤ ∑ s ∈ Cᶜ, f s * c s := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s hs =>
      mul_le_mul_of_nonneg_right (hf s (Finset.mem_compl.1 hs)) (hc0 s)
  have h2 : ∑ s ∈ Cᶜ, f s * c s ≤ ∑ s, f s * c s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun s _ _ => mul_nonneg (hf0 s) (hc0 s)
  have h3 : ∑ s ∈ Cᶜ, c s ≤ M / γ := by
    rw [le_div_iff₀ hγ]
    linarith
  linarith

end Moment

/-! ### A clock that hops between neighbouring sites of its ring -/

section Ring

variable {L : ℕ} [NeZero L]

/-- **One step round the ring**: the matrix with `1` from each site to the next. -/
def ringStep (L : ℕ) : Matrix (ZMod L) (ZMod L) ℂ :=
  Matrix.of fun p q => if q = p + 1 then 1 else 0

omit [NeZero L] in
theorem ringStep_apply (p q : ZMod L) : ringStep L p q = if q = p + 1 then 1 else 0 := rfl

/-- The step is unitary. -/
theorem ringStep_conjTranspose_mul : (ringStep L)ᴴ * ringStep L = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (i - 1)]
  · rw [Matrix.conjTranspose_apply, ringStep_apply, ringStep_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : ¬ j = i := fun h => hij h.symm
      simp [hij, hji]
  · intro b _ hb
    rw [Matrix.conjTranspose_apply, ringStep_apply]
    have : ¬ i = b + 1 := fun h => hb (by rw [h]; ring)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The step has norm at most `1`. -/
theorem norm_ringStep_le : ‖ringStep L‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := ringStep L)
  rw [Matrix.star_eq_conjTranspose, ringStep_conjTranspose_mul, norm_one] at h
  nlinarith [norm_nonneg (ringStep L)]

/-- **The energy of a clock that hops to its neighbours with the amplitude `h`**: `h` times
the step plus its adjoint. -/
def ringHopH (L : ℕ) (h : ℝ) : Matrix (ZMod L) (ZMod L) ℂ :=
  (h : ℂ) • (ringStep L + (ringStep L)ᴴ)

omit [NeZero L] in
theorem ringHopH_isHermitian (L : ℕ) (h : ℝ) : (ringHopH L h).IsHermitian := by
  rw [Matrix.IsHermitian, ringHopH, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]
  simp

/-- The commutator of a diagonal observable with the step: the differences along the step. -/
theorem diagonal_mul_ringStep_sub (f : ZMod L → ℝ) :
    Matrix.diagonal (fun s => ((f s : ℝ) : ℂ)) * ringStep L
        - ringStep L * Matrix.diagonal (fun s => ((f s : ℝ) : ℂ))
      = Matrix.diagonal (fun s => ((f s - f (s + 1) : ℝ) : ℂ)) * ringStep L := by
  ext i j
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
    ringStep_apply]
  by_cases hj : j = i + 1
  · subst hj
    simp only [↓reduceIte]
    push_cast
    ring
  · simp [hj]

/-- ★★ **The commutator of a real diagonal observable with the hopping energy** has norm at
most `2 |h| g`, where `g` bounds the observable's change from a site to the next. -/
theorem norm_diagonal_comm_ringHopH_le (f : ZMod L → ℝ) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : ∀ s, |f s - f (s + 1)| ≤ g) (h : ℝ) :
    ‖Matrix.diagonal (fun s => ((f s : ℝ) : ℂ)) * ringHopH L h
        - ringHopH L h * Matrix.diagonal (fun s => ((f s : ℝ) : ℂ))‖ ≤ 2 * |h| * g := by
  set F : Matrix (ZMod L) (ZMod L) ℂ := Matrix.diagonal (fun s => ((f s : ℝ) : ℂ)) with hF
  set P : Matrix (ZMod L) (ZMod L) ℂ := ringStep L with hP
  set G : Matrix (ZMod L) (ZMod L) ℂ :=
    Matrix.diagonal (fun s => ((f s - f (s + 1) : ℝ) : ℂ)) with hG
  have hFh : Fᴴ = F := by
    rw [hF, Matrix.diagonal_conjTranspose]
    congr 1
    funext s
    simp
  have hX : F * P - P * F = G * P := diagonal_mul_ringStep_sub f
  have hXs : F * Pᴴ - Pᴴ * F = -(G * P)ᴴ := by
    rw [← hX, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hFh, neg_sub]
  have e : F * ringHopH L h - ringHopH L h * F = (h : ℂ) • (G * P - (G * P)ᴴ) := by
    rw [ringHopH, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_add,
      Matrix.add_mul]
    have e2 : F * P + F * Pᴴ - (P * F + Pᴴ * F) = (F * P - P * F) + (F * Pᴴ - Pᴴ * F) := by
      abel
    rw [e2, hX, hXs, sub_eq_add_neg]
  have hGn : ‖G‖ ≤ g := by
    rw [hG]
    refine Matrix.l2_opNorm_diagonal_le _ hg0 fun s => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hg s
  have hGP : ‖G * P‖ ≤ g :=
    (norm_mul_le _ _).trans
      ((mul_le_mul hGn norm_ringStep_le (norm_nonneg _) hg0).trans (by rw [mul_one]))
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖G * P - (G * P)ᴴ‖ ≤ g + g :=
    (norm_sub_le _ _).trans (add_le_add hGP (by rw [Matrix.l2_opNorm_conjTranspose]; exact hGP))
  have := mul_le_mul_of_nonneg_left h2 (abs_nonneg h)
  linarith

/-- The sine of a site's angle, one step on: the angle grows by `2π/L`. -/
theorem sin_siteAngle_add_one (s : ZMod L) :
    Real.sin (2 * Real.pi * ((s + 1).val : ℝ) / L)
      = Real.sin (2 * Real.pi * (s.val : ℝ) / L + 2 * Real.pi / L) := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hv : (s + 1).val = (s.val + 1) % L := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  have hd := Nat.mod_add_div (s.val + 1) L
  have hr : (((s + 1).val : ℕ) : ℝ)
      = (s.val : ℝ) + 1 - L * (((s.val + 1) / L : ℕ) : ℝ) := by
    rw [hv]
    have h2 := congrArg (Nat.cast : ℕ → ℝ) hd
    push_cast at h2 ⊢
    linarith
  rw [hr]
  have e : 2 * Real.pi * ((s.val : ℝ) + 1 - L * (((s.val + 1) / L : ℕ) : ℝ)) / L
      = 2 * Real.pi * (s.val : ℝ) / L + 2 * Real.pi / L
        - (((s.val + 1) / L : ℕ) : ℝ) * (2 * Real.pi) := by
    field_simp
  rw [e, Real.sin_sub_nat_mul_two_pi]

/-- **The defect of a ring from the angle `π/2`**: the diagonal observable `1 − sin` of the
site's angle. It vanishes at the angle `π/2` and is `1 − cos` of the distance from it. -/
def ringDefect (L : ℕ) : Matrix (ZMod L) (ZMod L) ℂ :=
  Matrix.diagonal fun s => ((1 - Real.sin (2 * Real.pi * (s.val : ℝ) / L) : ℝ) : ℂ)

/-- ★★ **The defect's commutator with the hopping energy** has norm at most `4π |h| / L`. -/
theorem norm_ringDefect_comm_ringHopH_le (h : ℝ) :
    ‖ringDefect L * ringHopH L h - ringHopH L h * ringDefect L‖
      ≤ 4 * Real.pi * |h| / L := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hπ := Real.pi_pos
  have hg0 : (0 : ℝ) ≤ 2 * Real.pi / L := by positivity
  have h1 := norm_diagonal_comm_ringHopH_le (L := L)
    (fun s => 1 - Real.sin (2 * Real.pi * (s.val : ℝ) / L)) hg0 (fun s => by
      rw [sin_siteAngle_add_one]
      have h2 := Real.abs_sin_sub_sin_le (2 * Real.pi * (s.val : ℝ) / L + 2 * Real.pi / L)
        (2 * Real.pi * (s.val : ℝ) / L)
      rw [add_sub_cancel_left, abs_of_nonneg hg0] at h2
      have e : 1 - Real.sin (2 * Real.pi * (s.val : ℝ) / L)
          - (1 - Real.sin (2 * Real.pi * (s.val : ℝ) / L + 2 * Real.pi / L))
          = Real.sin (2 * Real.pi * (s.val : ℝ) / L + 2 * Real.pi / L)
            - Real.sin (2 * Real.pi * (s.val : ℝ) / L) := by ring
      rw [e]
      exact h2) h
  have e2 : 2 * |h| * (2 * Real.pi / L) = 4 * Real.pi * |h| / L := by ring
  rw [e2] at h1
  exact h1

/-- The defect read on a ray: the weights times `1 − sin` of the angle. -/
theorem arenaObs_ringDefect (q : GenArena (ZMod L)) :
    arenaObs (ringDefect L) q
      = ∑ s, (1 - Real.sin (2 * Real.pi * (s.val : ℝ) / L))
        * arenaObs (siteSel (id : ZMod L → ZMod L) s) q := by
  rw [ringDefect, arenaObs_diagonal_ofReal]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [arenaObs_siteSel]
  simp

end Ring

/-! ### A clock that hops stays where it is -/

section Stays

variable {K k : ℕ}

/-- ★★★ **A clock that hops to its neighbours stays where it is, from a small defect.** On
its ring of `K + 1` sites, under the hopping energy of amplitude `h`, from a ray whose
defect from the angle `π/2` plus `4π |h| τ/(K + 1)` is at most `1/(2000 k³)`: up to the flow
time `τ` the clock's weight on the sites within the angle `1/(2k)` of `π/2` is at least
`1 − 1/(200k)`. -/
theorem clockLocalised_ringHop_of_defect (hk : 0 < k) (h : ℝ) (qs : GenArena (ZMod (K + 1)))
    {τ : ℝ}
    (hq : arenaObs (ringDefect (K + 1)) qs + 4 * Real.pi * |h| / ((K + 1 : ℕ) : ℝ) * τ
      ≤ 1 / (2000 * (k : ℝ) ^ 3))
    (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ τ) :
    1 - 1 / (200 * (k : ℝ))
      ≤ ∑ s ∈ aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 / (k : ℝ)),
        arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s)
          (arenaKick (idxFreeU (ringHopH_isHermitian (K + 1) h) u) qs) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hx0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
  have hx1 : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have e1 : (1 : ℝ) / (k : ℝ) = 2 * (1 / (2 * (k : ℝ))) := by
    field_simp
  have hγ := two_fifths_sq_le_one_sub_cos hx0 hx1
  have hγe : 2 / 5 * (1 / (2 * (k : ℝ))) ^ 2 = 1 / (10 * (k : ℝ) ^ 2) := by
    field_simp
    ring
  rw [hγe] at hγ
  have hγ0 : (0 : ℝ) < 1 / (10 * (k : ℝ) ^ 2) := by positivity
  have hLpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hc0 : (0 : ℝ) ≤ 4 * Real.pi * |h| / ((K + 1 : ℕ) : ℝ) := by positivity
  -- the defect at the flow time `u`
  have hd := abs_arenaObs_free_sub_le (ringHopH_isHermitian (K + 1) h) (ringDefect (K + 1))
    hu0 qs
  have hd2 := (abs_le.1 hd).2
  have hn := norm_ringDefect_comm_ringHopH_le (L := K + 1) h
  have hM : arenaObs (ringDefect (K + 1))
      (arenaKick (idxFreeU (ringHopH_isHermitian (K + 1) h) u) qs)
      ≤ 1 / (2000 * (k : ℝ) ^ 3) := by
    have a1 := mul_le_mul_of_nonneg_right hn hu0
    have a2 := mul_le_mul_of_nonneg_left hu hc0
    linarith
  rw [arenaObs_ringDefect] at hM
  have key := one_sub_div_le_sum_of_moment
    (C := aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 / (k : ℝ)))
    (fun s => arenaObs_siteSel_nonneg _ s
      (arenaKick (idxFreeU (ringHopH_isHermitian (K + 1) h) u) qs))
    (sum_arenaObs_siteSel _ _)
    (fun s => sub_nonneg.2 (Real.sin_le_one _)) hγ0
    (fun s hs => by
      refine hγ.trans ?_
      obtain ⟨g0, g1⟩ := siteAngle_mem s
      have hs' : ¬ (Real.pi / 2 - 1 / (2 * (k : ℝ)) ≤ 2 * Real.pi * (s.val : ℝ) / (K + 1 : ℕ)
          ∧ 2 * Real.pi * (s.val : ℝ) / (K + 1 : ℕ)
            ≤ Real.pi / 2 - 1 / (2 * (k : ℝ)) + 1 / (k : ℝ)) :=
        fun hc => hs (mem_aheadArc.2 hc)
      have hcos : Real.sin (2 * Real.pi * (s.val : ℝ) / (K + 1 : ℕ))
          ≤ Real.cos (1 / (2 * (k : ℝ))) := by
        rw [← Real.cos_sub_pi_div_two]
        refine cos_le_cos_of_abs hx0 ?_ ?_
        · rcases lt_or_ge (2 * Real.pi * (s.val : ℝ) / (K + 1 : ℕ))
            (Real.pi / 2 - 1 / (2 * (k : ℝ))) with h1 | h1
          · exact le_abs.2 (Or.inr (by linarith))
          · refine le_abs.2 (Or.inl ?_)
            by_contra hcon
            exact hs' ⟨h1, by linarith⟩
        · rw [abs_le]
          exact ⟨by linarith, by linarith⟩
      linarith) hM
  have e200 : (1 : ℝ) / (2000 * (k : ℝ) ^ 3) / (1 / (10 * (k : ℝ) ^ 2))
      = 1 / (200 * (k : ℝ)) := by
    field_simp
    ring
  rw [e200] at key
  exact key

/-- ★★★ **A clock that hops to its neighbours stays where it is.** On a ring of `4G` sites,
from the site `G`, under the hopping energy of amplitude `h`, with
`8000 π k³ |h| τ ≤ K + 1`: up to the flow time `τ` the clock's weight on the sites within
the angle `1/(2k)` of `π/2` is at least `1 − 1/(200k)`. -/
theorem clockLocalised_ringHop {G : ℕ} (hL : K + 1 = 4 * G) (hk : 0 < k) (h : ℝ) {τ : ℝ}
    (hτ : 8000 * Real.pi * (k : ℝ) ^ 3 * (|h| * τ) ≤ ((K + 1 : ℕ) : ℝ))
    (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ τ) :
    1 - 1 / (200 * (k : ℝ))
      ≤ ∑ s ∈ aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 / (k : ℝ)),
        arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s)
          (arenaKick (idxFreeU (ringHopH_isHermitian (K + 1) h) u)
            (oneSiteRay ((G : ℕ) : ZMod (K + 1)))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hLpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have h0 : arenaObs (ringDefect (K + 1)) (oneSiteRay ((G : ℕ) : ZMod (K + 1))) = 0 := by
    rw [ringDefect, arenaObs_diagonal_oneSiteRay, clockSite_angle hL, Real.sin_pi_div_two,
      sub_self]
  refine clockLocalised_ringHop_of_defect hk h _ ?_ u hu0 hu
  rw [h0, zero_add]
  have e : 4 * Real.pi * |h| / ((K + 1 : ℕ) : ℝ) * τ
      = 4 * Real.pi * (|h| * τ) / ((K + 1 : ℕ) : ℝ) := by ring
  rw [e, div_le_iff₀ hLpos]
  have hk3 : (0 : ℝ) < 2000 * (k : ℝ) ^ 3 := by positivity
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hk3]
  nlinarith

/-- **The run's length against the ring**: for `k ≥ 5`, `m ≤ n`, `n ≥ 800 k³`, a ring of at
least `640000 n³` sites and `|h| ≤ 2`, the hypothesis of `clockLocalised_ringHop` holds up
to the second reading time. -/
theorem ringHop_run_le {K m n k : ℕ} (hk5 : 5 ≤ k) (hmn' : m ≤ n) (hnk : 800 * k ^ 3 ≤ n)
    (hK : 640000 * n ^ 3 ≤ K + 1) {h θ : ℝ} (hh : |h| ≤ 2) (hθ0 : 0 ≤ θ) :
    8000 * Real.pi * (k : ℝ) ^ 3 * (|h| * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)
        * (Real.pi / 2 + 6 / (k : ℝ)) - θ)) ≤ ((K + 1 : ℕ) : ℝ) := by
  have hk5r : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have hk0 : (0 : ℝ) < k := by linarith
  have hmnr : (m : ℝ) ≤ n := by exact_mod_cast hmn'
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hnkr : 800 * (k : ℝ) ^ 3 ≤ n := by exact_mod_cast hnk
  have hKr : 640000 * (n : ℝ) ^ 3 ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hK
  have hπ := Real.pi_pos
  have hπ2 : Real.pi < 63 / 20 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  have h6 : (6 : ℝ) / (k : ℝ) ≤ 6 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk5r
  have h60 : (0 : ℝ) ≤ 6 / (k : ℝ) := by positivity
  have hS : (m : ℝ) ^ 2 + (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hS0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hτ : 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ
      ≤ 6950 * (n : ℝ) ^ 2 := by
    have a1 : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        ≤ 2 * (n : ℝ) ^ 2 * (111 / 40) :=
      mul_le_mul hS (by linarith) (by positivity) (by positivity)
    linarith
  have hh0 := abs_nonneg h
  have hk3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
  have b1 : |h| * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ 2 * (6950 * (n : ℝ) ^ 2) := by
    rcases le_or_gt 0 (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      with hp | hp
    · exact mul_le_mul hh hτ hp (by norm_num)
    · have : |h| * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hh0 hp.le
      nlinarith
  have b2 : 8000 * Real.pi * (k : ℝ) ^ 3 * (|h| * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)
      * (Real.pi / 2 + 6 / (k : ℝ)) - θ))
      ≤ 8000 * (63 / 20) * (k : ℝ) ^ 3 * (2 * (6950 * (n : ℝ) ^ 2)) := by
    rcases le_or_gt 0 (|h| * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)
      * (Real.pi / 2 + 6 / (k : ℝ)) - θ)) with hp | hp
    · exact mul_le_mul (by nlinarith) b1 hp (by positivity)
    · have c1 : 8000 * Real.pi * (k : ℝ) ^ 3 * (|h| * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)
          * (Real.pi / 2 + 6 / (k : ℝ)) - θ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hp.le
      have c2 : (0 : ℝ) ≤ 8000 * (63 / 20) * (k : ℝ) ^ 3 * (2 * (6950 * (n : ℝ) ^ 2)) := by
        positivity
      linarith
  have b3 : 8000 * (63 / 20) * (k : ℝ) ^ 3 * (2 * (6950 * (n : ℝ) ^ 2))
      ≤ 640000 * (n : ℝ) ^ 3 := by
    have c1 : (k : ℝ) ^ 3 * (n : ℝ) ^ 2 ≤ (n : ℝ) / 800 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hn2
    have c2 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith
  linarith

end Stays

/-! ### The instance: nothing is assumed of the clock -/

section Instance

variable {N : ℕ}

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A meeting at one place stops the count of a clock that hops, with nothing assumed
of the clock.** The statement of `released_meetingEvent_open_starts` for the clock that hops
to its neighbours with an amplitude `|h| ≤ 2`, started on the site `G` of its ring of
`K + 1 = 4G` sites. That the clock stays within the angle `1/(2k)` of its place is proved
(`clockLocalised_ringHop`), not assumed. -/
theorem released_stayingClock_open_starts {J K H m n k : ℕ}
    (hJ2 : J + 1 = 2 * H)
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (eventOneRunStart H (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingEventReadout (ringHopH (K + 1) h) m k hn hK
            (eventMeetProj J) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
                * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
            ≤ 62 * Real.pi :=
  released_meetingEvent_open_starts hJ2 (ringHopH_isHermitian (K
      + 1) h) _ hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 e
    (fun u hu0 hu => clockLocalised_ringHop hK4 (by omega) h
      (ringHop_run_le hk5 hmn' hnk hK hh hθ0) u hu0 hu)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control, on an open set of starts**, for the clock that hops to its neighbours
with an amplitude `|h| ≤ 2`: the statement of `released_meetingEvent_idle_open_starts` with
nothing assumed of the clock. It takes `m ≤ n`. -/
theorem released_stayingClock_idle_open_starts {J K H m n k : ℕ}
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n) (hmn' : m ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (eventOneRunStart H (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingEventReadout (ringHopH (K + 1) h) m k hn hK
            (0 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
                (J + 1)) ℂ) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi :=
  released_meetingEvent_idle_open_starts (H := H) (ringHopH_isHermitian (K
      + 1) h) _ hk5 hm hn hnk hmn hJ hK hθ0 hθ1 e
    (fun u hu0 hu => clockLocalised_ringHop hK4 (by omega) h
      (ringHop_run_le hk5 hmn' hnk hK hh hθ0) u hu0 hu)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A meeting at one place stops the count of a clock that hops, from a set of starts
of positive measure, with nothing assumed of the clock.** The statement of
`released_meetingEvent_measure_pos` for the clock that hops to its neighbours with an
amplitude `|h| ≤ 2`. -/
theorem released_stayingClock_measure_pos {J K H m n k : ℕ}
    (hJ2 : J + 1 = 2 * H)
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingEventReadout (ringHopH (K + 1) h) m k hn hK
            (eventMeetProj J) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
                * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
            ≤ 62 * Real.pi} :=
  released_meetingEvent_measure_pos hJ2 (ringHopH_isHermitian (K + 1) h) (oneSiteRay
      ((G : ℕ) : ZMod (K + 1))) hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 e
    (fun u hu0 hu => clockLocalised_ringHop hK4 (by omega) h
      (ringHop_run_le hk5 hmn' hnk hK hh hθ0) u hu0 hu)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control, from a set of starts of positive measure**, for the clock that hops
to its neighbours with an amplitude `|h| ≤ 2`. It takes `m ≤ n`. -/
theorem released_stayingClock_idle_measure_pos {J K H m n k : ℕ}
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n) (hmn' : m ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingEventReadout (ringHopH (K + 1) h) m k hn hK
            (0 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
                (J + 1)) ℂ) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi} :=
  released_meetingEvent_idle_measure_pos (H := H) (ringHopH_isHermitian (K + 1) h) (oneSiteRay
      ((G : ℕ) : ZMod (K + 1))) hk5 hm hn hnk hmn hJ hK hθ0 hθ1 e
    (fun u hu0 hu => clockLocalised_ringHop hK4 (by omega) h
      (ringHop_run_le hk5 hmn' hnk hK hh hθ0) u hu0 hu)

end Instance

end CSD.RecordLayer

end
