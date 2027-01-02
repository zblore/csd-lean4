/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.NoSignallingFramework
public import CsdLean4.RecordLayer.RecordConeOrder
public import CsdLean4.RecordLayer.UnifiedReleasedReturn
public import CsdLean4.RecordLayer.ProjectorAmplitude

/-!
# Remote protocols outside the cone: the classes of LC2 joined to distance

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), task LC2, the
first item §32.8 left open; BACKLOG #449; `specs/lorentzian-causality-programme.md` §33.
No new assumption.

**What was there.** `RecordLayer/RecordConeOrder.lean`: one kick, the identity off sites
within `ρ` of `c`, applied before the flow; a reading on the site `x` a time `u` later
moves by at most `4 ‖D‖ exp(−λ (dist(c, x) − ρ) + 2|J| sinh(λ) u)`
(`abs_arenaObs_kick_sub_torus_le`). `RecordLayer/LocalInterventionsOnArena.lean`: classes
of remote maps defined by commutation, with no distance. **Not there:** that the kicks
form a class closed under sequence and choice; operations applied at several times during
the flow; which flows are in the class.

**What is here.**

* `idOffG_one`, `IdOffG.mul` — the matrices that are the identity off a set of sites are
  closed under product: a sequence of them at one time is one of them;
* `exp_mul_of_mul_eq_zero`, `mul_exp_of_mul_eq_zero`, ★★ `idOffG_exp_of_siteSuppG` — the
  exponential of a matrix supported on a set of sites is the identity off it;
* ★★ `idOffG_idxFreeU_of_siteSuppG` — so the flow of any energy supported on the sites is
  in the class, for every time; `arenaKick_shifted_energy_eq` — and so is the flow of
  that energy minus a constant, as a map of rays (the binary detector's motion of the
  carrier is the flow of `f(θ)(−1 − P/2)`: an energy on the sites of `P`, minus a constant);
* `idxFreeU_add` — the flow's group law;
* ★★★ `abs_arenaObs_remote_protocol_sub_le` — **`n` remote operations at any times during
  the flow.** Each stage applies a map that, at each ray, is a kick by some unitary that
  is the identity off sites within `ρ` of `c` (chosen in any way, so adaptively), and then
  the lattice's flow runs on. A reading on the site `x`, made when every operation was at
  most `T` earlier, differs from the reading with no operation by at most
  `n · 4 ‖D‖ exp(−λ (dist(c, x) − ρ) + 2|J| sinh(λ) T)`, for every `λ ≥ 0`.
* ★★ `abs_arenaObs_remote_protocol_sub_le_of_margin` — with the margin `m` outside the
  cone of speed `2|J| sinh λ / λ`: at most `n · 4 ‖D‖ e^{−λ m}`.

## What this establishes

"Remote" is now a statement of distance: operations on sites within `ρ` of `c`, of the
kinds of LC2's hierarchy (flows, detector couplings, in any sequence, at any times,
chosen adaptively), move a reading at `x` by a tail that is exponentially small in how far
`x` is outside the cone. The bound grows with the number of operations, linearly.

## Exact scope

* **An error, not an identity**: inside the cone nothing is claimed.
* **Linear in `n`.** Operations at one time cost one tail (`IdOffG.mul`); at `n` times,
  `n` tails. Whether the sum can be replaced by one tail is not examined.
* **The carrier only.** The other side's pointers and registers enter through the choice
  of the unitary at each ray, which is unrestricted. The observer's own detector flow,
  between the operations, is not in the statement: the reading is an expectation on the
  carrier.
* **The lattice Dirac law on the torus**, as `RecordLayer/RecordConeOrder.lean`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #447;
`specs/lorentzian-causality-programme.md` (§32, §33);
`specs/unified-record-spacetime-plan.md` (UD-571, UD-572);
`RecordLayer/RecordConeOrder.lean` (`abs_arenaObs_kick_sub_torus_le`);
`RecordLayer/GraphCone.lean` (`IdOffG`, `SiteSuppG`);
`RecordLayer/NoSignallingFramework.lean` (`runProtocol`,
`abs_reading_runProtocol_sub_le`); `RecordLayer/UnifiedReleasedReturn.lean`
(`arenaKick_idxFreeU_sub_smul_one`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

/-! ### The class of kicks on a set of sites -/

section Graph

variable {n V : Type*} [Fintype n] [DecidableEq n] {σ : n → V} {Y : Set V}

omit [Fintype n] in
theorem idOffG_one : IdOffG σ Y (1 : Matrix n n ℂ) := fun _ _ _ => Matrix.one_apply

theorem IdOffG.mul {A B : Matrix n n ℂ} (hA : IdOffG σ Y A) (hB : IdOffG σ Y B) :
    IdOffG σ Y (A * B) := by
  intro p q h
  rw [Matrix.mul_apply]
  rcases h with hp | hq
  · have hAp : ∀ k, A p k = if p = k then 1 else 0 := fun k => hA p k (Or.inl hp)
    simp only [hAp, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    exact hB p q (Or.inl hp)
  · have hBq : ∀ k, B k q = if k = q then 1 else 0 := fun k => hB k q (Or.inr hq)
    simp only [hBq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact hA p q (Or.inr hq)

theorem exp_mul_of_mul_eq_zero (X C : Matrix n n ℂ) (h : X * C = 0) : exp X * C = C := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ => exp (u • X) * C) 0 t := fun t => by
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t).mul_const C
    have hc : Commute X (exp (t • X)) := ((Commute.refl X).smul_right t).exp_right
    have h0 : X * exp (t • X) * C = 0 := by rw [hc.eq, Matrix.mul_assoc, h, Matrix.mul_zero]
    rwa [h0] at h1
  have hconst := is_const_of_deriv_eq_zero (f := fun u : ℝ => exp (u • X) * C)
    (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
  simpa using hconst

theorem mul_exp_of_mul_eq_zero (X C : Matrix n n ℂ) (h : C * X = 0) : C * exp X = C := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ => C * exp (u • X)) 0 t := fun t => by
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t).const_mul C
    have h0 : C * (X * exp (t • X)) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
    rwa [h0] at h1
  have hconst := is_const_of_deriv_eq_zero (f := fun u : ℝ => C * exp (u • X))
    (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
  simpa using hconst

/-- ★★ **The exponential of a matrix supported on a set of sites is the identity off
it.** -/
theorem idOffG_exp_of_siteSuppG {X : Matrix n n ℂ} (hX : SiteSuppG σ Y X) :
    IdOffG σ Y (exp X) := by
  intro p q h
  rcases h with hp | hq
  · have hCX : (Matrix.diagonal fun k => if k = p then (1 : ℂ) else 0) * X = 0 := by
      ext a b
      rw [Matrix.diagonal_mul]
      by_cases ha : a = p
      · have hz : X a b = 0 := by
          by_contra hne
          exact hp (ha ▸ (hX a b hne).1)
        simp [hz]
      · simp [ha]
    have h1 := congrFun (congrFun (mul_exp_of_mul_eq_zero X _ hCX) p) q
    simpa [Matrix.diagonal_mul, Matrix.diagonal_apply] using h1
  · have hXC : X * (Matrix.diagonal fun k => if k = q then (1 : ℂ) else 0) = 0 := by
      ext a b
      rw [Matrix.mul_diagonal]
      by_cases hb : b = q
      · have hz : X a b = 0 := by
          by_contra hne
          exact hq (hb ▸ (hX a b hne).2)
        simp [hz]
      · simp [hb]
    have h1 := congrFun (congrFun (exp_mul_of_mul_eq_zero X _ hXC) p) q
    have h2 : exp X p q = if p = q then if p = q then 1 else 0 else 0 := by
      simpa [Matrix.mul_diagonal, Matrix.diagonal_apply, eq_comm] using h1
    rw [h2]
    by_cases hpq : p = q <;> simp [hpq]

/-- ★★ **The flow of an energy supported on the sites is in the class.** -/
theorem idOffG_idxFreeU_of_siteSuppG {G : Matrix n n ℂ} (hG : G.IsHermitian)
    (hS : SiteSuppG σ Y G) (t : ℝ) : IdOffG σ Y (idxFreeU hG t).val := by
  rw [idxFreeU_val]
  refine idOffG_exp_of_siteSuppG fun p q hne => hS p q fun h0 => hne ?_
  simp [Matrix.smul_apply, h0]

/-- The flow of that energy minus a constant is the same map of rays. -/
theorem arenaKick_shifted_energy_eq {G : Matrix n n ℂ} (hG : G.IsHermitian) (E t : ℝ)
    (p : GenArena n) :
    arenaKick (idxFreeU (sub_smul_one_isHermitian hG E) t) p = arenaKick (idxFreeU hG t) p :=
  arenaKick_idxFreeU_sub_smul_one hG E t p

/-- The flow's group law. -/
theorem idxFreeU_add {H : Matrix n n ℂ} (hH : H.IsHermitian) (a b : ℝ) :
    idxFreeU hH (a + b) = idxFreeU hH a * idxFreeU hH b := by
  apply Subtype.ext
  show (idxFreeU hH (a + b)).val = (idxFreeU hH a).val * (idxFreeU hH b).val
  rw [idxFreeU_val, idxFreeU_val, idxFreeU_val, add_smul]
  exact Matrix.exp_add_of_commute _ _
    (((Commute.refl ((-Complex.I) • H)).smul_left a).smul_right b)

end Graph

/-! ### Remote operations at any times during the flow -/

section Torus

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★★★ **`n` remote operations at any times during the flow.** `r i` is the time from
operation `i` to the reading. -/
theorem abs_arenaObs_remote_protocol_sub_le (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {Y : Set (ι → ZMod L)}
    {D : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ} (hD : SiteSuppG Prod.fst {x} D)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) (r : ℕ → ℝ) {T : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hrT : ∀ i, r i ≤ T)
    (W : ℕ → GenArena ((ι → ZMod L) × S) → GenArena ((ι → ZMod L) × S))
    (hW : ∀ i p, ∃ V : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ,
      IdOffG Prod.fst Y V.val ∧ W i p = arenaKick V p)
    (n : ℕ) (p : GenArena ((ι → ZMod L) × S)) :
    |arenaObs D (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) (r n))
          (runProtocol
            (fun i => arenaKick
              (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) (r i - r (i + 1))))
            W n p))
        - arenaObs D (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) (r 0))
            p)|
      ≤ n * (4 * ‖D‖
          * Real.exp (-lam * (siteDist L c x - ρ) + 2 * |J| * Real.sinh lam * T)) := by
  set F := fun t : ℝ => idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t with hF
  have key := abs_reading_runProtocol_sub_le
    (fun i q => arenaObs D (arenaKick (F (r i)) q))
    (fun i => arenaKick (F (r i - r (i + 1)))) W
    (fun _ => 4 * ‖D‖ * Real.exp (-lam * (siteDist L c x - ρ) + 2 * |J| * Real.sinh lam * T))
    (fun i q => by
      show arenaObs D (arenaKick (F (r (i + 1))) (arenaKick (F (r i - r (i + 1))) q))
        = arenaObs D (arenaKick (F (r i)) q)
      rw [arenaKick_arenaKick, hF]
      simp only []
      rw [← idxFreeU_add]
      congr 3
      ring)
    (fun i q => by
      obtain ⟨V, hV, hVq⟩ := hW i q
      show |arenaObs D (arenaKick (F (r i)) (W i q)) - arenaObs D (arenaKick (F (r i)) q)| ≤ _
      rw [hVq]
      refine (abs_arenaObs_kick_sub_torus_le h J μ c x hD hV hlam hY (hr i)
        (idxFreeU_val _ _) q).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have hs : 0 ≤ 2 * |J| * Real.sinh lam :=
        mul_nonneg (by positivity) (Real.sinh_nonneg_iff.2 hlam)
      nlinarith [mul_le_mul_of_nonneg_left (hrT i) hs])
    p n
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at key
  exact key

/-- ★★ **With a margin outside the cone**: at most `n · 4 ‖D‖ e^{−λ m}`. -/
theorem abs_arenaObs_remote_protocol_sub_le_of_margin (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {Y : Set (ι → ZMod L)}
    {D : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ} (hD : SiteSuppG Prod.fst {x} D)
    {lam ρ m : ℝ} (hlam : 0 ≤ lam) (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) (r : ℕ → ℝ) {T : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hrT : ∀ i, r i ≤ T)
    (hm : lam * m + 2 * |J| * Real.sinh lam * T ≤ lam * (siteDist L c x - ρ))
    (W : ℕ → GenArena ((ι → ZMod L) × S) → GenArena ((ι → ZMod L) × S))
    (hW : ∀ i p, ∃ V : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ,
      IdOffG Prod.fst Y V.val ∧ W i p = arenaKick V p)
    (n : ℕ) (p : GenArena ((ι → ZMod L) × S)) :
    |arenaObs D (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) (r n))
          (runProtocol
            (fun i => arenaKick
              (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) (r i - r (i + 1))))
            W n p))
        - arenaObs D (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) (r 0))
            p)|
      ≤ n * (4 * ‖D‖ * Real.exp (-lam * m)) := by
  refine (abs_arenaObs_remote_protocol_sub_le h J μ c x hD hlam hY r hr hrT W hW n p).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  linarith

end Torus

end CSD.RecordLayer

end
