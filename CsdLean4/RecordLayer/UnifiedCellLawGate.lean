/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusLawClockInstance

/-!
# `sqContext`'s cell law on three cells behind the coincidence gate

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, fifty-fifth brick: the cell law
that obligation UO-18 names, `sqContext`'s, for the clock pointer's gated reading. No new
assumption. The cells are the author's choice (2026-12-12): the three parts into which the
gated level swap splits the composite carrier, gate open with the swap `+1`, gate open with
the swap `−1`, and gate closed.

With `g = ⟨gateOp r Y⟩` and `w = ⟨coincProj r⟩`, the three weights are `(w + g)/2`,
`(w − g)/2` and `1 − w`, and `sqContext`'s rate difference between the two open cells is
`cellLaw (−g) w`, where `cellLaw x s = 2 x s / (s² + x² + 2 (1 − s)²)`. It depends on two
readings, the swap's and the gate's, so it is not a law `Φ(−2⟨G₂⟩)` of UD-360. Its flow is
the pointer step of #368 with this function of the ray. With the gate fully open (`s = 1`)
it is the squares law `2x/(1 + x²)` of UD-363, and with the gate closed it is within
`(3/2) s` of zero, so the gated count of UD-362 holds for it with other constants.

* `cellLaw`, `cellLaw_one`, `abs_cellLaw_le_one`, `abs_cellLaw_le`,
  `abs_cellLaw_sub_sqLaw_le`, `contDiff_cellLaw`, `continuous_cellLaw_comp` — the law: it is
  `sqLaw` at `s = 1`, at most one, at most `(3/2)|s|`, and within `3 (1 − s)` of `sqLaw x`
  for `0 ≤ s ≤ 1`;
* ★★ `sqRate_three_sub` — **`sqContext`'s rate difference on three cells is `cellLaw` of the
  moment map's difference and sum** of the first two coordinates;
* `gateCell`, `gateCell_mul_self`, `gateCell_one_mul_neg_one`, `gateCell_add`,
  `arenaObs_gateCell` — for a swap `Y` with `Y² = 1` that does not move the carrier between
  sites, `(coincProj ± gateOp Y)/2` are idempotent, annihilate each other and add up to
  `coincProj`; their weights are `(w ± g)/2`;
* ★★ `cellRead_gate_eq_sqRate` — **the rate of the flow below is `sqContext`'s** on any point
  of `ℂℙ²` whose first two moment coordinates are the weights of the cells `−1` and `+1`;
* `cellEnergy`, `contMDiff_cellEnergy`, `cellFlow`, ★★ `cellFlow_of_lift_eq_zero` — the
  energy `−2⟨A⟩ − 2⟨B_A⟩ f(θ₂) + cellRead(−2⟨B_B⟩, −2⟨B_P⟩) g(ψ₂)` on the two-torus arena, its
  flow, and the flow in closed form on a fibre where the last profile vanishes;
* `coincCellFlow`, `coincCellShift`, ★★ `coincCellFlow_prodRay` — the same on the composite
  carrier, from a product ray on a fibre where both profiles vanish;
* ★★★ `coincCellFlow_gated_reading` — **the gated count with `sqContext`'s three-cell law is
  the clock's**: counts `N_a` at `t_a` with `|2π N_a − R t_a| ≤ 2π`, `N_b` at `t_b` with
  `N_a ≤ N_b ≤ N_a + 3 |z| (t_b − t_a) + 3/2`, and at every flow time of `[t_b, t_c]` a count
  `N` with `|2π N − R t_a| ≤ 2π (3 |z| (t_b − t_a) + 7/2)`.

## Exact scope

* **Three coarse cells.** The weights are those of the three parts, not of basis vectors
  inside them; the law is `sqContext`'s through `sqRate_three_sub`, for any point of `ℂℙ²`
  with those moment coordinates. No map from the composite carrier to `ℂℙ²` is constructed.
* **The cells are projections only for a swap with `Y² = 1`** that keeps the carrier's site
  (`gateCell_mul_self`); the gated count itself does not use this.
* **Symbolic.** The clock's own reading `−2⟨Y⟩ = −α sin(R u)` within `η` up to `t_a`, the
  weights outside and inside the relation, and the six conditions of the thresholds on the
  profile `(−z/R) P` of `halfSqLaw` are hypotheses. No run with values, no moving clock, no
  five-clock check.
* **The fibres where both profiles vanish; a product ray; flow times**, as #393 and UD-362.
  Elsewhere the base moves by a flow that is not a Schrödinger unitary and nothing is
  computed.
* **The thresholds are those of UD-363's law**, because with the gate open the two laws
  agree; the error term is `|z| (5ε + η) t_a` in place of `|z| (2ε + η) t_a`.
* **UO-18 is not met.**

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-6, UA-12, UA-18, UO-18, UD-24, UD-359,
UD-360, UD-362, UD-363); `RecordLayer/CellLawFreedom.lean` (`sqRate`, `sqContext`);
`RecordLayer/UnifiedOddRateLaw.lean` (`oddLaw_gated_count`, `sqLaw`, `sqRate_two_sub`);
`LF4/LawStepFlow.lean` (`hamiltonianFlow_stepEnergy_of_lift_eq_zero`, `lawFlow`);
`RecordLayer/UnifiedLawGate.lean` (`coincLawFlow_gated_reading`, `sqLaw_lipschitz`);
`RecordLayer/UnifiedTorusLawClockInstance.lean` (`halfSqLaw`);
`RecordLayer/UnifiedCoincidence.lean` (`coincProj`, `gateOp`, `coincProj_mul_one_kronecker`);
`RecordLayer/UnifiedGatedReading.lean` (`abs_arenaObs_gateOp_prodRay_sub_le`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The normalised-squares law on three cells -/

/-- **The normalised-squares law on three cells**, as a function of the difference `x` and the
sum `s` of the first two weights: `2 x s / (s² + x² + 2 (1 − s)²)`. -/
def cellLaw (x s : ℝ) : ℝ := 2 * x * s / (s ^ 2 + x ^ 2 + 2 * (1 - s) ^ 2)

theorem cellLaw_den_ge (x s : ℝ) : x ^ 2 + 2 / 3 ≤ s ^ 2 + x ^ 2 + 2 * (1 - s) ^ 2 := by
  nlinarith [sq_nonneg (3 * s - 2)]

theorem cellLaw_den_pos (x s : ℝ) : 0 < s ^ 2 + x ^ 2 + 2 * (1 - s) ^ 2 := by
  nlinarith [cellLaw_den_ge x s, sq_nonneg x]

/-- With the third cell empty the law is the two-cell squares law. -/
theorem cellLaw_one (x : ℝ) : cellLaw x 1 = sqLaw x := by
  unfold cellLaw sqLaw
  congr 1 <;> ring

/-- The law is at most one. -/
theorem abs_cellLaw_le_one (x s : ℝ) : |cellLaw x s| ≤ 1 := by
  have hD := cellLaw_den_pos x s
  rw [cellLaw, abs_div, abs_of_pos hD, div_le_one hD, abs_le]
  constructor <;> nlinarith [sq_nonneg (x + s), sq_nonneg (x - s), sq_nonneg (1 - s)]

private theorem two_abs_le_den (x s : ℝ) :
    |2 * x| ≤ 3 / 2 * (s ^ 2 + x ^ 2 + 2 * (1 - s) ^ 2) := by
  rw [abs_mul, abs_two]
  nlinarith [sq_nonneg (3 * |x| - 2), sq_abs x, cellLaw_den_ge x s]

/-- The law is at most `(3/2) |s|`: it is small when the first two cells are nearly empty. -/
theorem abs_cellLaw_le (x s : ℝ) : |cellLaw x s| ≤ 3 / 2 * |s| := by
  have hD := cellLaw_den_pos x s
  rw [cellLaw, abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_mul]
  have h := mul_le_mul_of_nonneg_right (two_abs_le_den x s) (abs_nonneg s)
  linarith

/-- The law is within `3 (1 − s)` of the two-cell squares law. -/
theorem abs_cellLaw_sub_sqLaw_le (x : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |cellLaw x s - sqLaw x| ≤ 3 * (1 - s) := by
  have hD := cellLaw_den_pos x s
  have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hDD : 0 < (s ^ 2 + x ^ 2 + 2 * (1 - s) ^ 2) * (1 + x ^ 2) := mul_pos hD hx
  have key : cellLaw x s - sqLaw x
      = (1 - s) * (2 * x * (3 * s - 2 - x ^ 2)
          / ((s ^ 2 + x ^ 2 + 2 * (1 - s) ^ 2) * (1 + x ^ 2))) := by
    unfold cellLaw sqLaw
    field_simp
    ring
  have h2 : |3 * s - 2 - x ^ 2| ≤ 2 * (1 + x ^ 2) :=
    abs_le.2 ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩
  rw [key, abs_mul, abs_of_nonneg (sub_nonneg.2 hs1),
    show (3 : ℝ) * (1 - s) = (1 - s) * 3 by ring]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hs1)
  rw [abs_div, abs_of_pos hDD, div_le_iff₀ hDD, abs_mul]
  calc |2 * x| * |3 * s - 2 - x ^ 2|
      ≤ 3 / 2 * (s ^ 2 + x ^ 2 + 2 * (1 - s) ^ 2) * (2 * (1 + x ^ 2)) :=
        mul_le_mul (two_abs_le_den x s) h2 (abs_nonneg _) (mul_nonneg (by norm_num) hD.le)
    _ = 3 * ((s ^ 2 + x ^ 2 + 2 * (1 - s) ^ 2) * (1 + x ^ 2)) := by ring

theorem contDiff_cellLaw : ContDiff ℝ ∞ fun v : ℝ × ℝ => cellLaw v.1 v.2 := by
  unfold cellLaw
  exact ContDiff.div (by fun_prop) (by fun_prop) fun v => (cellLaw_den_pos _ _).ne'

theorem continuous_cellLaw_comp {T : Type*} [TopologicalSpace T] {X W : T → ℝ}
    (hX : Continuous X) (hW : Continuous W) : Continuous fun u => cellLaw (X u) (W u) :=
  contDiff_cellLaw.continuous.comp (hX.prodMk hW)

/-- ★★ **`sqContext`'s rate difference on three cells is `cellLaw` of the moment map's
difference and sum** of the first two coordinates. -/
theorem sqRate_three_sub (p : CPN 3) :
    sqRate p 0 - sqRate p 1
      = cellLaw (momentMap p 0 - momentMap p 1) (momentMap p 0 + momentMap p 1) := by
  have hs := momentMap_sum_eq_one p
  rw [Fin.sum_univ_three] at hs
  have h2 : momentMap p 2 = 1 - (momentMap p 0 + momentMap p 1) := by linarith
  have hpos := sq_sum_pos p
  rw [Fin.sum_univ_three, h2] at hpos
  have hne := hpos.ne'
  have hne2 := (cellLaw_den_pos (momentMap p 0 - momentMap p 1)
    (momentMap p 0 + momentMap p 1)).ne'
  unfold sqRate cellLaw
  rw [Fin.sum_univ_three, h2, ← sub_div, div_eq_div_iff hne hne2]
  ring

/-- The law in the readings `ρ = −2⟨B_B⟩` and `σ = −2⟨B_P⟩` the arena's energies use. -/
def cellRead (ρ σ : ℝ) : ℝ := cellLaw (ρ / 2) (-σ / 2)

theorem cellRead_neg_two (g w : ℝ) : cellRead (-2 * g) (-2 * w) = cellLaw (-g) w := by
  unfold cellRead
  congr 1 <;> ring

theorem contDiff_cellRead : ContDiff ℝ ∞ fun v : ℝ × ℝ => cellRead v.1 v.2 := by
  unfold cellRead cellLaw
  exact ContDiff.div (by fun_prop) (by fun_prop) fun v => (cellLaw_den_pos _ _).ne'

/-! ### The three cells of the gated swap -/

section Cells

variable {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]
  [DecidableEq S] (σ : ι → S) (τ : κ → S) (r : S → S → Prop) [DecidableRel r]

/-- **The open cells of the gated swap**: `(coincProj r + e · gateOp r Y)/2` for `e = ±1`, the
part of the composite carrier where the gate is open and the swap reads `e`. -/
def gateCell (e : ℝ) (Y : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  (1 / 2 : ℝ) • (coincProj σ τ r + e • gateOp σ τ r Y)

variable {Y : Matrix κ κ ℂ}

omit [Fintype S] [DecidableEq S] in
private theorem gate_products (hY0 : ∀ i j, τ i ≠ τ j → Y i j = 0) (hY2 : Y * Y = 1) :
    coincProj σ τ r * gateOp σ τ r Y = gateOp σ τ r Y
      ∧ gateOp σ τ r Y * coincProj σ τ r = gateOp σ τ r Y
      ∧ gateOp σ τ r Y * gateOp σ τ r Y = coincProj σ τ r := by
  have hPP := coincProj_mul_self σ τ r
  have hc := coincProj_mul_one_kronecker σ τ r hY0
  have hKK : ((1 : Matrix ι ι ℂ) ⊗ₖ Y) * ((1 : Matrix ι ι ℂ) ⊗ₖ Y) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hY2, Matrix.one_mul, Matrix.one_kronecker_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [gateOp, ← Matrix.mul_assoc, hPP]
  · rw [gateOp, hc, Matrix.mul_assoc, hPP]
  · rw [gateOp, Matrix.mul_assoc, ← Matrix.mul_assoc _ (coincProj σ τ r), ← hc,
      Matrix.mul_assoc, hKK, Matrix.mul_one, hPP]

omit [Fintype S] [DecidableEq S] in
/-- For a swap with `Y² = 1` that keeps the carrier's site, each open cell is idempotent. -/
theorem gateCell_mul_self (hY0 : ∀ i j, τ i ≠ τ j → Y i j = 0) (hY2 : Y * Y = 1) {e : ℝ}
    (he : e * e = 1) : gateCell σ τ r e Y * gateCell σ τ r e Y = gateCell σ τ r e Y := by
  obtain ⟨h1, h2, h3⟩ := gate_products σ τ r hY0 hY2
  have hPP := coincProj_mul_self σ τ r
  have hee : (e : ℂ) ^ 2 = 1 := by
    rw [sq]
    exact_mod_cast he
  simp only [gateCell, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hPP,
    h1, h2, h3, smul_add, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  push_cast
  linear_combination (coincProj σ τ r i j * (1 / 4)) * hee

omit [Fintype S] [DecidableEq S] in
/-- The two open cells annihilate each other. -/
theorem gateCell_one_mul_neg_one (hY0 : ∀ i j, τ i ≠ τ j → Y i j = 0) (hY2 : Y * Y = 1) :
    gateCell σ τ r 1 Y * gateCell σ τ r (-1) Y = 0 := by
  obtain ⟨h1, h2, h3⟩ := gate_products σ τ r hY0 hY2
  have hPP := coincProj_mul_self σ τ r
  simp only [gateCell, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hPP,
    h1, h2, h3, smul_add, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Matrix.zero_apply]
  push_cast
  ring

omit [Fintype S] [DecidableEq S] in
/-- The two open cells add up to the open gate. -/
theorem gateCell_add (Y : Matrix κ κ ℂ) :
    gateCell σ τ r 1 Y + gateCell σ τ r (-1) Y = coincProj σ τ r := by
  ext i j
  simp only [gateCell, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

omit [Fintype S] [DecidableEq S] in
/-- The weight of an open cell: `(w + e g)/2`. -/
theorem arenaObs_gateCell (e : ℝ) (Y : Matrix κ κ ℂ) (P : GenArena (ι × κ)) :
    arenaObs (gateCell σ τ r e Y) P
      = (arenaObs (coincProj σ τ r) P + e * arenaObs (gateOp σ τ r Y) P) / 2 := by
  rw [gateCell, arenaObs_smul_real, arenaObs_add, arenaObs_smul_real]
  ring

omit [Fintype S] [DecidableEq S] in
/-- ★★ **The rate of the gated flow is `sqContext`'s on the three cells.** For any point of
`ℂℙ²` whose first two moment coordinates are the weights of the cells `−1` and `+1` (the
third is then the weight of the closed gate), the function `cellRead` of the two readings is
`sqContext`'s rate difference. -/
theorem cellRead_gate_eq_sqRate (Y : Matrix κ κ ℂ) (P : GenArena (ι × κ)) (p₃ : CPN 3)
    (h0 : momentMap p₃ 0 = arenaObs (gateCell σ τ r (-1) Y) P)
    (h1 : momentMap p₃ 1 = arenaObs (gateCell σ τ r 1 Y) P) :
    cellRead (-2 * arenaObs (gateOp σ τ r Y) P) (-2 * arenaObs (coincProj σ τ r) P)
      = (sqContext 3).rate p₃ 0 - (sqContext 3).rate p₃ 1 := by
  rw [sqContext_rate, sqRate_three_sub, h0, h1, arenaObs_gateCell, arenaObs_gateCell,
    cellRead_neg_two]
  congr 1 <;> ring

end Cells

/-! ### The arena flow -/

section Step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- `cellRead` of two `C^∞` functions of the base is `C^∞`. -/
theorem contMDiff_cellRead_comp {F G : M → ℝ} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F)
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun s : M => cellRead (F s) (G s)) :=
  contDiff_cellRead.comp_contMDiff (hF.prodMk_space hG)

end Step

section Arena

variable {N : ℕ} {f g : ℝ → ℝ} (A BA BB BP : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)

/-- **The energy with the three-cell law on the last pointer**:
`−2⟨A⟩ − 2⟨B_A⟩ f(θ₂) + cellRead(−2⟨B_B⟩, −2⟨B_P⟩) g(ψ₂)` on `ℂℙᴺ × T² × T²`. -/
noncomputable def cellEnergy (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) :
    EchoSigma N → ℝ :=
  stepEnergy (coupledEnergy A BA hf)
    (fun p : KSigma (N + 1) =>
      cellRead (schrodingerHamiltonian BB p.1) (schrodingerHamiltonian BP p.1)) hg

theorem contMDiff_cellEnergy (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, EchoModel N) 𝓘(ℝ, ℝ) ∞ (cellEnergy A BA BB BP hf hg) :=
  contMDiff_stepEnergy (contMDiff_coupledEnergy A BA hf hc)
    (contMDiff_cellRead_comp
      (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) BB))
      (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) BP))) hg hcg

/-- **The flow with the three-cell law on the last pointer**, for the form `echoForm`. -/
noncomputable def cellFlow (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (t : ℝ) : EchoSigma N → EchoSigma N :=
  (echoForm_isSymplectic N).hamiltonianFlow (contMDiff_cellEnergy A BA BB BP hf hg hc hcg) t

variable {A BA BB BP}

/-- ★★ **The flow with the three-cell law, on a fibre where the last profile vanishes.** The
ray moves by the Schrödinger unitary of `A + f(θ₂) B_A`, the first pointer as in the route's
flows, and the last pointer's angle advances by `g'(ψ₂)` times the accumulated `cellRead` of
the two readings along that orbit. -/
theorem cellFlow_of_lift_eq_zero (hA : A.IsHermitian) (hBA : BA.IsHermitian)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (t : ℝ) (x : CPN (N + 1)) (θ : KTorus)
    {ψ : KTorus} (hψ : hg.lift ψ.2 = 0) :
    cellFlow A BA BB BP hf hg hc hcg t ((x, θ), ψ)
      = ((Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hBA hf θ.2) t • x,
            (θ.1 + ((hf.deriv_periodic.lift θ.2 * coupledAccum hA hBA hf θ.2 x t : ℝ) :
              AddCircle (1 : ℝ)), θ.2)),
          (ψ.1 + ((hg.deriv_periodic.lift ψ.2 * ∫ u in (0 : ℝ)..t,
              cellRead
                (schrodingerHamiltonian BB
                  (Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hBA hf θ.2) u • x))
                (schrodingerHamiltonian BP
                  (Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hBA hf θ.2) u • x))
              : ℝ) : AddCircle (1 : ℝ)), ψ.2)) := by
  have h := hamiltonianFlow_stepEnergy_of_lift_eq_zero (arenaForm_isSymplectic N)
    (contMDiff_coupledEnergy A BA hf hc)
    (contMDiff_cellRead_comp
      (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) BB))
      (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) BP))) hg hcg t
    (x, θ) hψ
  simp only [hamiltonianFlow_coupledEnergy hA hBA hf hc] at h
  exact h

end Arena

/-! ### The flow on the composite carrier -/

section PairFlow

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {a b : ℕ}
  (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f h : ℝ → ℝ}
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {G₁ G₂ P₂ : Matrix (ι × κ) (ι × κ) ℂ}

/-- **The joint flow of a composite carrier with two pointers, the last one driven by the
three-cell law** of the readings of `G₂` and `P₂`. -/
noncomputable def coincCellFlow (A₀ : Matrix ι ι ℂ) (C₀ : Matrix κ κ ℂ)
    (G₁ G₂ P₂ : Matrix (ι × κ) (ι × κ) ℂ) (hf : Function.Periodic f 1)
    (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f) (hch : ContDiff ℝ ∞ h) (t : ℝ) :
    EchoSigma (a * (b + 1) + b) → EchoSigma (a * (b + 1) + b) :=
  cellFlow
    (Matrix.reindex (prodIdx e₁ e₂) (prodIdx e₁ e₂) (compositeH A₀ C₀))
    (Matrix.reindex (prodIdx e₁ e₂) (prodIdx e₁ e₂) G₁)
    (Matrix.reindex (prodIdx e₁ e₂) (prodIdx e₁ e₂) G₂)
    (Matrix.reindex (prodIdx e₁ e₂) (prodIdx e₁ e₂) P₂) hf hh hc hch t

/-- **The last pointer's lifted displacement from a product ray**, on a fibre where both
profiles vanish: `z` times the accumulated `cellRead` of `−2⟨G⟩` and `−2⟨P⟩` along the two
carriers' uncoupled orbits. -/
noncomputable def coincCellShift (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (G P : Matrix (ι × κ) (ι × κ) ℂ) (z : ℝ) (p : GenArena ι) (q : GenArena κ) (t : ℝ) : ℝ :=
  z * ∫ s in (0 : ℝ)..t, cellRead
    (-2 * arenaObs G (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)))
    (-2 * arenaObs P (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)))

/-- ★★ **The flow from a product ray, on a fibre where both profiles vanish.** The carrier
stays a product ray, each carrier moving by its own uncoupled propagator; the first pointer
advances by `coincShift` of its observable and the last by `coincCellShift`. -/
theorem coincCellFlow_prodRay (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian) (hf : Function.Periodic f 1)
    (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f) (hch : ContDiff ℝ ∞ h) (t : ℝ)
    (p : GenArena ι) (q : GenArena κ) {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0)
    (hψ : hh.lift ψ.2 = 0) :
    coincCellFlow e₁ e₂ A₀ C₀ G₁ G₂ P₂ hf hh hc hch t
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)
      = ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (arenaKick (idxFreeU hA t) p) (arenaKick (idxFreeU hC t) q)),
          (θ.1 + ((coincShift hA hC G₁ (hf.deriv_periodic.lift θ.2) p q t : ℝ)
            : AddCircle (1 : ℝ)), θ.2)),
         (ψ.1 + ((coincCellShift hA hC G₂ P₂ (hh.deriv_periodic.lift ψ.2) p q t : ℝ)
            : AddCircle (1 : ℝ)), ψ.2)) := by
  have hH := compositeH_isHermitian hA hC
  have key : ∀ s, Matrix.schrodingerUnitary (coupledMatrix_isHermitian
        (hH.reindex (prodIdx e₁ e₂)) (hG₁.reindex (prodIdx e₁ e₂)) hf θ.2) s
        • (idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q) : CPN (a * (b + 1) + b + 1))
      = idxArenaEquiv (prodIdx e₁ e₂)
          (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) := fun s => by
    rw [← idxArenaEquiv_kick (prodIdx e₁ e₂) hH hG₁ hf θ.2 s,
      idxCarrierU_of_lift_eq_zero hH hG₁ hf hθ, arenaKick_idxFreeU_composite]
  have hfst : hf.deriv_periodic.lift θ.2
        * coupledAccum (hH.reindex (prodIdx e₁ e₂)) (hG₁.reindex (prodIdx e₁ e₂)) hf θ.2
          (idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q)) t
      = coincShift hA hC G₁ (hf.deriv_periodic.lift θ.2) p q t := by
    unfold coupledAccum coincShift
    simp only [key, schrodingerHamiltonian_reindex]
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [coincCellFlow, cellFlow_of_lift_eq_zero (hH.reindex (prodIdx e₁ e₂))
    (hG₁.reindex (prodIdx e₁ e₂)) hf hh hc hch t _ θ hψ, hfst]
  simp only [key, schrodingerHamiltonian_reindex, coincCellShift]

end PairFlow

/-! ### The gated reading -/

section Integrals

/-- Two continuous rates within `η` of each other on `[s, t]` accumulate within
`η (t − s)`. -/
theorem abs_integral_sub_le_of_abs_sub_le {F F' : ℝ → ℝ} (hF : Continuous F)
    (hF' : Continuous F') {η s t : ℝ} (hst : s ≤ t)
    (h : ∀ u, s ≤ u → u ≤ t → |F u - F' u| ≤ η) :
    |(∫ u in s..t, F u) - ∫ u in s..t, F' u| ≤ η * (t - s) := by
  rw [← intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hF'.intervalIntegrable _ _)]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (C := η) (f := fun u : ℝ => F u - F' u) (fun u hu => by
      rw [Set.uIoc_of_le hst] at hu
      rw [Real.norm_eq_abs]
      exact h u hu.1.le hu.2)
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hI

/-- The displacement over `[s, t]` from a bound of the rate. -/
theorem abs_mul_integral_sub_le {F : ℝ → ℝ} (hF : Continuous F) (z : ℝ) {M s t : ℝ}
    (hst : s ≤ t) (h : ∀ u, s ≤ u → u ≤ t → |F u| ≤ M) :
    |z * (∫ u in (0 : ℝ)..t, F u) - z * ∫ u in (0 : ℝ)..s, F u| ≤ |z| * M * (t - s) := by
  have hi : ∀ x y : ℝ, IntervalIntegrable F volume x y := fun x y => hF.intervalIntegrable _ _
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (C := M) (f := F) (fun u hu => by
      rw [Set.uIoc_of_le hst] at hu
      rw [Real.norm_eq_abs]
      exact h u hu.1.le hu.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hI
  rw [← mul_sub, intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s), abs_mul]
  calc |z| * |∫ u in s..t, F u| ≤ |z| * (M * (t - s)) :=
        mul_le_mul_of_nonneg_left hI (abs_nonneg z)
    _ = |z| * M * (t - s) := by ring

end Integrals

section Reading

variable {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]
  [DecidableEq S] {a b : ℕ} (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f h : ℝ → ℝ}
  (σ : ι → S) (τ : κ → S) (r : S → S → Prop) [DecidableRel r]
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {G₁ : Matrix (ι × κ) (ι × κ) ℂ} {Y : Matrix κ κ ℂ}

/-- ★★★ **The gated count with `sqContext`'s three-cell law is the clock's.** For
`coincCellFlow` with its last pointer driven by the three-cell law of `gateOp r Y` and
`coincProj r`, from a product ray on a fibre where both profiles vanish, `z ≤ 0` the
derivative of the last pointer's profile. Suppose that up to `t_a` the two carriers have
weight at most `ε` outside the relation and the clock's own reading `−2⟨Y⟩` is within `η` of
`−α sin(R u)`, and that on `[t_b, t_c]` they have weight at most `ε` inside the relation with
`(3/2) |z| ε (t_c − t_b) ≤ 1/6`. Then, under the thresholds' conditions on the profile
`(−z/R) P` of `halfSqLaw` with the error `|z| (5ε + η) t_a`, the pointer has a count `N_a` at
`t_a` with `|2π N_a − R t_a| ≤ 2π`; a count `N_b` at `t_b` with
`N_a ≤ N_b ≤ N_a + 3 |z| (t_b − t_a) + 3/2`; and at every flow time of `[t_b, t_c]` a count
`N` that is `N_b` or `N_b + 1`, with `|2π N − R t_a| ≤ 2π (3 |z| (t_b − t_a) + 7/2)`. -/
theorem coincCellFlow_gated_reading (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    {α : ℝ} (hα : 0 ≤ α)
    (hf : Function.Periodic f 1) (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f)
    (hch : ContDiff ℝ ∞ h) (p : GenArena ι) (q : GenArena κ) {θ ψ : KTorus}
    (hθ : hf.lift θ.2 = 0) (hψ : hh.lift ψ.2 = 0) (hz : hh.deriv_periodic.lift ψ.2 ≤ 0)
    {R c d η ε ta tb tc : ℝ} (hR : 0 < R) (hd : -1 < d) (hdc : d ≤ c) (hc1 : c ≤ 1)
    (hη : 0 ≤ η) (hε : 0 ≤ ε) (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hclock : ∀ u, 0 ≤ u → u ≤ ta →
      |-2 * arenaObs Y (arenaKick (idxFreeU hC u) q) - -(α * Real.sin (R * u))| ≤ η)
    (hopen : ∀ s, 0 ≤ s → s ≤ ta →
      arenaObs (coincProj σ τ fun x y => ¬ r x y)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hclosed : ∀ s, tb ≤ s → s ≤ tc →
      arenaObs (coincProj σ τ r)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hsmall : 3 / 2 * |hh.deriv_periodic.lift ψ.2| * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : |hh.deriv_periodic.lift ψ.2| * (5 * ε + η) * ta < rep ψ.1)
    (h₂ : rep ψ.1 + |hh.deriv_periodic.lift ψ.2| * (5 * ε + η) * ta ≤ 1 / 6)
    (h₃ : 1 / 6 < rep ψ.1 + -hh.deriv_periodic.lift ψ.2 / R * lawProfile halfSqLaw α c
      - |hh.deriv_periodic.lift ψ.2| * (5 * ε + η) * ta)
    (h₄ : rep ψ.1 + -hh.deriv_periodic.lift ψ.2 / R * lawProfile halfSqLaw α c
      + |hh.deriv_periodic.lift ψ.2| * (5 * ε + η) * ta ≤ 1 / 3)
    (h₅ : 1 / 3 < rep ψ.1 + -hh.deriv_periodic.lift ψ.2 / R * lawProfile halfSqLaw α d
      - |hh.deriv_periodic.lift ψ.2| * (5 * ε + η) * ta)
    (h₆ : rep ψ.1 + -hh.deriv_periodic.lift ψ.2 / R * lawProfile halfSqLaw α (-1)
      + |hh.deriv_periodic.lift ψ.2| * (5 * ε + η) * ta ≤ 5 / 6) :
    ∃ Na Nb : ℕ,
      IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincCellFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) (coincProj σ τ r)
            hf hh hc hch t ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) ta Na
        ∧ |(Na : ℝ) * (2 * Real.pi) - R * ta| ≤ 2 * Real.pi
        ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
            {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
            (fun t => coincCellFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) (coincProj σ τ r)
              hf hh hc hch t ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) tb Nb
        ∧ Na ≤ Nb
        ∧ (Nb : ℝ) ≤ Na + 3 * |hh.deriv_periodic.lift ψ.2| * (tb - ta) + 3 / 2
        ∧ ∀ t, tb ≤ t → t ≤ tc →
            ∃ N, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
                {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
                (fun t => coincCellFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) (coincProj σ τ r)
                  hf hh hc hch t ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) t N
              ∧ Nb ≤ N ∧ N ≤ Nb + 1
              ∧ |(N : ℝ) * (2 * Real.pi) - R * ta|
                  ≤ 2 * Real.pi
                    * (3 * |hh.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
  set z := hh.deriv_periodic.lift ψ.2 with hzdef
  have hπ := Real.pi_pos
  have hz0 : 0 ≤ |z| := abs_nonneg z
  -- the two readings and the rate
  set g : ℝ → ℝ := fun u => arenaObs (gateOp σ τ r Y)
    (prodRay (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q)) with hgdef
  set w : ℝ → ℝ := fun u => arenaObs (coincProj σ τ r)
    (prodRay (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q)) with hwdef
  have hgc : Continuous g := continuous_arenaObs_prodRay_free hA hC (gateOp σ τ r Y) p q
  have hwc : Continuous w := continuous_arenaObs_prodRay_free hA hC (coincProj σ τ r) p q
  have hFc : Continuous fun u => cellLaw (-g u) (w u) := continuous_cellLaw_comp hgc.neg hwc
  have hw0 : ∀ u, 0 ≤ w u := fun u =>
    arenaObs_coincProj_prodRay_nonneg σ τ r (arenaKick (idxFreeU hA u) p)
      (arenaKick (idxFreeU hC u) q)
  have hw1 : ∀ u, w u ≤ 1 := fun u => by
    have h1 := arenaObs_coincProj_add_not σ τ r
      (prodRay (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q))
    have h2 := arenaObs_coincProj_prodRay_nonneg σ τ (fun x y => ¬ r x y)
      (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q)
    show arenaObs _ _ ≤ 1
    linarith
  have hD : ∀ t, coincCellShift hA hC (gateOp σ τ r Y) (coincProj σ τ r) z p q t
      = z * ∫ u in (0 : ℝ)..t, cellLaw (-g u) (w u) := fun t => by
    unfold coincCellShift
    simp only [cellRead_neg_two]
    rfl
  -- the displacement while the gate is open
  have hopen' : ∀ t, 0 ≤ t → t ≤ ta →
      |coincCellShift hA hC (gateOp σ τ r Y) (coincProj σ τ r) z p q t
          - -z * ∫ s in (0 : ℝ)..t, halfSqLaw (α * Real.sin (R * s))|
        ≤ |z| * (5 * ε + η) * ta := by
    intro t ht0 htta
    have hσc : Continuous fun u : ℝ => -halfSqLaw (α * Real.sin (R * u)) :=
      (contDiff_halfSqLaw.continuous.comp
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).neg
    have hI := abs_integral_sub_le_of_abs_sub_le hFc hσc (η := 5 * ε + η) ht0
      (fun u hu0 hut => by
        have h1 := abs_arenaObs_gateOp_prodRay_sub_le σ τ r hY (arenaKick (idxFreeU hA u) p)
          (arenaKick (idxFreeU hC u) q)
        have h2 := hopen u hu0 (hut.trans htta)
        have h3 := hclock u hu0 (hut.trans htta)
        have h4 := arenaObs_coincProj_add_not σ τ r
          (prodRay (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q))
        have h5 := abs_cellLaw_sub_sqLaw_le (-g u) (hw0 u) (hw1 u)
        have h6 := sqLaw_lipschitz (-g u) (-(α * Real.sin (R * u)) / 2)
        have h7 : -halfSqLaw (α * Real.sin (R * u)) = sqLaw (-(α * Real.sin (R * u)) / 2) := by
          rw [← halfSqLaw_neg]
          rfl
        have h8 : |-g u - -(α * Real.sin (R * u)) / 2| ≤ ε + η / 2 := by
          rw [abs_le] at h1 h3 ⊢
          constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
        have h9 : 1 - w u ≤ ε := by
          show 1 - arenaObs _ _ ≤ ε
          linarith
        rw [h7]
        calc |cellLaw (-g u) (w u) - sqLaw (-(α * Real.sin (R * u)) / 2)|
            ≤ |cellLaw (-g u) (w u) - sqLaw (-g u)|
              + |sqLaw (-g u) - sqLaw (-(α * Real.sin (R * u)) / 2)| := abs_sub_le _ _ _
          _ ≤ 3 * (1 - w u) + 2 * (ε + η / 2) := add_le_add h5 (h6.trans (by linarith))
          _ ≤ 5 * ε + η := by linarith)
    rw [sub_zero, intervalIntegral.integral_neg] at hI
    rw [hD, show z * (∫ u in (0 : ℝ)..t, cellLaw (-g u) (w u))
        - -z * ∫ s in (0 : ℝ)..t, halfSqLaw (α * Real.sin (R * s))
      = z * ((∫ u in (0 : ℝ)..t, cellLaw (-g u) (w u))
          - -∫ u in (0 : ℝ)..t, halfSqLaw (α * Real.sin (R * u))) by ring, abs_mul]
    have hε5 : 0 ≤ 5 * ε + η := by linarith
    calc |z| * |(∫ u in (0 : ℝ)..t, cellLaw (-g u) (w u))
            - -∫ u in (0 : ℝ)..t, halfSqLaw (α * Real.sin (R * u))|
        ≤ |z| * ((5 * ε + η) * t) := mul_le_mul_of_nonneg_left hI hz0
      _ ≤ |z| * ((5 * ε + η) * ta) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htta hε5) hz0
      _ = |z| * (5 * ε + η) * ta := by ring
  have hγ : ∀ t, 0 ≤ t → t ≤ tc →
      (coincCellFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) (coincProj σ τ r) hf hh hc hch t
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)).2
        = pshift (coincCellShift hA hC (gateOp σ τ r Y) (coincProj σ τ r) z p q t) ψ :=
    fun t _ _ => by
      rw [coincCellFlow_prodRay e₁ e₂ hA hC hG₁ hf hh hc hch t p q hθ hψ]
      rfl
  obtain ⟨Na, Nb, hNa, hNa', hNb, hNab, hNb', hwin⟩ := oddLaw_gated_count
    (Y := KSigma (a * (b + 1) + b + 1))
    (γ := fun t => coincCellFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) (coincProj σ τ r)
      hf hh hc hch t ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ))
    (q := ψ) (D := fun t => coincCellShift hA hC (gateOp σ τ r Y) (coincProj σ τ r) z p q t)
    (κ := -z) (δ := |z| * (5 * ε + η) * ta) (v := |z|)
    contDiff_halfSqLaw.continuous halfSqLaw_neg hα (fun x hx _ => halfSqLaw_nonneg hx)
    (by linarith) hR (by positivity) hd hdc hc1 hta hab hbc hγ hopen'
    h₁ h₂ h₃ h₄ h₅ h₆
    (fun s t _ hst _ => by
      have h := abs_mul_integral_sub_le hFc z (M := 1) hst
        (fun u _ _ => abs_cellLaw_le_one _ _)
      rw [hD, hD]
      linarith)
    (fun s t hbs hst htc => by
      have h := abs_mul_integral_sub_le hFc z (M := 3 / 2 * ε) hst
        (fun u hsu hut => (abs_cellLaw_le _ _).trans (by
          rw [abs_of_nonneg (hw0 u)]
          have := hclosed u (hbs.trans hsu) (hut.trans htc)
          show 3 / 2 * arenaObs _ _ ≤ _
          linarith))
      have hmono : |z| * (3 / 2 * ε) * (t - s) ≤ |z| * (3 / 2 * ε) * (tc - tb) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [hD, hD]
      linarith)
  have hNb'' : (Nb : ℝ) ≤ Na + 3 * |z| * (tb - ta) + 3 / 2 := by linarith
  refine ⟨Na, Nb, hNa, hNa', hNb, hNab, hNb'', fun t hbt htc => ?_⟩
  obtain ⟨N, hN, h1, h2⟩ := hwin t hbt htc
  refine ⟨N, hN, h1, h2, ?_⟩
  have hNa1 : (Na : ℝ) ≤ N := by exact_mod_cast hNab.trans h1
  have hN1 : (N : ℝ) ≤ Nb + 1 := by exact_mod_cast h2
  have htr : 0 ≤ 3 * |z| * (tb - ta) := by
    have : 0 ≤ tb - ta := sub_nonneg.2 hab
    positivity
  rw [abs_le] at hNa' ⊢
  constructor
  · nlinarith [hNa'.1, hNa'.2]
  · nlinarith [hNa'.1, hNa'.2]

end Reading

end CSD.RecordLayer

end
