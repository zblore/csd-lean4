/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ReusedPointerRecord

/-!
# RecordLayer/RecordReuseHamiltonian: what the reused pointer's controls can read

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme "From physical
records to emergent spacetime", RS3 (autonomous record formation and apparatus reuse), task 2.
BACKLOG #445. No new assumption.

`ReusedPointer.lean` uses the same pointer for every run with no reset. Three things in a run
were chosen there from the earlier records: the projector of the detector (the factor that the
roles name as measured), the two exchanges (the factors that the roles name), and the turn of
the exchange controls (where the pointer sits, `2L` more after every `No` and `3L` more after
every `Yes`). `ReusedPointerRecord.lean` shows that the pointer pair alone does not tell the
outcomes for every carrier. This module shows that each of the three choices is a function of
what the arena holds at that moment, so none of them needs the earlier records.

1. **The detector's projector need not know the roles.** `weightTwo` is the set of the three
   indices of `ℂ⁸` with exactly two digits `1`. On a carrier that holds `1` on one factor and
   `0` on another, the projector on `weightTwo` has the expectation of the projector of the
   third factor, whichever the three factors are (`expectation_weightTwo`), and it acts on the
   carrier's vector as that projector does (`weightTwo_mulVec_rep`). The exchanges keep it
   (`factorSwap_mem_weightTwo`).
2. **Each exchange is named by the register it leaves alone.** The exchange after `Yes`
   exchanges the measured factor with the register of `1`; it is the exchange of the two factors
   other than the register of `0` (`factorSwap_yes_eq`). The exchange after `No` is the exchange
   of the two factors other than the register of `1` (`factorSwap_no_eq`). An exchange does not
   move the register that it leaves alone (`factorSwap_mem_factorYes_of_ne`).
3. **The outcome is a function of the pointer's first angle and the carrier's weight, whatever
   the turn.** Let `L = 1/M` and let every turn be a whole number of steps `L` from `a₀`, as the
   turns `a₀ + 2L #No + 3L #Yes` are. Then the pointer's place in its own cell,
   `cellPos M a₀ θ₁ = rep (M • (θ₁ − a₀)) / M`, is its first angle read from the turn, for every
   such turn at which the pointer is ready (`rep_sub_turn_eq_cellPos`). So the run from a
   calibrated carrier says `Yes` exactly when `cellPos M a₀ θ₁ > L (1 − ⟨weightTwo⟩)`
   (`reused_outcome_iff_cellPos`). The turn and the roles do not appear.

## Main results

* `weightTwo`, `mem_weightTwo_iff_of_roles`, ★★ `expectation_weightTwo`,
  `chainHolds_expectation_weightTwo`, ★★ `weightTwo_mulVec_rep`, `factorSwap_mem_weightTwo`.
* `otherSwap`, ★★ `factorSwap_yes_eq`, `factorSwap_no_eq`.
* `cellPos`, ★★ `rep_sub_turn_eq_cellPos`, ★★★ `reused_outcome_iff_cellPos`.

## Exact scope

* **This is what the controls can read, not yet the energy.** The three facts say that a
  detector with the projector on `weightTwo`, and two exchanges whose controls are functions of
  the first angle and of expectations of the carrier, would do on every calibrated state what
  the run chosen from the records does. The energies themselves and the equality of their flows
  with the run of `ReusedPointer.lean` are not built here. What they still need: a smooth
  control of `(θ₁, ⟨weightTwo⟩)` that is flat off a corridor; smooth indicators of "this factor
  holds `0`" and "this factor holds `1`" that vanish at the weight `p`, which needs `p` away
  from `0` and `1`; and the locality of Hamiltonian flows on the open set where they are flat.
* **Fact 3 does not contradict `no_pointer_readout_of_outcome`**: that theorem is about a
  control that reads the pointer pair alone and is the same for every carrier. Here the control
  reads the carrier's weight too.
* `L = 1/M` with `M` a whole number, so that the cells of length `L` close up on the circle.
* Fact 3 is stated for a run outside its corridor from a calibrated carrier, with the pointer
  ready at its turn.
* With these controls the same three energies would serve every run, so one lap of an outer
  clock would be one run and every later lap another. The joint law would be that of
  `ResetChain.lean`: the outcomes are fixed by the first angle, and they are not independent
  readings.
* The detector's calibration (UA-24) is assumed. The weight is not derived.
* Three qubits, `N = 7`.

## References

`RecordLayer/ReusedPointer.lean` (`reusedProtocol`, `reusedStep`, `reusedRun_spec`,
`reusedHistory_iff`); `RecordLayer/ReusedPointerRecord.lean`
(`no_pointer_readout_of_outcome`); `RecordLayer/RegisterChain.lean` (`factorYes`,
`factorSwap`, `ChainState`); `RecordLayer/FirstLink.lean` (`ChainHolds`,
`rep_mem_supportSubmodule_of_expectation_eq_one`, `expectation_bitProj_rep`);
`RecordLayer/ChainHistories.lean` (`chainBranch`, `chainBranch_eq`, `branchSet`);
`RecordLayer/RecordControlledChain.lean` (the same reading for the chain with a new torus for
every run); `RecordLayer/AutonomousRecordNetwork.lean` (any finite sequence of fixed energies as
one energy); `specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### The detector's projector -/

/-- The indices `4s + 2y + n` of `ℂ⁸` with exactly two digits `1`. -/
def weightTwo : Finset (Fin (7 + 1)) := {3, 5, 6}

/-- Where one factor holds `1` and another holds `0`, the third factor holds `1` exactly at the
indices with two digits `1`. -/
theorem mem_weightTwo_iff_of_roles : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    ∀ i : Fin (7 + 1), i ∈ factorYes b → i ∉ factorYes c →
      (i ∈ weightTwo ↔ i ∈ factorYes a) := by decide

/-- The exchanges keep the number of digits `1`. -/
theorem factorSwap_mem_weightTwo :
    ∀ (a b : Fin 3) (i : Fin (7 + 1)), factorSwap a b i ∈ weightTwo ↔ i ∈ weightTwo := by
  decide

/-- The vector of a carrier that holds `1` on the factor `b` and `0` on the factor `c` vanishes
off the indices where `b` holds `1` and `c` holds `0`. -/
theorem rep_eq_zero_of_holds {b c : Fin 3} {x : CPN (7 + 1)}
    (hb : expectation (bitProj (factorYes b)) x = 1)
    (hc : expectation (bitProj (factorYes c)) x = 0) {i : Fin (7 + 1)}
    (hi : i ∉ factorYes b ∨ i ∈ factorYes c) : x.rep i = 0 := by
  rcases hi with hi | hi
  · exact rep_mem_supportSubmodule_of_expectation_eq_one hb i hi
  · exact rep_mem_supportSubmodule_compl_of_expectation_eq_zero hc i
      (by simpa using hi)

/-- ★★ **The projector on two digits `1` reads the weight, whatever the roles.** On a carrier
that holds `1` on the factor `b` and `0` on the factor `c`, it has the expectation of the
projector of the third factor `a`. -/
theorem expectation_weightTwo {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {x : CPN (7 + 1)} (hb : expectation (bitProj (factorYes b)) x = 1)
    (hc : expectation (bitProj (factorYes c)) x = 0) :
    expectation (bitProj weightTwo) x = expectation (bitProj (factorYes a)) x := by
  rw [expectation_bitProj_rep, expectation_bitProj_rep]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∉ factorYes b ∨ i ∈ factorYes c
  · rw [rep_eq_zero_of_holds hb hc hi]
    simp
  · rw [not_or, not_not] at hi
    have h := mem_weightTwo_iff_of_roles a b c hab hac hbc i hi.1 hi.2
    by_cases hw : i ∈ weightTwo
    · simp [hw, h.1 hw]
    · have ha : i ∉ factorYes a := fun h' => hw (h.2 h')
      simp [hw, ha]

/-- On a calibrated state of the chain the projector on two digits `1` holds the weight. -/
theorem chainHolds_expectation_weightTwo {p : ℝ} {s : ChainState}
    (h : ChainHolds ![p, 1, 0] s) : expectation (bitProj weightTwo) s.2 = p := by
  have h01 : s.1 0 ≠ s.1 1 := s.1.injective.ne (by decide)
  have h02 : s.1 0 ≠ s.1 2 := s.1.injective.ne (by decide)
  have h12 : s.1 1 ≠ s.1 2 := s.1.injective.ne (by decide)
  rw [expectation_weightTwo h01 h02 h12 h.2.1 h.2.2]
  exact h.1

/-- ★★ **On such a carrier's vector the two projectors act alike.** -/
theorem weightTwo_mulVec_rep {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {x : CPN (7 + 1)} (hb : expectation (bitProj (factorYes b)) x = 1)
    (hc : expectation (bitProj (factorYes c)) x = 0) :
    bitProj weightTwo *ᵥ WithLp.ofLp x.rep = bitProj (factorYes a) *ᵥ WithLp.ofLp x.rep := by
  funext i
  unfold bitProj
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  by_cases hi : i ∉ factorYes b ∨ i ∈ factorYes c
  · have h0 : WithLp.ofLp x.rep i = 0 := rep_eq_zero_of_holds hb hc hi
    rw [h0, mul_zero, mul_zero]
  · rw [not_or, not_not] at hi
    have h := mem_weightTwo_iff_of_roles a b c hab hac hbc i hi.1 hi.2
    by_cases hw : i ∈ weightTwo
    · simp [hw, h.1 hw]
    · have ha : i ∉ factorYes a := fun h' => hw (h.2 h')
      simp [hw, ha]

/-! ### The exchanges -/

/-- The exchange of the two factors other than `j`. -/
def otherSwap (j : Fin 3) : Equiv.Perm (Fin (7 + 1)) := ![swapYN, swapSN, swapSY] j

theorem factorSwap_eq_otherSwap : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    factorSwap a b = otherSwap c := by decide

/-- ★★ **The exchange after `Yes` is named by the register of `0`**: it exchanges the two
factors other than that register. -/
theorem factorSwap_yes_eq (r : Equiv.Perm (Fin 3)) :
    factorSwap (r 0) (r 1) = otherSwap (r 2) :=
  factorSwap_eq_otherSwap _ _ _ (r.injective.ne (by decide)) (r.injective.ne (by decide))
    (r.injective.ne (by decide))

/-- **The exchange after `No` is named by the register of `1`.** -/
theorem factorSwap_no_eq (r : Equiv.Perm (Fin 3)) :
    factorSwap (r 0) (r 2) = otherSwap (r 1) :=
  factorSwap_eq_otherSwap _ _ _ (r.injective.ne (by decide)) (r.injective.ne (by decide))
    (r.injective.ne (by decide))

/-! ### The outcome from the pointer's place in its cell -/

/-- **The pointer's place in its own cell**, for cells of length `1/M` that start at `a₀`:
`rep (M • (θ − a₀)) / M`, in `(0, 1/M]`. -/
def cellPos (M : ℕ) (a₀ : ℝ) (θ : AddCircle (1 : ℝ)) : ℝ :=
  rep (M • (θ - ((a₀ : ℝ) : AddCircle (1 : ℝ)))) / M

/-- ★★ **The first angle read from any turn is the pointer's place in its cell.** `L = 1/M`,
the turn `a` a whole number `j` of steps `L` from `a₀`, and the pointer ready at the turn. -/
theorem rep_sub_turn_eq_cellPos {M : ℕ} (hM : 0 < M) (a₀ : ℝ) (j : ℤ) {θ : AddCircle (1 : ℝ)}
    (hθ : rep (θ - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ))) ∈ Ioc (0 : ℝ) (1 / M)) :
    rep (θ - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ))) = cellPos M a₀ θ := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set φ := θ - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)) with hφ
  have hint : ((M : ℕ) • ((((j : ℝ) * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ))) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul,
      show (M : ℝ) * ((j : ℝ) * (1 / (M : ℝ))) = (j : ℝ) by field_simp]
    have h := AddCircle.coe_zsmul (p := (1 : ℝ)) (n := j) (x := (1 : ℝ))
    rw [AddCircle.coe_period, smul_zero, zsmul_eq_mul, mul_one] at h
    exact h
  have hsm : M • φ = M • (θ - ((a₀ : ℝ) : AddCircle (1 : ℝ))) := by
    rw [hφ, AddCircle.coe_add, sub_add_eq_sub_sub, nsmul_sub, hint, sub_zero]
  have hrep : rep (M • φ) = M * rep φ := by
    conv_lhs => rw [← coe_rep φ, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    refine rep_coe_of_mem_Ioc ⟨mul_pos hMr hθ.1, ?_⟩
    have := mul_le_mul_of_nonneg_left hθ.2 hMr.le
    rwa [mul_one_div_cancel hMr.ne'] at this
  unfold cellPos
  rw [← hsm, hrep]
  field_simp

/-- ★★★ **The outcome of a run of the reused pointer is a function of the first angle and the
carrier's weight.** `L = 1/M < 1/8`, the turn a whole number of steps `L` from `a₀`, a
calibrated state of the chain, and a pointer in the branch set of the outcome `b` at that turn.
Then `b` is `Yes` exactly when the pointer's place in its cell is above `L (1 − w)`, `w` the
expectation of the projector on two digits `1`. The turn and the roles do not appear. -/
theorem reused_outcome_iff_cellPos {M : ℕ} (hM : 8 < M) {ε p : ℝ} (hε0 : 0 < ε) (a₀ : ℝ)
    (j : ℤ) {s : ChainState} (h : ChainHolds ![p, 1, 0] s) {q : KTorus} {b : Bool}
    (hq : (q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)), q.2)
      ∈ chainBranch (1 / (M : ℝ)) ε s b) :
    b = true
      ↔ 1 / (M : ℝ) * (1 - expectation (bitProj weightTwo) s.2) < cellPos M a₀ q.1 := by
  have hM0 : 0 < M := by omega
  have hMr : (8 : ℝ) < M := by exact_mod_cast hM
  have hL0 : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  have hL : (1 : ℝ) / M < 1 / 4 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  rw [chainBranch_eq hL0 hL hε0.le s h b] at hq
  rw [chainHolds_expectation_weightTwo h]
  cases b
  · obtain ⟨h1, -⟩ : rep (q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)))
        ∈ Ioc 0 (1 / (M : ℝ) * (1 - p) - ε) ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32) := hq
    have hp : expectation (bitProj (factorYes (s.1 0))) s.2 = p := h.1
    have hp0 : 0 ≤ p := hp ▸ expectation_nonneg_of_idempotent (bitProj_isHermitian _)
      (bitProj_mul_self _) s.2
    have hready : rep (q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)))
        ∈ Ioc (0 : ℝ) (1 / M) := ⟨h1.1, by nlinarith [h1.2]⟩
    rw [← rep_sub_turn_eq_cellPos hM0 a₀ j hready]
    constructor
    · intro hb
      exact absurd hb (by decide)
    · intro hlt
      linarith [h1.2]
  · obtain ⟨h1, -⟩ : rep (q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)))
        ∈ Ioc (1 / (M : ℝ) * (1 - p) + ε) (1 / (M : ℝ)) ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32) := hq
    have hready : rep (q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)))
        ∈ Ioc (0 : ℝ) (1 / M) := ⟨rep_pos _, h1.2⟩
    rw [← rep_sub_turn_eq_cellPos hM0 a₀ j hready]
    exact ⟨fun _ => by linarith [h1.1], fun _ => rfl⟩

end CSD.RecordLayer
