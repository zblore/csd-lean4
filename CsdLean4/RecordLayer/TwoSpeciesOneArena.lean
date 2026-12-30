/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TowerOpenStarts
public import CsdLean4.RecordLayer.SpeciesCone
public import CsdLean4.RecordLayer.UniformStrengthScaling
public import CsdLean4.RecordLayer.JoinedArenas

/-!
# Messengers of three species in one arena: which share a cone, by their records

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP4, tasks 2, 3, 4 and 14; BACKLOG #448
block (6), item (g); `specs/operational-spacetime-architecture.md` §10. No new assumption.

The corpus has, each on its own arena: the cone of the family's messenger with its record
(`torus_confined_messenger_record`); the rate fixed by the hop for every rest energy
(`norm_weighted_torus_propagator_le`); and the species with hop and rest energy multiplied by
`c`, whose propagator at `t` is the other's at `c t` (`exp_scaled_species`). Here three
messengers are in one carrier with no term between them, each with a detector pointer on the
same sites, in one flow of one energy:

* `A`, the family's messenger (hop `2`, rest energy `famMu k`);
* `B`, a messenger with the same hop and **any** rest energy `μ'`;
* `C`, a messenger with hop `2c` and rest energy `c · famMu k`, `2 ≤ c ≤ 12`.

* `famCone_arenaObs_le_any`, `anyDet_shift_confined` — the cone's bound at the detector for
  the hop `2` and any rest energy;
* `spH`, `spGate`, `spStrength`, `spDynamics`, `spReadout`, `spRay`;
* `sp_shift_A`, `sp_shift_B`, `sp_shift_C` — each pointer's displacement on the fibre;
* ★★★ `torus_three_species_one_arena` — **from starts of non-zero volume of the one arena:
  `A`'s detector has counted `0` at `t₀` and `1` at `t₁`; `B`'s detector has counted `0` at
  `t₀`, whatever `μ'` and whatever confined preparation; `C`'s detector has counted `0` at
  `t₀/c` and `1` at `t₁/c`, and `t₁/c < t₀`.** So `A` and `B` have one cone and `C` is
  recorded at the detector before the cone of `A` and `B` allows any record there.

## Exact scope

* **One hop, one cone; another hop, another cone.** The statement for `B` is an upper bound
  (no record before the cone's time) for every rest energy; no packet of `B` is shown to
  arrive. The statement for `C` is exact scaling of `A`'s. A shared cone for all species is
  therefore the assumption that their hops are equal (UD-512), now with the records of both
  cases in one flow.
* **No term between the three carriers.** They are joined only by being in one energy and one
  flow; collective modes of several carriers (task 5) are not treated.
* **Starts of non-zero volume, shrinking with `k`**: the whole carrier's ray turned by a
  unitary within `1/(10⁹ k)` of the identity, the pointers within `1/(10¹⁵ k²)` of
  `(1/12, 0)`.
* **`2 ≤ c ≤ 12`**: the lower end makes `t₁/c < t₀`; the upper end keeps `C`'s detector
  strength `c · 575/(1152 Q)` within the bound of `tower_drift`.
* `C`'s preparation is the family's packet; `A`, `B`, `C` have the one Clifford family of the
  torus family. No clocks are in this arena.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UD-375, UD-383, UD-408, UD-512, UD-532, UD-536);
`RecordLayer/TorusConeRecord.lean` (`famCone_arenaObs_le`, `famDetProj`, `famSrcProj`);
`RecordLayer/TorusOneArenaRecord.lean` (`famDet_shift_confined`, `famDet_shift_aimed`);
`RecordLayer/SpeciesCone.lean` (`latticeDiracHam_real_smul`);
`RecordLayer/UniformStrengthScaling.lean` (`freeShift_real_smul`);
`RecordLayer/TowerOpenStarts.lean` (`tower_det_count_open`);
`RecordLayer/TowerRecordDynamics.lean` (`turnedStartSet`, `towerVolume_turnedStartSet_pos`).
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The cone at the detector, for any rest energy -/

section Cone

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 1600000 in
/-- **The cone at the detector for the hop `2` and any rest energy**: the statement of
`famCone_arenaObs_le` with `μ` in place of the family's rest energy. -/
theorem famCone_arenaObs_le_any {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (μ : ℝ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ (6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
    {v : EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))} (hv : v ≠ 0)
    (hPv : Matrix.toEuclideanLin (famSrcProj L k) v = v) :
    arenaObs (famDetProj L Q k)
        (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2 μ) s)
          (Projectivization.mk ℂ v hv)) ≤ 1000 * k / Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hk18 : (k : ℝ) ≤ (k : ℝ) ^ 8 := by
    have := pow_le_pow_right₀ hk1 (show 1 ≤ 8 by norm_num)
    simpa using this
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have hπ0 := Real.pi_pos
  set lam : ℝ := 1 / (1000 * (k : ℝ)) with hlamdef
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 / 1000 := by
    rw [hlamdef]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hn : ∀ i, 0 ≤ (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) i := fun i => by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have hn1 : ∑ i, (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) i ^ 2 ≤ 1 := by
    simp [Pi.single_apply]
  have hX : ∀ x ∈ (↑(famSourceBox L k) : Set (Fin 3 → ZMod L)),
      coordWeight L (Pi.single (0 : Fin 3) (1 : ℝ)) x ≤ Q := fun x hx => by
    rw [coordWeight_single_zero]
    have hx' : x ∈ torusArcBox L (fun _ => (0 : ℝ)) (fun _ => Real.pi / (60000 * k)) := hx
    have h0 := ringDist0_le_of_mem_ringArc_zero (by positivity) ((mem_torusArcBox.1 hx') 0)
    have e : (L : ℝ) * (Real.pi / (60000 * k)) / (2 * Real.pi) = 65536 / 120000 * Q := by
      rw [hLr]
      field_simp
      ring
    rw [e] at h0
    linarith
  have hval : (famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ) 0).val = 24576 * Q * k := by
    show ((((![24576, 0, 0] : Fin 3 → ℕ) 0 * Q * k : ℕ)) : ZMod L).val = _
    rw [Matrix.cons_val_zero]
    refine ZMod.val_natCast_of_lt ?_
    rw [hL]
    have : 0 < Q * k := Nat.mul_pos (by omega) (by omega)
    nlinarith
  have hY : ∀ y ∈ (↑(famDetectorSites L Q k) : Set (Fin 3 → ZMod L)),
      (Q : ℝ) + (24576 * Q * k - 3 * Q)
        ≤ coordWeight L (Pi.single (0 : Fin 3) (1 : ℝ)) y := fun y hy => by
    rw [coordWeight_single_zero]
    have hy' : y ∈ Finset.univ.filter fun s =>
        torusNear L (fun _ => Real.pi / (20000 * k)) s
          (famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ)) := hy
    have hnear := (Finset.mem_filter.1 hy').2 0
    have hw1 : Real.pi / (20000 * k) ≤ Real.pi / 20000 :=
      div_le_div_of_nonneg_left hπ0.le (by norm_num) (by nlinarith)
    have h0 := le_ringDist0_of_ringNear (L := L) (φ := 3 * Real.pi / 4)
      (w := Real.pi / (20000 * k)) (by positivity) (by linarith) (by linarith)
      (by
        rw [hval, hLr]
        push_cast
        field_simp
        ring) hnear
    have e : (L : ℝ) * (3 * Real.pi / 4 - Real.pi / (20000 * k)) / (2 * Real.pi)
        = 24576 * Q * k - 65536 / 40000 * Q := by
      rw [hLr]
      field_simp
      ring
    rw [e] at h0
    linarith
  have hamp := projAmp_le_norm_of_fixed (famDetProj_isHermitian Q k) (famDetProj_mul_self Q k)
    (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2 μ) s) hv hPv
  rw [idxFreeU_val] at hamp
  have hcone := norm_siteSetProj_torus_propagator_le (L := L) cliffordThree 2 μ
    hn hn1 hlam0 hs0 hX hY
  have hsinh := sinh_le_div_one_sub hlam0 (by linarith)
  have h1 : Real.sinh lam * s
      ≤ lam / (1 - lam) * ((6144 * (Q : ℝ) * k - Q) * (1 - lam)) :=
    mul_le_mul hsinh hs hs0 (div_nonneg hlam0 (by linarith))
  have e1 : lam / (1 - lam) * ((6144 * (Q : ℝ) * k - Q) * (1 - lam))
      = lam * (6144 * (Q : ℝ) * k - Q) := by
    have : (1 : ℝ) - lam ≠ 0 := by linarith
    field_simp
  rw [e1] at h1
  have hexp : -lam * (24576 * (Q : ℝ) * k - 3 * Q) + 2 * |(2 : ℝ)| * Real.sinh lam * s
      ≤ -((Q : ℝ) / (1000 * k)) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have e2 : lam * Q = (Q : ℝ) / (1000 * k) := by
      rw [hlamdef]
      ring
    nlinarith
  have hc : ‖famDetProj L Q k
      * exp (s • ((-Complex.I) • latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 μ))
      * famSrcProj L k‖ ≤ 1000 * k / Q := by
    unfold famDetProj famSrcProj
    refine hcone.trans ((Real.exp_le_exp.2 hexp).trans ?_)
    refine (exp_neg_le_one_div (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hc1 : 1000 * (k : ℝ) / Q ≤ 1 := by
    rw [div_le_one hQ0]
    nlinarith
  have hc0 : (0 : ℝ) ≤ 1000 * k / Q := by positivity
  have ha0 := projAmp_nonneg (famDetProj L Q k)
    (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2 μ) s)
      (Projectivization.mk ℂ v hv))
  rw [← projAmp_sq (famDetProj_isHermitian Q k) (famDetProj_mul_self Q k)]
  have := hamp.trans hc
  nlinarith

/-- The messenger with the hop `2` and the rest energy `μ`. -/
abbrev anyMsgH (L : ℕ) (μ : ℝ) : Matrix (MsgIdx L) (MsgIdx L) ℂ :=
  latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
    (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 μ

omit [NeZero L] in
theorem anyMsgH_isHermitian (μ : ℝ) : (anyMsgH L μ).IsHermitian :=
  latticeDiracHam_isHermitian (L := L) cliffordThree 2 μ

/-- **A confined preparation of any rest energy hardly moves the detector pointer before the
cone's time.** -/
theorem anyDet_shift_confined {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (μ : ℝ) {v : EuclideanSpace ℂ (MsgIdx L)} (hv : v ≠ 0)
    (hPv : Matrix.toEuclideanLin (famSrcProj L k) v = v) {u : ℝ} (h0 : 0 ≤ u)
    (h1 : u ≤ (6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) :
    freeShift (anyMsgH_isHermitian (L := L) μ) (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ))))
      (Projectivization.mk ℂ v hv) u ≤ 1 / 100 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk28 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQle : (Q : ℝ) ≤ Q * k := by nlinarith
  have hl0 : (0 : ℝ) < 1 / (1000 * (k : ℝ)) := by positivity
  have hTAle : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) ≤ 6144 * (Q : ℝ) * k - Q := by
    have h6 : (0 : ℝ) ≤ 6144 * (Q : ℝ) * k - Q := by nlinarith
    nlinarith [mul_nonneg h6 hl0.le]
  have ec : 2 * (575 / (1152 * (Q : ℝ))) * (1000 * (k : ℝ) / Q * (6144 * (Q : ℝ) * k))
      = 18400000 / 3 * (k : ℝ) ^ 2 / Q := by
    field_simp
    ring
  have ec1 : 18400000 / 3 * (k : ℝ) ^ 2 / Q ≤ 1 / 100 := by
    rw [div_le_iff₀ hQ0]
    nlinarith
  rw [show freeShift (anyMsgH_isHermitian (L := L) μ) (famDetProj L Q k)
      (-(575 / (1152 * (Q : ℝ)))) (Projectivization.mk ℂ v hv) u
    = 2 * (575 / (1152 * (Q : ℝ))) * ∫ s in (0 : ℝ)..u, arenaObs (famDetProj L Q k)
        (arenaKick (idxFreeU (anyMsgH_isHermitian (L := L) μ) s)
          (Projectivization.mk ℂ v hv)) from by rw [freeShift]; ring]
  have h := integral_le_of_small
    (continuous_arenaObs_idxFreeU (anyMsgH_isHermitian (L := L) μ) (famDetProj L Q k)
      (Projectivization.mk ℂ v hv)) h0 fun s hs0 hs1 =>
    famCone_arenaObs_le_any hk hQ hL μ hs0 (hs1.trans h1) hv hPv
  have hm0 : (0 : ℝ) ≤ 1000 * (k : ℝ) / Q := by positivity
  have h2 : 1000 * (k : ℝ) / Q * u ≤ 1000 * (k : ℝ) / Q * (6144 * (Q : ℝ) * k) :=
    mul_le_mul_of_nonneg_left (by linarith) hm0
  have h3 := mul_le_mul_of_nonneg_left (h.trans h2)
    (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152 * (Q : ℝ))))
  rw [ec] at h3
  linarith

end Cone

/-! ### The arena -/

section Arena

/-- The index of three messengers. -/
abbrev SpIdx (L : ℕ) : Type := MsgIdx L × (MsgIdx L × MsgIdx L)

variable (L : ℕ) (Q k : ℕ) (μ' c : ℝ)

/-- **The carrier's matrix**: the family's messenger, a messenger of the same hop and the
rest energy `μ'`, and a messenger with the hop and the rest energy multiplied by `c`; no term
between them. -/
abbrev spH : Matrix (SpIdx L) (SpIdx L) ℂ :=
  compositeH (famMsgH L k)
    (compositeH (anyMsgH L μ') (((c : ℝ) : ℂ) • famMsgH L k))

theorem spH_isHermitian : (spH L k μ' c).IsHermitian :=
  compositeH_isHermitian (famMsgH_isHermitian L k)
    (compositeH_isHermitian (anyMsgH_isHermitian μ')
      (real_smul_isHermitian (famMsgH_isHermitian L k) c))

variable [NeZero L]

/-- **The three observables**: the detector's projector of each messenger. -/
def spGate : ℕ → Matrix (SpIdx L) (SpIdx L) ℂ
  | 0 => famDetProj L Q k ⊗ₖ (1 : Matrix (MsgIdx L × MsgIdx L) (MsgIdx L × MsgIdx L) ℂ)
  | 1 => (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ
      (famDetProj L Q k ⊗ₖ (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ))
  | 2 => (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ
      ((1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ famDetProj L Q k)
  | _ => 0

/-- **The three strengths**: `575/(1152 Q)` for `A` and `B`, `c` times that for `C`. -/
def spStrength : ℕ → ℝ
  | 0 | 1 => 575 / (1152 * (Q : ℝ))
  | 2 => c * (575 / (1152 * (Q : ℝ)))
  | _ => 0

variable {L}

theorem spGate_isHermitian : ∀ j, (spGate L Q k j).IsHermitian
  | 0 => kronecker_isHermitian (famDetProj_isHermitian Q k) Matrix.isHermitian_one
  | 1 => kronecker_isHermitian Matrix.isHermitian_one
      (kronecker_isHermitian (famDetProj_isHermitian Q k) Matrix.isHermitian_one)
  | 2 => kronecker_isHermitian Matrix.isHermitian_one
      (kronecker_isHermitian Matrix.isHermitian_one (famDetProj_isHermitian Q k))
  | _ + 3 => Matrix.isHermitian_zero

theorem spGate_mul_self : ∀ j, spGate L Q k j * spGate L Q k j = spGate L Q k j
  | 0 => by
    show famDetProj L Q k ⊗ₖ (1 : Matrix (MsgIdx L × MsgIdx L) (MsgIdx L × MsgIdx L) ℂ)
      * famDetProj L Q k ⊗ₖ (1 : Matrix (MsgIdx L × MsgIdx L) (MsgIdx L × MsgIdx L) ℂ) = _
    rw [← Matrix.mul_kronecker_mul, famDetProj_mul_self, one_mul]
    rfl
  | 1 => by
    show (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ
        (famDetProj L Q k ⊗ₖ (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ))
      * (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ
        (famDetProj L Q k ⊗ₖ (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ)) = _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, famDetProj_mul_self, one_mul]
    rfl
  | 2 => by
    show (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ
        ((1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ famDetProj L Q k)
      * (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ
        ((1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ famDetProj L Q k) = _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, famDetProj_mul_self, one_mul]
    rfl
  | _ + 3 => by
    show (0 : Matrix (SpIdx L) (SpIdx L) ℂ) * 0 = 0
    rw [mul_zero]

set_option synthInstance.maxSize 4096 in
theorem norm_spGate_le (j : ℕ) : ‖spGate L Q k j‖ ≤ 1 :=
  norm_le_one_of_isHermitian_idem (spGate_isHermitian Q k j) (spGate_mul_self Q k j)

theorem spStrength_nonneg {c : ℝ} (hc : 0 ≤ c) : ∀ j, 0 ≤ spStrength Q c j
  | 0 | 1 => by show (0 : ℝ) ≤ 575 / (1152 * (Q : ℝ)); positivity
  | 2 => mul_nonneg hc (by positivity)
  | _ + 3 => le_rfl

theorem spStrength_aux {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 12) :
    c * (575 / (1152 * (Q : ℝ))) ≤ 50 / (8 * (Q : ℝ)) := by
  have h : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
  have e1 : 575 / (1152 * (Q : ℝ)) = 575 / 1152 * (1 / (Q : ℝ)) := by ring
  have e2 : 50 / (8 * (Q : ℝ)) = 50 / 8 * (1 / (Q : ℝ)) := by ring
  have h2 := mul_nonneg hc0 h
  rw [e1, e2]
  nlinarith

theorem spStrength_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 12) :
    ∀ j, spStrength Q c j ≤ 50 / (8 * (Q : ℝ))
  | 0 | 1 => by
    have h := spStrength_aux Q (c := 1) zero_le_one (by norm_num)
    rw [one_mul] at h
    exact h
  | 2 => spStrength_aux Q hc0 hc
  | _ + 3 => by
    show (0 : ℝ) ≤ 50 / (8 * (Q : ℝ))
    positivity

variable (L)

/-- **The dynamics of the arena of three messengers**: one energy. -/
abbrev spDynamics {N : ℕ} (e : SpIdx L ≃ Fin (N + 1)) : ConstraintDynamics (Tower N 2) :=
  towerDynamics (Matrix.reindex e e (spH L k μ' c))
    (fun j => Matrix.reindex e e (spGate L Q k j))
    (f := fun j => scaledTrainF (spStrength Q c j))
    (fun j => scaledTrainF_periodic (spStrength Q c j))
    (fun j => contDiff_scaledTrainF (spStrength Q c j)) 2

/-- **The tick readout of the three detector pointers.** -/
abbrev spReadout {N : ℕ} (e : SpIdx L ≃ Fin (N + 1)) :
    TickReadout (spDynamics L Q k μ' c e) (Fin (2 + 1)) :=
  towerReadout (Matrix.reindex e e (spH L k μ' c))
    (fun j => Matrix.reindex e e (spGate L Q k j))
    (f := fun j => scaledTrainF (spStrength Q c j))
    (fun j => scaledTrainF_periodic (spStrength Q c j))
    (fun j => contDiff_scaledTrainF (spStrength Q c j)) 2

end Arena

section Shifts

variable {L : ℕ} [NeZero L] {Q k : ℕ} (μ' c : ℝ)

/-- **The carrier's prepared ray**: the three messengers' rays. -/
abbrev spRay (a b d : GenArena (MsgIdx L)) : GenArena (SpIdx L) := prodRay a (prodRay b d)

/-- `A`'s detector pointer: its displacement is that for `A` alone. -/
theorem sp_shift_A (a b d : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (spH_isHermitian L k μ' c) (spGate L Q k 0) z (spRay a b d) t
      = freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) z a t :=
  freeShift_kronecker_one (famMsgH_isHermitian L k)
    (compositeH_isHermitian (anyMsgH_isHermitian μ')
      (real_smul_isHermitian (famMsgH_isHermitian L k) c)) (famDetProj L Q k) z a _ t

/-- `B`'s detector pointer: its displacement is that for `B` alone. -/
theorem sp_shift_B (a b d : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (spH_isHermitian L k μ' c) (spGate L Q k 1) z (spRay a b d) t
      = freeShift (anyMsgH_isHermitian (L := L) μ') (famDetProj L Q k) z b t :=
  (freeShift_one_kronecker (famMsgH_isHermitian L k)
    (compositeH_isHermitian (anyMsgH_isHermitian μ')
      (real_smul_isHermitian (famMsgH_isHermitian L k) c))
    (famDetProj L Q k ⊗ₖ (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ)) z a (prodRay b d) t).trans
    (freeShift_kronecker_one (anyMsgH_isHermitian μ')
      (real_smul_isHermitian (famMsgH_isHermitian L k) c) (famDetProj L Q k) z b d t)

/-- ★★ **`C`'s detector pointer, with the strength `c g`: at `t` it is displaced as `A`'s
pointer would be at `c t`.** -/
theorem sp_shift_C {c : ℝ} (hc : c ≠ 0) (a b d : GenArena (MsgIdx L)) (g t : ℝ) :
    freeShift (spH_isHermitian L k μ' c) (spGate L Q k 2) (-(c * g)) (spRay a b d) t
      = freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) (-g) d (c * t) := by
  have h1 := freeShift_one_kronecker (famMsgH_isHermitian L k)
    (compositeH_isHermitian (anyMsgH_isHermitian μ')
      (real_smul_isHermitian (famMsgH_isHermitian L k) c))
    ((1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ famDetProj L Q k) (-(c * g)) a (prodRay b d) t
  have h2 := freeShift_one_kronecker (anyMsgH_isHermitian (L := L) μ')
    (real_smul_isHermitian (famMsgH_isHermitian L k) c) (famDetProj L Q k) (-(c * g)) b d t
  have h3 := freeShift_real_smul (famMsgH_isHermitian L k) (famDetProj L Q k) (-g) d hc t
  rw [mul_neg] at h3
  exact h1.trans (h2.trans h3)

end Shifts

/-! ### Three species in one arena -/

section Main

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **Messengers of three species in one arena.** One carrier: the family's messenger
`A`, a messenger `B` of the same hop and any rest energy `μ'`, a messenger `C` with hop and
rest energy multiplied by `c`, `2 ≤ c ≤ 12`; no term between them; three detector pointers on
the detector's sites at `24576 Q k`; one energy. Write `t₀ = (6144 Q k − Q)(1 − 1/(1000 k))`
and `t₁ = 6144 Q k + (384/2875) Q + (192/14375) Q`. For every confined preparation `v` of
`B`, the starts with the carrier's ray turned by a unitary within `1/(10⁹ k)` of the identity
from the prepared ray (`A` and `C` in the family's packet, `B` in `v`) and every pointer
within `1/(10¹⁵ k²)` of `(1/12, 0)` have non-zero symplectic volume, and from each of them,
as recorded facts of the one run:

1. `A`'s detector has counted `0` at `t₀` and `1` at `t₁`;
2. `B`'s detector has counted `0` at `t₀`;
3. `C`'s detector has counted `0` at `t₀/c` and `1` at `t₁/c`;

and `t₁/c < t₀`. -/
theorem torus_three_species_one_arena {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (μ' : ℝ) {c : ℝ} (hc2 : 2 ≤ c) (hc12 : c ≤ 12) {N : ℕ}
    (e : SpIdx L ≃ Fin (N + 1)) (v : EuclideanSpace ℂ (MsgIdx L)) (hv : v ≠ 0)
    (hPv : Matrix.toEuclideanLin (famSrcProj L k) v = v) :
    0 < towerVolume N 2 (turnedStartSet e
        (spRay (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
          (Projectivization.mk ℂ v hv)
          (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) 2
        (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)))
      ∧ (∀ z ∈ turnedStartSet e
          (spRay (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
            (Projectivization.mk ℂ v hv)
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) 2
          (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
        z ∈ (spReadout L Q k μ' c e).semantics.event (TickReadout.startFact (0 : Fin (2 + 1))
            ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) 0)
        ∧ z ∈ (spReadout L Q k μ' c e).semantics.event (TickReadout.startFact (0 : Fin (2 + 1))
            (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) 1)
        ∧ z ∈ (spReadout L Q k μ' c e).semantics.event (TickReadout.startFact (1 : Fin (2 + 1))
            ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) 0)
        ∧ z ∈ (spReadout L Q k μ' c e).semantics.event (TickReadout.startFact (2 : Fin (2 + 1))
            ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)) / c) 0)
        ∧ z ∈ (spReadout L Q k μ' c e).semantics.event (TickReadout.startFact (2 : Fin (2 + 1))
            ((6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) / c) 1))
      ∧ (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) / c
          < (6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQ0 := one_Q_pos hk hQ
  have hc0 : (0 : ℝ) < c := by linarith
  have hQle : (Q : ℝ) ≤ Q * k := by nlinarith
  have hl0 : (0 : ℝ) < 1 / (1000 * (k : ℝ)) := by positivity
  have hl1 : 1 / (1000 * (k : ℝ)) ≤ 1 / 1000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hTA0 : 0 ≤ ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) :=
    mul_nonneg (by nlinarith) (by linarith)
  have hTAle : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) ≤ 6144 * (Q : ℝ) * k - Q := by
    have h6 : (0 : ℝ) ≤ 6144 * (Q : ℝ) * k - Q := by nlinarith
    nlinarith [mul_nonneg h6 hl0.le]
  have hTAge : 6100 * ((Q : ℝ) * k) ≤ (6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)) := by
    have h6 : (6143 : ℝ) * (Q * k) ≤ 6144 * (Q : ℝ) * k - Q := by nlinarith
    have h7 : (999 : ℝ) / 1000 ≤ 1 - 1 / (1000 * k) := by linarith
    have h8 : (0 : ℝ) ≤ Q * k := by positivity
    nlinarith [mul_le_mul h6 h7 (by norm_num) (by nlinarith)]
  have hTAP : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
      ≤ 6144 * (Q : ℝ) * k - 1536 / 2225 * Q := by linarith
  have hTCD : 6144 * (Q : ℝ) * k + 384 / 2875 * Q
      ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q := by nlinarith
  have hTD6 : 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q ≤ 6200 * (Q : ℝ) * k := by
    nlinarith
  have hTA6 : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) ≤ 6200 * (Q : ℝ) * k := by
    nlinarith
  have hTD0 : 0 ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q := by nlinarith
  have hTPD : 6144 * (Q : ℝ) * k - 1536 / 2225 * Q
      ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q := by nlinarith
  have hdiv : ∀ {T : ℝ}, 0 ≤ T → T ≤ 6200 * (Q : ℝ) * k → 0 ≤ T / c ∧ T / c ≤ 6200 * (Q : ℝ) * k :=
    fun h0 h1 => ⟨div_nonneg h0 hc0.le,
      (div_le_self h0 (by linarith)).trans h1⟩
  have hmul : ∀ T : ℝ, c * (T / c) = T := fun T => by field_simp
  obtain ⟨hsmall, hbig, hcap⟩ := famDet_shift_aimed (L := L) hk hQ hL
  have hr0 : (0 : ℝ) < 1 / (10 ^ 9 * (k : ℝ)) := by positivity
  have hρ0 : (0 : ℝ) < 1 / (10 ^ 15 * (k : ℝ) ^ 2) := by positivity
  have hpos : ∀ (j : ℕ) (x : GenArena (SpIdx L)), 0 ≤ arenaObs (spGate L Q k j) x := fun j x =>
    arenaObs_proj_nonneg (spGate_isHermitian Q k j) (spGate_mul_self Q k j) x
  refine ⟨towerVolume_turnedStartSet_pos e _ 2 hr0 hρ0, ?_, ?_⟩
  · rintro z ⟨V, hV, θ, hθ, rfl⟩
    have key := fun (j : Fin (2 + 1)) {T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ 6200 * (Q : ℝ) * k) =>
      tower_det_count_open (norm_spGate_le Q k) (spStrength_nonneg Q hc0.le)
        (spStrength_le Q hc0.le hc12) (by norm_num) (spH_isHermitian L k μ' c)
        (spGate_isHermitian Q k) hk hQ e j (hpos j)
        (spRay (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
          (Projectivization.mk ℂ v hv)
          (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)))
        V hV.le θ hθ hT0 hT
    have eA : ∀ T : ℝ, freeShift (spH_isHermitian L k μ' c) (spGate L Q k ((0 : Fin (2 + 1)) : ℕ))
          (-(spStrength Q c ((0 : Fin (2 + 1)) : ℕ))) 
          (spRay (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
            (Projectivization.mk ℂ v hv)
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) T
        = freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ))))
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)) T := fun T =>
      sp_shift_A μ' c _ (Projectivization.mk ℂ v hv) _ _ T
    have eB : ∀ T : ℝ, freeShift (spH_isHermitian L k μ' c) (spGate L Q k ((1 : Fin (2 + 1)) : ℕ))
          (-(spStrength Q c ((1 : Fin (2 + 1)) : ℕ))) 
          (spRay (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
            (Projectivization.mk ℂ v hv)
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) T
        = freeShift (anyMsgH_isHermitian (L := L) μ') (famDetProj L Q k)
            (-(575 / (1152 * (Q : ℝ)))) (Projectivization.mk ℂ v hv) T := fun T =>
      sp_shift_B μ' c (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)) _
        (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)) _ T
    have eC : ∀ T : ℝ, freeShift (spH_isHermitian L k μ' c) (spGate L Q k ((2 : Fin (2 + 1)) : ℕ))
          (-(spStrength Q c ((2 : Fin (2 + 1)) : ℕ))) 
          (spRay (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
            (Projectivization.mk ℂ v hv)
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) (T / c)
        = freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ))))
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)) T := fun T => by
      have h := sp_shift_C (Q := Q) (k := k) μ' hc0.ne'
        (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
        (Projectivization.mk ℂ v hv)
        (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
        (575 / (1152 * (Q : ℝ))) (T / c)
      rw [hmul] at h
      exact h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (TickReadout.mem_event_startFact _ _ _ _ _).2
        ((key 0 hTA0 hTA6).1 ((eA _).le.trans (hsmall _ hTA0 hTAP)))
    · exact (TickReadout.mem_event_startFact _ _ _ _ _).2
        ((key 0 hTD0 hTD6).2 ((hbig _ hTCD).trans (eA _).ge)
          ((eA _).le.trans (hcap _ hTPD le_rfl)))
    · exact (TickReadout.mem_event_startFact _ _ _ _ _).2
        ((key 1 hTA0 hTA6).1
          ((eB _).le.trans (anyDet_shift_confined hk hQ hL μ' hv hPv hTA0 le_rfl)))
    · exact (TickReadout.mem_event_startFact _ _ _ _ _).2
        ((key 2 (hdiv hTA0 hTA6).1 (hdiv hTA0 hTA6).2).1
          ((eC _).le.trans (hsmall _ hTA0 hTAP)))
    · exact (TickReadout.mem_event_startFact _ _ _ _ _).2
        ((key 2 (hdiv hTD0 hTD6).1 (hdiv hTD0 hTD6).2).2 ((hbig _ hTCD).trans (eC _).ge)
          ((eC _).le.trans (hcap _ hTPD le_rfl)))
  · rw [div_lt_iff₀ hc0]
    have h1 : 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q ≤ 6145 * ((Q : ℝ) * k) := by
      nlinarith
    have h2 : 6100 * ((Q : ℝ) * k) * 2 ≤ (6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)) * c :=
      mul_le_mul hTAge hc2 (by norm_num) hTA0
    have h3 : (0 : ℝ) < Q * k := by positivity
    linarith

end Main

end CSD.RecordLayer

end
