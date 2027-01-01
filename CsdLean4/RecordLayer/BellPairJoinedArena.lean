/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.JoinedArenas
public import CsdLean4.RecordLayer.BellOutcomeRecordOnLattice
public import CsdLean4.RecordLayer.UnifiedCausalArrival

/-!
# The Bell pair in one flow with any arena of gated pointers

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), the open item 2 of
`specs/lorentzian-causality-programme.md` §24.4; BACKLOG #449, #447. No new assumption.

**What was there.** `RecordLayer/JoinedArenas.lean` puts two carriers, each with its gated
pointers, in one carrier with no term between them and all the pointers in one flow, and
proves that every pointer moves as in its own arena and every tick count is kept
(`joinRun_pointer_left`, `isTickCount_joinRun_right`). With it #447 joined the metric's
arena and the messenger's (`torus_metric_and_speed_one_arena`: twenty-two clocks and a
messenger, forty-six pointers, one energy). The pair of carriers with the singlet placed at
two sites (`RecordLayer/BellRecordAtTwoSites.lean`) had not been one of the two arenas.

**What is here.** The pair as the first arena, with one pointer gated by the coincidence
projector of a Bell outcome, joined to any second arena.

* ★★ `freeShift_of_commute` — a gate that commutes with the carrier's energy is read at a
  constant rate: the pointer's displacement is `−2 z t ⟨G⟩`;
* `bellGate`, `bellGate_isHermitian`;
* ★★★ `bell_pointer_in_joined_flow` — **in the joined flow the Bell pointer turns at the
  singlet's weight**: for a pair energy that commutes with the gate, the pointer gated by
  the coincidence of the outcome `(s, t)` at the settings `(a, b)` is at every time `t`
  displaced by `2 c t · P_st a b s t`, whatever the second arena;
* ★★★ `tickCount_kept_beside_bell_pair` — **and every tick count of the second arena is a
  tick count of the joined flow**, for every second arena of gated pointers.

## What this establishes

One energy and one flow hold the entangled pair with a pointer that reads a Bell weight,
and beside it any arena of gated pointers of the corpus, with all its counts. The metric's
and the messenger's arenas of #447 are arenas of that kind.

## Exact scope

* **The pair's energy commutes with the gate.** Then the pair does not leave its sites in
  the sense the gate reads; the zero energy is one such, the gate itself another. The
  lattice Dirac energy does not commute with the coincidence projector, and for it the
  pointer's displacement is the integral of the weight along the pair's orbit, which is not
  computed here.
* **The pointer reads a rate**, the weight times the strength. It is not a record of one
  outcome; that is the detector of `RecordLayer/BellOutcomeRecordOnLattice.lean`, which is
  not a gated pointer of this kind and is not joined here.
* **A product ray** of the pair's ray and the second arena's, **on the fibre where every
  profile vanishes**: the pointers do not act back. Nothing is said off that fibre.
* **No term between the pair and the second arena.** Their energies add.
* **The second arena is any arena of gated pointers**; that a particular arena of the
  corpus (the forty-six pointers of `torus_metric_and_speed_one_arena`) is put in as the
  second is not written out.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #447;
`specs/lorentzian-causality-programme.md` (§24.4, §25);
`specs/unified-record-spacetime-plan.md` (UA-18, UD-549, UD-561, UD-562);
`RecordLayer/JoinedArenas.lean` (`joinRun`, `soloRun`, `soloRun_pointer`,
`joinRun_pointer_left`, `isTickCount_joinRun_right`); `RecordLayer/UnifiedPentaRun.lean`
(`freeShift`); `RecordLayer/UnifiedCausalArrival.lean` (`arenaObs_kick_of_commute`);
`RecordLayer/BellRecordAtTwoSites.lean` (`bell_weights_at_two_sites`, `latticeSinglet`);
`RecordLayer/MetricAndSpeedOneArena.lean` (`torus_metric_and_speed_one_arena`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF3 CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### A gate that commutes with the energy -/

section Const

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {H G : Matrix ν ν ℂ}

/-- ★★ **A gate that commutes with the carrier's energy is read at a constant rate.** -/
theorem freeShift_of_commute (hH : H.IsHermitian) (hc : Commute H G) (z : ℝ)
    (p : GenArena ν) (t : ℝ) : freeShift hH G z p t = -2 * z * (t * arenaObs G p) := by
  have h : ∀ u : ℝ, arenaObs G (arenaKick (idxFreeU hH u) p) = arenaObs G p := fun u => by
    refine arenaObs_kick_of_commute ?_ p
    rw [idxFreeU_val]
    exact ((((hc.smul_left (-Complex.I)).smul_left u).exp_left).symm).eq
  simp only [freeShift, h, intervalIntegral.integral_const, smul_eq_mul, sub_zero]

end Const

/-! ### The pair beside any arena -/

section Pair

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **The Bell gate**: the coincidence projector of the outcome `(s, t)` at the settings
`(a, b)`, for every pointer of the pair's arena. -/
def bellGate (xA xB : Q) (s t : Sign) (a b : DetectorSetting) :
    ℕ → Matrix ((Q × Fin 2) × (Q × Fin 2)) ((Q × Fin 2) × (Q × Fin 2)) ℂ :=
  fun _ => atSite xA (spinProj s a) ⊗ₖ atSite xB (spinProj t b)

omit [Fintype Q] in
theorem bellGate_isHermitian (xA xB : Q) (s t : Sign) (a b : DetectorSetting) (j : ℕ) :
    (bellGate xA xB s t a b j).IsHermitian :=
  coincidence_isHermitian xA xB (spinProj_isHermitian s a) (spinProj_isHermitian t b)

variable {ν₂ : Type*} [Fintype ν₂] [DecidableEq ν₂] {N N₂ : ℕ}
  (e : ((Q × Fin 2) × (Q × Fin 2)) × ν₂ ≃ Fin (N + 1)) (e₂ : ν₂ ≃ Fin (N₂ + 1))
  {H₁ : Matrix ((Q × Fin 2) × (Q × Fin 2)) ((Q × Fin 2) × (Q × Fin 2)) ℂ}
  {H₂ : Matrix ν₂ ν₂ ℂ} {G₂ : ℕ → Matrix ν₂ ν₂ ℂ}

/-- ★★★ **In the joined flow the Bell pointer turns at the singlet's weight.** The pair with
the singlet placed at `xA`, `xB`, an energy `H₁` that commutes with the Bell gate, one
pointer of strength `c₁ 0`; beside it any arena `H₂`, `G₂`, `c₂` from any ray `q`. In the one
flow the pair's pointer is displaced at the time `t` by `2 · c₁ 0 · t · P_st a b s t`. -/
theorem bell_pointer_in_joined_flow (xA xB : Q) (s t : Sign) (a b : DetectorSetting)
    (h₁ : H₁.IsHermitian) (hc : Commute H₁ (bellGate xA xB s t a b 0)) (h₂ : H₂.IsHermitian)
    (hG₂ : ∀ j, (G₂ j).IsHermitian) (c₁ c₂ : ℕ → ℝ) (n₂ : ℕ) (q : GenArena ν₂) (u : ℝ) :
    towerPointers N (0 + 1 + n₂)
        (joinRun e H₁ H₂ (bellGate xA xB s t a b) G₂ c₁ c₂ 0 n₂ (latticeSinglet xA xB) q u)
        ⟨0, by omega⟩
      = pshift (2 * c₁ 0 * (u * P_st a b s t))
          ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))) := by
  have : Nonempty ((Q × Fin 2) × (Q × Fin 2)) := ⟨((xA, 0), (xB, 0))⟩
  have hcard : 0 < Fintype.card ((Q × Fin 2) × (Q × Fin 2)) := Fintype.card_pos
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, Fintype.card ((Q × Fin 2) × (Q × Fin 2)) = N₁ + 1 :=
    ⟨Fintype.card ((Q × Fin 2) × (Q × Fin 2)) - 1, by omega⟩
  let e₁ : (Q × Fin 2) × (Q × Fin 2) ≃ Fin (N₁ + 1) :=
    (Fintype.equivFin _).trans (finCongr hN₁)
  have hl := joinRun_pointer_left e e₁ c₁ c₂ 0 n₂ h₁ h₂ (bellGate_isHermitian xA xB s t a b)
    hG₂ (latticeSinglet xA xB) q u (0 : Fin (0 + 1))
  rw [soloRun_pointer e₁ h₁ (bellGate_isHermitian xA xB s t a b) c₁ 0 (latticeSinglet xA xB)
    u (0 : Fin (0 + 1))] at hl
  have hv : freeShift h₁ (bellGate xA xB s t a b ((0 : Fin (0 + 1)) : ℕ)) (-(c₁ 0))
      (latticeSinglet xA xB) u = 2 * c₁ 0 * (u * P_st a b s t) := by
    have h0 : bellGate xA xB s t a b ((0 : Fin (0 + 1)) : ℕ) = bellGate xA xB s t a b 0 := rfl
    rw [h0, freeShift_of_commute h₁ hc, bellGate, bell_weights_at_two_sites]
    ring
  rw [← hv]
  exact hl

/-- ★★★ **Every tick count of the second arena is a tick count of the flow that also holds
the pair.** -/
theorem tickCount_kept_beside_bell_pair (xA xB : Q) (s t : Sign) (a b : DetectorSetting)
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (hG₂ : ∀ j, (G₂ j).IsHermitian)
    (c₁ c₂ : ℕ → ℝ) (n₂ : ℕ) (q : GenArena ν₂) (j : Fin (n₂ + 1)) (T : ℝ) (n : ℕ) :
    IsTickCount {x : Tower N₂ n₂ | towerPointers N₂ n₂ x j ∈ readyArc 2}
        {x : Tower N₂ n₂ | towerPointers N₂ n₂ x j ∈ displayArc}
        (soloRun e₂ H₂ G₂ c₂ n₂ q) T n
      ↔ IsTickCount
        {x : Tower N (0 + 1 + n₂) |
          towerPointers N (0 + 1 + n₂) x ⟨0 + 1 + j, by omega⟩ ∈ readyArc 2}
        {x : Tower N (0 + 1 + n₂) |
          towerPointers N (0 + 1 + n₂) x ⟨0 + 1 + j, by omega⟩ ∈ displayArc}
        (joinRun e H₁ H₂ (bellGate xA xB s t a b) G₂ c₁ c₂ 0 n₂ (latticeSinglet xA xB) q)
        T n :=
  isTickCount_joinRun_right e e₂ c₁ c₂ 0 n₂ h₁ h₂ (bellGate_isHermitian xA xB s t a b) hG₂
    (latticeSinglet xA xB) q j T n

end Pair

end CSD.RecordLayer

end
