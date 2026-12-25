/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RotorSignalOpen
public import CsdLean4.RecordLayer.UnifiedRadarStability

/-!
# Every pointer of a carrier-driven cascade at every start, and counts on an open set

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8: open sets of starts for the
released runs, the general bricks. No new assumption. Plan row UD-411 of
`specs/unified-record-spacetime-plan.md`; the route is `specs/future-work.md` §9.6, criterion 7.

The released runs (UD-407, UD-410) are solved on the fibres where the further pointers'
profiles vanish: a set of starts of volume zero. Off those fibres the pointers act back on the
carriers, and the gate between the return carrier and the moving clock does not commute with
the release, so there is no closed form. Two facts hold at every start with no closed form:

* each further pointer keeps its conserved angle, and its moving angle advances at the rate
  `g'(ψ₂) · E`, the profile's slope at that conserved angle times the energy of the pointer's
  observable along the run;
* the flow is continuous in its start, so that rate is continuous in the start and the flow
  time together.

So the starts whose rate stays within `lam` of a reference run's up to a flow time are an open
set, and from each of them the pointer's displacement drifts from the reference's by at most
`lam` per unit time. A gated or away history with margins survives such a drift
(`IsGatedHistory.of_drift`, `IsAwayHistory.of_drift`, #428).

* `carrierEnergy_succ`, `cascadeEnergy_add_smul_carrier`, `cascadeFlow_succ_fibre`;
* ★★★ `cascade_pointer` — **every pointer `j ≥ 1` of a cascade driven by carrier observables,
  from any start: conserved angle kept, moving angle advanced by the slope times the
  accumulated energy of its observable along that run**;
* `rateTube`, `isOpen_rateTube`, `mem_rateTube_self`, `rateTube_drift`;
* `cascRate`, `continuous_cascRate`, `continuous_cascRate_time`, ★★ `cascade_pointer_rate`,
  `pshift_of_nearZero`;
* ★★★ `cascade_gated_open`, ★★★ `cascade_away_open` — **a gated (an away) count from every
  start of an open set**: the pointer near `1/12` and its rate in a tube about the reference
  run's.

## Exact scope

* **Carrier-driven cascades only**: the further pointers' energies are `−2⟨A_j⟩ g(ψ₂)` with
  `A_j` a matrix on the carrier's ray; the base (the carrier and pointer `0`) has any smooth
  energy. A cascade whose drives read earlier pointers' angles (the rotor run) is not covered:
  there a conserved angle is no longer conserved off the fibres.
* **The run from a start of the open set is not described.** Only the pointer's relation to it
  is used. Where the carriers are is not said.
* **The open set is not quantified.** A rate tube is open by the compactness of a flow-time
  interval; no radius is given.
* **Pointer `0` is not covered** by `cascade_pointer`: it belongs to the base.
* The histories, their closing bounds and their margins are hypotheses here.

References: `specs/BACKLOG.md` #447 (RS8), #428; `specs/unified-record-spacetime-plan.md` (§9.6,
UD-402, UD-407, UD-410); `LF4/PointerStep.lean` (`hamiltonianFlow_stepEnergy`,
`hamiltonianFlow_congr`); `LF4/TowerAllCoupled.lean` (`hamiltonianFlow_allCoupled_pointers`,
the same induction on the bare arena); `RecordLayer/RotorCascade.lean` (`cascadeFlow`,
`cascadeReadout`); `RecordLayer/RotorSignalOpen.lean` (`nearZero`, `angleTube`);
`RecordLayer/UnifiedRadarStability.lean` (`IsGatedHistory.of_drift`,
`IsAwayHistory.of_drift`); `RecordLayer/UnifiedRadarSkeleton.lean` (`IsGatedHistory`,
`IsAwayHistory`, `gatedErr`, `awayErr`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer CSD.LF4 Projectivization MeasureTheory Set
open scoped Manifold ContDiff Matrix LinearAlgebra.Projectivization Topology

namespace CSD.RecordLayer

/-! ### Every pointer of a carrier-driven cascade, at every start -/

section Pointers

variable {N : ℕ} {g : ℝ → ℝ} (A : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)

omit A in
/-- A carrier energy does not read the newest torus. -/
theorem carrierEnergy_succ (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (n : ℕ)
    (p : Tower N (n + 1)) :
    carrierEnergy C (n + 1) p = carrierEnergy C n (p : Tower N n × KTorus).1 :=
  rfl

/-- Adding a carrier energy to a carrier-driven cascade's energy is adding it to the base's
energy. -/
theorem cascadeEnergy_add_smul_carrier (E₀ : Tower N 0 → ℝ) (hg : Function.Periodic g 1)
    (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (c : ℝ) : ∀ n,
    cascadeEnergy E₀ (fun j => carrierEnergy (A j) j) hg n + c • carrierEnergy C n
      = cascadeEnergy (E₀ + c • carrierEnergy C 0) (fun j => carrierEnergy (A j) j) hg n
  | 0 => rfl
  | n + 1 => by
    funext p
    show stepEnergy (cascadeEnergy E₀ (fun j => carrierEnergy (A j) j) hg n)
        (carrierEnergy (A n) n) hg p + c * carrierEnergy C (n + 1) p
      = stepEnergy (cascadeEnergy (E₀ + c • carrierEnergy C 0)
        (fun j => carrierEnergy (A j) j) hg n) (carrierEnergy (A n) n) hg p
    rw [← cascadeEnergy_add_smul_carrier E₀ hg C c n]
    have e : carrierEnergy C (n + 1) p = carrierEnergy C n (p : Tower N n × KTorus).1 := rfl
    rw [e]
    simp only [stepEnergy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

variable {A} {E₀ : Tower N 0 → ℝ} (hE₀ : ContMDiff 𝓘(ℝ, TModel N 0) 𝓘(ℝ, ℝ) ∞ E₀)
  (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g)

/-- **One level of a carrier-driven cascade, on every fibre**: the earlier levels run with the
new pointer's profile value times its observable added to the base's energy, and the new
pointer advances by its profile's slope times the accumulated observable along that run. -/
theorem cascadeFlow_succ_fibre (n : ℕ) (s : Tower N n) (ψ : KTorus) (t : ℝ) :
    cascadeFlow hE₀ (fun j => contMDiff_carrierEnergy (A j) j) hg hcg (n + 1) t
        ((s, ψ) : Tower N n × KTorus)
      = ((cascadeFlow (contMDiff_add_const_smul hE₀ (contMDiff_carrierEnergy (A n) 0)
            (hg.lift ψ.2)) (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n t s,
          (ψ.1 + ((hg.deriv_periodic.lift ψ.2 * ∫ u in (0 : ℝ)..t, carrierEnergy (A n) n
              (cascadeFlow (contMDiff_add_const_smul hE₀ (contMDiff_carrierEnergy (A n) 0)
                (hg.lift ψ.2)) (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n u s) : ℝ) :
            AddCircle (1 : ℝ)), ψ.2)) : Tower N n × KTorus) := by
  have h := hamiltonianFlow_stepEnergy (towerForm_isSymplectic N n)
    (contMDiff_cascadeEnergy hE₀ (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n)
    (contMDiff_carrierEnergy (A n) n) hg hcg t s ψ
  rw [hamiltonianFlow_congr (towerForm_isSymplectic N n)
    (cascadeEnergy_add_smul_carrier A E₀ hg (A n) (hg.lift ψ.2) n) _
    (contMDiff_cascadeEnergy (contMDiff_add_const_smul hE₀ (contMDiff_carrierEnergy (A n) 0)
      (hg.lift ψ.2)) (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n)] at h
  exact h

/-- ★★★ **Every pointer of a carrier-driven cascade, at every start.** In a cascade whose
further pointers are driven by observables of the carrier, from any start and on any fibres:
pointer `j ≥ 1` keeps its conserved angle, and its moving angle advances by its profile's slope
at that conserved angle times the accumulated energy of its observable along the run. The run
itself is not described; only this relation between it and the pointer. -/
theorem cascade_pointer : ∀ (n : ℕ) {E₀ : Tower N 0 → ℝ}
    (hE₀ : ContMDiff 𝓘(ℝ, TModel N 0) 𝓘(ℝ, ℝ) ∞ E₀) (z : Tower N n) (j : Fin (n + 1)),
    j ≠ 0 → ∀ t : ℝ,
    towerPointers N n
        (cascadeFlow hE₀ (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n t z) j
      = pshift (hg.deriv_periodic.lift (towerPointers N n z j).2
          * ∫ u in (0 : ℝ)..t, carrierEnergy (A ((j : ℕ) - 1)) n
            (cascadeFlow hE₀ (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n u z))
          (towerPointers N n z j)
  | 0, _, _, _, j, hj, _ => absurd (Fin.fin_one_eq_zero j) hj
  | n + 1, E₀, hE₀, z, j, hj, t => by
    have h := fun u : ℝ => cascadeFlow_succ_fibre (A := A) hE₀ hg hcg n
      (z : Tower N n × KTorus).1 (z : Tower N n × KTorus).2 u
    have hcar : ∀ u : ℝ, towerCarrier N (n + 1)
          (cascadeFlow hE₀ (fun j => contMDiff_carrierEnergy (A j) j) hg hcg (n + 1) u z)
        = towerCarrier N n (cascadeFlow (contMDiff_add_const_smul hE₀
            (contMDiff_carrierEnergy (A n) 0) (hg.lift (z : Tower N n × KTorus).2.2))
            (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n u
            (z : Tower N n × KTorus).1) := fun u =>
      congrArg (fun y : Tower N n × KTorus => towerCarrier N n y.1) (h u)
    have hc : ∀ (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (u : ℝ),
        carrierEnergy C (n + 1)
            (cascadeFlow hE₀ (fun j => contMDiff_carrierEnergy (A j) j) hg hcg (n + 1) u z)
          = carrierEnergy C n (cascadeFlow (contMDiff_add_const_smul hE₀
              (contMDiff_carrierEnergy (A n) 0) (hg.lift (z : Tower N n × KTorus).2.2))
              (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n u
              (z : Tower N n × KTorus).1) := fun C u => by
      show schrodingerHamiltonian C (towerCarrier N (n + 1) _)
        = schrodingerHamiltonian C (towerCarrier N n _)
      rw [hcar u]
    refine Fin.lastCases ?_ (fun i hi => ?_) j hj
    · intro _
      rw [towerPointers_last, towerPointers_last]
      refine (congrArg (fun y : Tower N n × KTorus => y.2) (h t)).trans ?_
      simp only [Fin.val_last, Nat.add_sub_cancel, hc]
      rfl
    · have hi0 : i ≠ 0 := fun h0 => hi (by rw [h0]; rfl)
      rw [towerPointers_castSucc, towerPointers_castSucc]
      refine (congrArg (fun y : Tower N n × KTorus => towerPointers N n y.1 i) (h t)).trans ?_
      show towerPointers N n _ i = _
      rw [cascade_pointer n _ (z : Tower N n × KTorus).1 i hi0 t]
      simp only [Fin.val_castSucc, hc]

end Pointers

/-! ### Rate tubes -/

section Tube

variable {X : Type*} [TopologicalSpace X] {r : X → ℝ → ℝ} {r₀ : ℝ → ℝ}

/-- **The starts whose rate stays within `lam` of a reference rate** up to the flow time `T`. -/
def rateTube (r : X → ℝ → ℝ) (r₀ : ℝ → ℝ) (lam T : ℝ) : Set X :=
  {z | ∀ u ∈ Icc (0 : ℝ) T, |r z u - r₀ u| < lam}

theorem isOpen_rateTube (hr : Continuous fun p : X × ℝ => r p.1 p.2) (hr₀ : Continuous r₀)
    (lam T : ℝ) : IsOpen (rateTube r r₀ lam T) := by
  have hc : Continuous fun p : X × ℝ => |r p.1 p.2 - r₀ p.2| :=
    (hr.sub (hr₀.comp continuous_snd)).abs
  rw [isOpen_iff_eventually]
  intro z hz
  exact isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (y : X) (u : ℝ) => |r y u - r₀ u| < lam)
    fun u hu => ((isOpen_Iio (a := lam)).preimage hc).mem_nhds (hz u hu)

omit [TopologicalSpace X] in
theorem mem_rateTube_self (z : X) {lam : ℝ} (hlam : 0 < lam) (T : ℝ) :
    z ∈ rateTube r (r z) lam T := fun u _ => by
  rw [sub_self, abs_zero]
  exact hlam

omit [TopologicalSpace X] in
/-- **From a start of a rate tube the accumulated rate drifts from the reference's by at most
`lam` per unit time.** -/
theorem rateTube_drift {lam T : ℝ} {z : X} (hz : z ∈ rateTube r r₀ lam T)
    (hrz : Continuous (r z)) (hr₀ : Continuous r₀) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) :
    |((∫ u in (0 : ℝ)..t, r z u) - ∫ u in (0 : ℝ)..t, r₀ u)
        - ((∫ u in (0 : ℝ)..s, r z u) - ∫ u in (0 : ℝ)..s, r₀ u)| ≤ lam * (t - s) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun u => r z u - r₀ u) volume a b := fun a b =>
    (hrz.sub hr₀).intervalIntegrable _ _
  have e : ((∫ u in (0 : ℝ)..t, r z u) - ∫ u in (0 : ℝ)..t, r₀ u)
        - ((∫ u in (0 : ℝ)..s, r z u) - ∫ u in (0 : ℝ)..s, r₀ u)
      = ∫ u in s..t, (r z u - r₀ u) := by
    rw [← intervalIntegral.integral_sub (hrz.intervalIntegrable _ _)
      (hr₀.intervalIntegrable _ _), ← intervalIntegral.integral_sub
      (hrz.intervalIntegrable _ _) (hr₀.intervalIntegrable _ _),
      intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s)]
  rw [e]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := lam)
    (f := fun u => r z u - r₀ u) (fun u hu => by
      rw [Set.uIoc_of_le hst] at hu
      rw [Real.norm_eq_abs]
      exact (hz u ⟨hs.trans hu.1.le, hu.2.trans ht⟩).le)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at h
  exact h

end Tube

/-! ### Counts from every start of an open set -/

section Open

variable {N : ℕ} {g : ℝ → ℝ} {A : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
  {E₀ : Tower N 0 → ℝ} (hE₀ : ContMDiff 𝓘(ℝ, TModel N 0) 𝓘(ℝ, ℝ) ∞ E₀)
  (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g) (n : ℕ)

/-- **The rate of a pointer's moving angle** at the flow time `u` of the run from `z`: its
profile's slope at its conserved angle times the energy of its observable. -/
def cascRate (j : Fin (n + 1)) (z : Tower N n) (u : ℝ) : ℝ :=
  hg.deriv_periodic.lift (towerPointers N n z j).2 * carrierEnergy (A ((j : ℕ) - 1)) n
    (cascadeFlow hE₀ (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n u z)

theorem continuous_cascRate (j : Fin (n + 1)) :
    Continuous fun p : Tower N n × ℝ => cascRate (A := A) hE₀ hg hcg n j p.1 p.2 := by
  have hfl : Continuous fun p : ℝ × Tower N n =>
      cascadeFlow hE₀ (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n p.1 p.2 :=
    (cascadeReadout hE₀ (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n).continuous_flow
  have h1 : Continuous fun p : Tower N n × ℝ =>
      hg.deriv_periodic.lift (towerPointers N n p.1 j).2 :=
    (continuous_periodicLift _ (hcg.continuous_deriv (by simp))).comp
      (continuous_snd.comp ((continuous_towerPointers N n j).comp continuous_fst))
  exact h1.mul (((contMDiff_carrierEnergy (A ((j : ℕ) - 1)) n).continuous).comp
    (hfl.comp (continuous_snd.prodMk continuous_fst)))

theorem continuous_cascRate_time (j : Fin (n + 1)) (z : Tower N n) :
    Continuous (cascRate (A := A) hE₀ hg hcg n j z) :=
  (continuous_cascRate hE₀ hg hcg n j).comp (continuous_const.prodMk continuous_id)

/-- ★★ **A pointer's moving angle is its start plus its accumulated rate**, at every start. -/
theorem cascade_pointer_rate (j : Fin (n + 1)) (hj : j ≠ 0) (z : Tower N n) (t : ℝ) :
    towerPointers N n
        (cascadeFlow hE₀ (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n t z) j
      = pshift (∫ u in (0 : ℝ)..t, cascRate (A := A) hE₀ hg hcg n j z u)
          (towerPointers N n z j) := by
  rw [cascade_pointer hg hcg n hE₀ z j hj t]
  unfold cascRate
  rw [intervalIntegral.integral_const_mul]

/-- The pointer of a start within `η₀` of `1/12`, as a shift of the start `1/12`. -/
theorem pshift_of_nearZero {q : KTorus} {η₀ : ℝ}
    (h : q.1 - (((1 / 12 : ℝ)) : AddCircle (1 : ℝ)) ∈ nearZero η₀) :
    ∃ η : ℝ, |η| < η₀ ∧ ∀ a : ℝ,
      pshift a q = pshift (η + a) ((((1 / 12 : ℝ)) : AddCircle (1 : ℝ)), q.2) := by
  obtain ⟨η, hη, hηq⟩ := h
  refine ⟨η, abs_lt.2 hη, fun a => ?_⟩
  have hq : q.1 = (((1 / 12 : ℝ)) : AddCircle (1 : ℝ)) + ((η : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hηq]
    abel
  refine Prod.ext ?_ rfl
  show q.1 + ((a : ℝ) : AddCircle (1 : ℝ))
    = (((1 / 12 : ℝ)) : AddCircle (1 : ℝ)) + (((η + a : ℝ)) : AddCircle (1 : ℝ))
  rw [hq, AddCircle.coe_add]
  abel

/-- ★★★ **A gated count from every start of an open set.** Let pointer `j ≥ 1` of a
carrier-driven cascade have, along the run from `z₀`, an accumulated rate `D` that is a gated
history and moves by at most `c₀` while its gate is closed. From every start `z` whose pointer
`j` is within `η₀` of `1/12` and whose rate stays within `lam` of `z₀`'s up to `t_c`, with
`δ + η₀ + lam t_c < 1/12` and `c₀ + lam (t_c − t_b) ≤ 1/6`: at every flow time of
`[t_b, t_c]` pointer `j` of the run from `z` has a tick count within `gatedErr (v + lam)` of
`R t_a`. No closed form of the run from `z` is used. -/
theorem cascade_gated_open (j : Fin (n + 1)) (hj : j ≠ 0) (z₀ : Tower N n)
    {D : ℝ → ℝ} {R δ v ta tb tc c₀ lam η₀ : ℝ}
    (hD : ∀ t, D t = ∫ u in (0 : ℝ)..t, cascRate (A := A) hE₀ hg hcg n j z₀ u)
    (h : IsGatedHistory D R δ v ta tb tc)
    (hcl : ∀ s t, tb ≤ s → s ≤ t → t ≤ tc → |D t - D s| ≤ c₀) (hlam : 0 ≤ lam)
    (hδ : δ + η₀ + lam * tc < 1 / 12) (hc : c₀ + lam * (tc - tb) ≤ 1 / 6) {z : Tower N n}
    (hz1 : (towerPointers N n z j).1 - (((1 / 12 : ℝ)) : AddCircle (1 : ℝ)) ∈ nearZero η₀)
    (hz2 : z ∈ rateTube (cascRate (A := A) hE₀ hg hcg n j)
      (cascRate (A := A) hE₀ hg hcg n j z₀) lam tc) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N' : ℕ, IsTickCount {x : Tower N n | towerPointers N n x j ∈ readyArc 2}
          {x : Tower N n | towerPointers N n x j ∈ displayArc}
          (fun s => cascadeFlow hE₀ (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n s z)
          t N'
        ∧ |(N' : ℝ) * (2 * Real.pi) - R * ta| ≤ gatedErr (v + lam) ta tb := by
  obtain ⟨η, hη, hq⟩ := pshift_of_nearZero hz1
  have H := h.of_drift (D' := fun t => η + ∫ u in (0 : ℝ)..t,
      cascRate (A := A) hE₀ hg hcg n j z u) hcl hlam
    (fun s t hs hst ht => by
      rw [hD t, hD s]
      have d := rateTube_drift hz2 (continuous_cascRate_time hE₀ hg hcg n j z)
        (continuous_cascRate_time hE₀ hg hcg n j z₀) hs hst ht
      have e : (η + ∫ u in (0 : ℝ)..t, cascRate (A := A) hE₀ hg hcg n j z u)
            - (∫ u in (0 : ℝ)..t, cascRate (A := A) hE₀ hg hcg n j z₀ u)
            - ((η + ∫ u in (0 : ℝ)..s, cascRate (A := A) hE₀ hg hcg n j z u)
              - ∫ u in (0 : ℝ)..s, cascRate (A := A) hE₀ hg hcg n j z₀ u)
          = ((∫ u in (0 : ℝ)..t, cascRate (A := A) hE₀ hg hcg n j z u)
              - ∫ u in (0 : ℝ)..t, cascRate (A := A) hE₀ hg hcg n j z₀ u)
            - ((∫ u in (0 : ℝ)..s, cascRate (A := A) hE₀ hg hcg n j z u)
              - ∫ u in (0 : ℝ)..s, cascRate (A := A) hE₀ hg hcg n j z₀ u) := by ring
      rw [e]
      exact d)
    (by
      rw [hD 0, intervalIntegral.integral_same, intervalIntegral.integral_same, add_zero,
        sub_zero]
      exact hη.le) hδ hc
  have hrep : rep (((1 / 12 : ℝ) : CircleFibre)) = 1 / 12 :=
    rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  exact H.exists_count (X := Tower N n) (π := fun x => towerPointers N n x j)
    (γ := fun s => cascadeFlow hE₀ (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n s z)
    (q := ((((1 / 12 : ℝ)) : AddCircle (1 : ℝ)), (towerPointers N n z j).2)) hrep
    (fun t _ _ => by
      show towerPointers N n _ j = _
      rw [cascade_pointer_rate hE₀ hg hcg n j hj z t, hq])

/-- ★★★ **An away count from every start of an open set.** The same for a pointer whose
accumulated rate along the run from `z₀` is an away history that moves by at most `c₁` while
its gate is closed again. -/
theorem cascade_away_open (j : Fin (n + 1)) (hj : j ≠ 0) (z₀ : Tower N n)
    {D : ℝ → ℝ} {R c v η₁ η₂ ta tb t3 t4 t5 c₁ lam ρ₀ : ℝ}
    (hD : ∀ t, D t = ∫ u in (0 : ℝ)..t, cascRate (A := A) hE₀ hg hcg n j z₀ u)
    (h : IsAwayHistory D R c v η₁ η₂ ta tb t3 t4 t5)
    (hcl : ∀ a b, t4 ≤ a → a ≤ b → b ≤ t5 → |D b - D a| ≤ c₁) (hlam : 0 ≤ lam)
    (hη₁ : η₁ + ρ₀ + lam * t5 < 1 / 12) (hη₂ : η₂ + ρ₀ + lam * t5 < 1 / 12)
    (hband : (-1 / 6 + (η₂ + ρ₀ + lam * t5) < 1 / 12 - c
        ∧ 1 / 12 - c ≤ 1 / 6 - (η₂ + ρ₀ + lam * t5))
      ∨ (-1 / 2 + (η₂ + ρ₀ + lam * t5) < 1 / 12 - c
        ∧ 1 / 12 - c < -1 / 6 - (η₂ + ρ₀ + lam * t5)))
    (hc : c₁ + lam * (t5 - t4) ≤ 1 / 6) {z : Tower N n}
    (hz1 : (towerPointers N n z j).1 - (((1 / 12 : ℝ)) : AddCircle (1 : ℝ)) ∈ nearZero ρ₀)
    (hz2 : z ∈ rateTube (cascRate (A := A) hE₀ hg hcg n j)
      (cascRate (A := A) hE₀ hg hcg n j z₀) lam t5) :
    ∀ t, t4 ≤ t → t ≤ t5 →
      ∃ N' : ℕ, IsTickCount {x : Tower N n | towerPointers N n x j ∈ readyArc 2}
          {x : Tower N n | towerPointers N n x j ∈ displayArc}
          (fun s => cascadeFlow hE₀ (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n s z)
          t N'
        ∧ |(N' : ℝ) * (2 * Real.pi) - R * (t3 - tb)| ≤ awayErr (v + lam) ta tb t3 t4 := by
  obtain ⟨η, hη, hq⟩ := pshift_of_nearZero hz1
  have H := h.of_drift (D' := fun t => η + ∫ u in (0 : ℝ)..t,
      cascRate (A := A) hE₀ hg hcg n j z u) hcl hlam
    (fun s t hs hst ht => by
      rw [hD t, hD s]
      have d := rateTube_drift hz2 (continuous_cascRate_time hE₀ hg hcg n j z)
        (continuous_cascRate_time hE₀ hg hcg n j z₀) hs hst ht
      have e : (η + ∫ u in (0 : ℝ)..t, cascRate (A := A) hE₀ hg hcg n j z u)
            - (∫ u in (0 : ℝ)..t, cascRate (A := A) hE₀ hg hcg n j z₀ u)
            - ((η + ∫ u in (0 : ℝ)..s, cascRate (A := A) hE₀ hg hcg n j z u)
              - ∫ u in (0 : ℝ)..s, cascRate (A := A) hE₀ hg hcg n j z₀ u)
          = ((∫ u in (0 : ℝ)..t, cascRate (A := A) hE₀ hg hcg n j z u)
              - ∫ u in (0 : ℝ)..t, cascRate (A := A) hE₀ hg hcg n j z₀ u)
            - ((∫ u in (0 : ℝ)..s, cascRate (A := A) hE₀ hg hcg n j z u)
              - ∫ u in (0 : ℝ)..s, cascRate (A := A) hE₀ hg hcg n j z₀ u) := by ring
      rw [e]
      exact d)
    (by
      rw [hD 0, intervalIntegral.integral_same, intervalIntegral.integral_same, add_zero,
        sub_zero]
      exact hη.le) hη₁ hη₂ hband hc
  have hrep : rep (((1 / 12 : ℝ) : CircleFibre)) = 1 / 12 :=
    rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  exact H.exists_count (X := Tower N n) (π := fun x => towerPointers N n x j)
    (γ := fun s => cascadeFlow hE₀ (fun j => contMDiff_carrierEnergy (A j) j) hg hcg n s z)
    (q := ((((1 / 12 : ℝ)) : AddCircle (1 : ℝ)), (towerPointers N n z j).2)) hrep
    (fun t _ _ => by
      show towerPointers N n _ j = _
      rw [cascade_pointer_rate hE₀ hg hcg n j hj z t, hq])

end Open

end CSD.RecordLayer

end
