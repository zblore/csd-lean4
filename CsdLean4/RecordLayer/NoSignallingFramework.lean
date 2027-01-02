/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# A framework for operational no-signalling: views, protocols, laws, runs

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), task LC2;
BACKLOG #449; `specs/lorentzian-causality-programme.md` §32. No new assumption. Nothing
here is quantum mechanics: the statements are about maps of one state space and the
measures they carry.

`X` is the space of microstates. An observer's **view** `v : X → V` is everything the
observer's devices can read or be moved by: the observer's pointers and retained records,
and whatever of a shared carrier the observer's couplings respond to.

## Maps, pointwise

* `IsRemoteFor v F` — `F` leaves the view where it is: `v (F x) = v x`.
  `isRemoteFor_id`, `IsRemoteFor.comp`, `IsRemoteFor.iterate`;
  ★ `isRemoteFor_adaptive` — a remote map chosen by **any** function of the microstate is
  remote; `isRemoteFor_shared` — remote maps indexed by a shared coordinate that both
  sides read and neither changes.
* `IsLocalFor v D` — `D` moves the view by a rule of the view alone: equal views go to
  equal views. `IsRemoteFor.isLocalFor`, `IsLocalFor.comp`; ★ `isLocalFor_adaptive` — a
  local map chosen by a function **of the view** is local; `isLocalFor_shared`.
* `runProtocol D F n` — `n` stages, each a remote map then a local one.
  ★★★ `adaptive_protocol_view_eq` — **for one sequence of local maps and any two
  sequences of remote maps, the view after every stage is the same point.** So the whole
  accessible history is the same function of the microstate: ★★ `protocol_history_eq`.
* ★★ `abs_reading_runProtocol_sub_le` — remote maps that move a reading a little:
  the errors add along the stages.
* ★★ `not_isLocalFor_of_reads_remote` — **regression**: a map that sets the observer's
  record from a coordinate outside the view is not local (a setting taken from the other
  side's record is communication).

## Laws

* `NoSignalLaw μ h F F'` — the accessible record `h`, read after `F` or after `F'`, has
  one law under `μ`: every accessible event has the same probability.
  `noSignalLaw_of_pointwise`, `NoSignalLaw.measure_preimage_eq`.
* ★★★ `no_signalling_closed_under_composition` — if `G`, `G'` do not signal and the
  earlier maps `F`, `F'` **preserve `μ`**, then `G ∘ F`, `G' ∘ F'` do not signal.
* ★★ `composition_needs_measure_preservation` — **regression**: without that the
  composition signals (two points, an earlier map that is not measure preserving).

## Runs with a new fibre point each

`H` is the full history, `acc : H → HA` the part one observer can read. In a run the
observer's record is `rA x y λ`: `x` the accessible history (the observer's own setting is
a function of it), `y` the other side's choice, which may be any function of the full
history, `λ` the run's fibre point with the law `μ`, independent of the history.

* ★★★ `run_step_no_signalling` — **one run.** If for every accessible history the rule
  does not signal under `μ`, and two laws of the full history have the same accessible
  part, then after the run the accessible history with the new record has the same law,
  for any two strategies of the other side.
* `runLaw` — the law of the full history after `n` runs: the image of the law of the one
  initial microstate (the first history and `n` independent fibre points).
* ★★★ `adaptive_protocol_no_signalling` — **`n` runs**: the accessible history has the
  same law after every run, for any two strategies and any two ways the other side writes
  its own records.
* ★★★ `history_conditioned_no_signalling` — so every event of the accessible history has
  the same probability, and with it every probability conditioned on an accessible event.

## Exact scope

* The pointwise statements need no measure; the law statements need no structure on `X`.
* `run_step_no_signalling` **assumes** that the run's fibre point is independent of the
  history (the product `ρ.prod μ`): UA-28. What fails without it is
  `RecordLayer/RepeatedBellRuns.lean`.
* Measurability of each strategy's record map is a hypothesis.
* Which maps of the corpus are remote or local is `RecordLayer/LocalInterventionsOnArena.lean`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449;
`specs/lorentzian-causality-programme.md` (§9, §32);
`specs/unified-record-spacetime-plan.md` (UD-545, UD-571);
`RecordLayer/PreparationIndependence.lean` (`conditional_fibre_law_no_signalling`);
`RecordLayer/FibrePointKnowledge.lean` (`no_signalling_of_pairs_fibre_point`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure

namespace CSD.RecordLayer

/-! ### Remote and local maps for a view -/

section View

variable {X V : Type*} {v : X → V}

/-- `F` leaves the view where it is. -/
def IsRemoteFor (v : X → V) (F : X → X) : Prop := ∀ x, v (F x) = v x

/-- `D` moves the view by a rule of the view alone. -/
def IsLocalFor (v : X → V) (D : X → X) : Prop := ∀ x x', v x = v x' → v (D x) = v (D x')

theorem isRemoteFor_id : IsRemoteFor v id := fun _ => rfl

theorem IsRemoteFor.comp {F G : X → X} (hF : IsRemoteFor v F) (hG : IsRemoteFor v G) :
    IsRemoteFor v (F ∘ G) := fun x => (hF (G x)).trans (hG x)

theorem IsRemoteFor.iterate {F : X → X} (hF : IsRemoteFor v F) :
    ∀ n : ℕ, IsRemoteFor v F^[n]
  | 0 => isRemoteFor_id
  | n + 1 => by
    rw [Function.iterate_succ]
    exact (hF.iterate n).comp hF

/-- ★ A remote map chosen by any function of the microstate is remote. -/
theorem isRemoteFor_adaptive {C : Type*} (c : X → C) {F : C → X → X}
    (hF : ∀ k, IsRemoteFor v (F k)) : IsRemoteFor v (fun x => F (c x) x) :=
  fun x => hF (c x) x

theorem IsRemoteFor.isLocalFor {F : X → X} (hF : IsRemoteFor v F) : IsLocalFor v F :=
  fun x x' h => by rw [hF x, hF x', h]

theorem IsLocalFor.comp {D E : X → X} (hD : IsLocalFor v D) (hE : IsLocalFor v E) :
    IsLocalFor v (D ∘ E) := fun x x' h => hD _ _ (hE x x' h)

/-- ★ A local map chosen by a function of the view is local. -/
theorem isLocalFor_adaptive {C : Type*} (c : V → C) {D : C → X → X}
    (hD : ∀ k, IsLocalFor v (D k)) : IsLocalFor v (fun x => D (c (v x)) x) :=
  fun x x' h => by
    show v (D (c (v x)) x) = v (D (c (v x')) x')
    rw [h]
    exact hD _ x x' h

/-- Remote maps indexed by a shared coordinate that both sides read. -/
theorem isRemoteFor_shared {Λ : Type*} {F : Λ → X → X} (hF : ∀ l, IsRemoteFor v (F l)) :
    IsRemoteFor (fun p : X × Λ => (v p.1, p.2)) (fun p => (F p.2 p.1, p.2)) :=
  fun p => by
    show (v (F p.2 p.1), p.2) = (v p.1, p.2)
    rw [hF p.2 p.1]

theorem isLocalFor_shared {Λ : Type*} {D : Λ → X → X} (hD : ∀ l, IsLocalFor v (D l)) :
    IsLocalFor (fun p : X × Λ => (v p.1, p.2)) (fun p => (D p.2 p.1, p.2)) :=
  fun p p' h => by
    have h' : (v p.1, p.2) = (v p'.1, p'.2) := h
    have h1 : v p.1 = v p'.1 := (Prod.mk.inj h').1
    have h2 : p.2 = p'.2 := (Prod.mk.inj h').2
    show (v (D p.2 p.1), p.2) = (v (D p'.2 p'.1), p'.2)
    rw [← h2, hD p.2 p.1 p'.1 h1]

/-- `n` stages, each a remote map and then a local one. -/
def runProtocol (D F : ℕ → X → X) : ℕ → X → X
  | 0 => id
  | n + 1 => fun x => D n (F n (runProtocol D F n x))

/-- ★★★ **One sequence of local maps, any two sequences of remote maps: the view after
every stage is the same point.** -/
theorem adaptive_protocol_view_eq {D F F' : ℕ → X → X} (hD : ∀ k, IsLocalFor v (D k))
    (hF : ∀ k, IsRemoteFor v (F k)) (hF' : ∀ k, IsRemoteFor v (F' k)) :
    ∀ (n : ℕ) (x : X), v (runProtocol D F n x) = v (runProtocol D F' n x)
  | 0, _ => rfl
  | n + 1, x => by
    show v (D n (F n (runProtocol D F n x))) = v (D n (F' n (runProtocol D F' n x)))
    refine hD n _ _ ?_
    rw [hF n, hF' n]
    exact adaptive_protocol_view_eq hD hF hF' n x

/-- ★★ **The whole accessible history is the same function of the microstate.** -/
theorem protocol_history_eq {D F F' : ℕ → X → X} (hD : ∀ k, IsLocalFor v (D k))
    (hF : ∀ k, IsRemoteFor v (F k)) (hF' : ∀ k, IsRemoteFor v (F' k)) (x : X) :
    (fun n : ℕ => v (runProtocol D F n x)) = fun n : ℕ => v (runProtocol D F' n x) :=
  funext fun n => adaptive_protocol_view_eq hD hF hF' n x

/-- ★★ **Regression: a setting taken from the other side's record.** On `Bool × Bool` with
the view the first coordinate, the map that copies the second coordinate into the first is
not local. -/
theorem not_isLocalFor_of_reads_remote :
    ¬ IsLocalFor (Prod.fst : Bool × Bool → Bool) (fun p => (p.2, p.2)) := fun h => by
  have := h (true, true) (true, false) rfl
  simp at this

end View

/-! ### Maps that move a reading a little -/

section Within

variable {X : Type*}

/-- ★★ **Errors add along a protocol.** `g i` is the reading pulled back to stage `i`
(`g (i + 1) ∘ U i = g i`). If the remote map of stage `i` moves `g i` by at most `ε i`,
the reading after `n` stages is within `∑ ε i` of the reading with no remote map. -/
theorem abs_reading_runProtocol_sub_le (g : ℕ → X → ℝ) (U W : ℕ → X → X) (ε : ℕ → ℝ)
    (hg : ∀ i x, g (i + 1) (U i x) = g i x) (hW : ∀ i x, |g i (W i x) - g i x| ≤ ε i)
    (x : X) : ∀ n : ℕ, |g n (runProtocol U W n x) - g 0 x| ≤ ∑ i ∈ Finset.range n, ε i
  | 0 => by simp [runProtocol]
  | n + 1 => by
    have ih := abs_reading_runProtocol_sub_le g U W ε hg hW x n
    have h1 : g (n + 1) (runProtocol U W (n + 1) x) = g n (W n (runProtocol U W n x)) :=
      hg n _
    have h2 := hW n (runProtocol U W n x)
    have h3 := abs_sub_le (g n (W n (runProtocol U W n x))) (g n (runProtocol U W n x))
      (g 0 x)
    rw [h1, Finset.sum_range_succ]
    linarith

end Within

/-! ### Laws -/

section Law

variable {X R : Type*} [MeasurableSpace X] [MeasurableSpace R]

/-- The accessible record `h`, read after `F` or after `F'`, has one law under `μ`. -/
def NoSignalLaw (μ : Measure X) (h : X → R) (F F' : X → X) : Prop :=
  μ.map (h ∘ F) = μ.map (h ∘ F')

theorem noSignalLaw_of_pointwise (μ : Measure X) {h : X → R} {F F' : X → X}
    (hp : ∀ x, h (F x) = h (F' x)) : NoSignalLaw μ h F F' := by
  have : h ∘ F = h ∘ F' := funext hp
  rw [NoSignalLaw, this]

/-- Every accessible event has the same probability. -/
theorem NoSignalLaw.measure_preimage_eq {μ : Measure X} {h : X → R} {F F' : X → X}
    (hns : NoSignalLaw μ h F F') (hm : Measurable (h ∘ F)) (hm' : Measurable (h ∘ F'))
    {E : Set R} (hE : MeasurableSet E) : μ ((h ∘ F) ⁻¹' E) = μ ((h ∘ F') ⁻¹' E) := by
  rw [← map_apply hm hE, ← map_apply hm' hE, hns]

/-- ★★★ **No-signalling is closed under composition with earlier maps that preserve the
measure.** -/
theorem no_signalling_closed_under_composition {μ : Measure X} {h : X → R}
    {F F' G G' : X → X} (hF : MeasurePreserving F μ μ) (hF' : MeasurePreserving F' μ μ)
    (hG : NoSignalLaw μ h G G') (hm : Measurable (h ∘ G)) (hm' : Measurable (h ∘ G')) :
    NoSignalLaw μ h (G ∘ F) (G' ∘ F') := by
  unfold NoSignalLaw at hG ⊢
  rw [show h ∘ (G ∘ F) = (h ∘ G) ∘ F from rfl, show h ∘ (G' ∘ F') = (h ∘ G') ∘ F' from rfl,
    ← map_map hm hF.measurable, ← map_map hm' hF'.measurable, hF.map_eq, hF'.map_eq, hG]

/-- ★★ **Regression: without measure preservation the composition signals.** Two points
of unit weight; `id` and the swap do not signal; after an earlier map that sends both
points to one, they do. -/
theorem composition_needs_measure_preservation :
    NoSignalLaw (Measure.dirac true + Measure.dirac false) id id not
      ∧ ¬ NoSignalLaw (Measure.dirac true + Measure.dirac false) id (id ∘ id)
          (not ∘ fun _ => true) := by
  have e : ∀ (f : Bool → Bool) (a : Bool), (Measure.dirac a).map f = Measure.dirac (f a) :=
    fun f a => by
      ext s hs
      rw [map_apply (measurable_of_finite f) hs, dirac_apply' _ hs,
        dirac_apply' _ (measurable_of_finite f hs)]
      rfl
  refine ⟨?_, fun h => ?_⟩
  · unfold NoSignalLaw
    have hid : Measurable (id ∘ id : Bool → Bool) := measurable_id
    have hnot : Measurable (id ∘ not : Bool → Bool) := measurable_of_finite _
    rw [Measure.map_add _ _ hid, Measure.map_add _ _ hnot, e, e, e, e]
    exact add_comm _ _
  · unfold NoSignalLaw at h
    have hid : Measurable (id ∘ (id ∘ id) : Bool → Bool) := measurable_id
    have hc : Measurable (id ∘ (not ∘ fun _ => true) : Bool → Bool) := measurable_of_finite _
    rw [Measure.map_add _ _ hid, Measure.map_add _ _ hc, e, e, e, e] at h
    have h1 := congrArg (fun m : Measure Bool => m {true}) h
    simp at h1

end Law

/-! ### Runs with a new fibre point each -/

section Runs

variable {H HA Λ OA SB : Type*} [MeasurableSpace H] [MeasurableSpace HA] [MeasurableSpace Λ]
  [MeasurableSpace OA]

/-- After one run, the law of the accessible history with the new record is that of the
run with the other side's choice fixed at `y₀`, from the accessible part of the law. -/
theorem run_step_law_eq (μ : Measure Λ) [SFinite μ] {acc : H → HA} (hacc : Measurable acc)
    (rA : HA → SB → Λ → OA) (y₀ : SB)
    (hns : ∀ (x : HA) (y y' : SB) (T : Set OA), MeasurableSet T →
      μ (rA x y ⁻¹' T) = μ (rA x y' ⁻¹' T))
    (hr₀ : Measurable fun p : HA × Λ => rA p.1 y₀ p.2)
    (ρ : Measure H) [SFinite ρ] {t : H → SB}
    (ht : Measurable fun p : H × Λ => rA (acc p.1) (t p.1) p.2) :
    (ρ.prod μ).map (fun p => (acc p.1, rA (acc p.1) (t p.1) p.2))
      = ((ρ.map acc).prod μ).map (fun q : HA × Λ => (q.1, rA q.1 y₀ q.2)) := by
  have hm1 : Measurable fun p : H × Λ => (acc p.1, rA (acc p.1) (t p.1) p.2) :=
    (hacc.comp measurable_fst).prodMk ht
  have hm2 : Measurable fun q : HA × Λ => (q.1, rA q.1 y₀ q.2) := measurable_fst.prodMk hr₀
  have hm3 : Measurable (Prod.map acc (id : Λ → Λ)) := hacc.prodMap measurable_id
  have hprod : (ρ.map acc).prod μ = (ρ.prod μ).map (Prod.map acc id) := by
    conv_lhs => rw [← Measure.map_id (μ := μ)]
    exact map_prod_map ρ μ hacc measurable_id
  ext S hS
  rw [hprod, map_map hm2 hm3, map_apply hm1 hS, map_apply (hm2.comp hm3) hS,
    prod_apply (hm1 hS), prod_apply ((hm2.comp hm3) hS)]
  refine lintegral_congr fun h => ?_
  exact hns (acc h) (t h) y₀ (Prod.mk (acc h) ⁻¹' S) (measurable_prodMk_left hS)

/-- ★★★ **One run.** Two laws of the full history with the same accessible part, a rule
that does not signal under the fibre point's law, any two strategies of the other side:
the accessible history with the new record has the same law. -/
theorem run_step_no_signalling (μ : Measure Λ) [SFinite μ] {acc : H → HA}
    (hacc : Measurable acc) (rA : HA → SB → Λ → OA) (y₀ : SB)
    (hns : ∀ (x : HA) (y y' : SB) (T : Set OA), MeasurableSet T →
      μ (rA x y ⁻¹' T) = μ (rA x y' ⁻¹' T))
    (hr₀ : Measurable fun p : HA × Λ => rA p.1 y₀ p.2)
    {ρ ρ' : Measure H} [SFinite ρ] [SFinite ρ'] (hρ : ρ.map acc = ρ'.map acc) {t t' : H → SB}
    (ht : Measurable fun p : H × Λ => rA (acc p.1) (t p.1) p.2)
    (ht' : Measurable fun p : H × Λ => rA (acc p.1) (t' p.1) p.2) :
    (ρ.prod μ).map (fun p => (acc p.1, rA (acc p.1) (t p.1) p.2))
      = (ρ'.prod μ).map (fun p => (acc p.1, rA (acc p.1) (t' p.1) p.2)) := by
  rw [run_step_law_eq μ hacc rA y₀ hns hr₀ ρ ht, run_step_law_eq μ hacc rA y₀ hns hr₀ ρ' ht',
    hρ]

/-- **The law of the full history after `n` runs**: the image of the law of the first
history and `n` independent fibre points under the runs. -/
def runLaw (μ : Measure Λ) (ρ₀ : Measure H) (step : ℕ → H → Λ → H) : ℕ → Measure H
  | 0 => ρ₀
  | k + 1 => ((runLaw μ ρ₀ step k).prod μ).map (fun p => step k p.1 p.2)

instance runLaw_sfinite (μ : Measure Λ) [SFinite μ] (ρ₀ : Measure H) [SFinite ρ₀]
    (step : ℕ → H → Λ → H) : ∀ k, SFinite (runLaw μ ρ₀ step k)
  | 0 => by unfold runLaw; infer_instance
  | k + 1 => by
    have := runLaw_sfinite μ ρ₀ step k
    unfold runLaw
    infer_instance

/-- ★★★ **`n` runs, adaptive strategies, memory on both sides.** `step` and `step'` are
the full dynamics of a run under two strategies `t`, `t'` of the other side (with whatever
the other side records). Each writes the observer's record into the accessible history by
the same rule `wA`. Then the accessible history has one law after every run. -/
theorem adaptive_protocol_no_signalling (μ : Measure Λ) [SFinite μ] {acc : H → HA}
    (hacc : Measurable acc) (rA : ℕ → HA → SB → Λ → OA) (y₀ : SB)
    (hns : ∀ (k : ℕ) (x : HA) (y y' : SB) (T : Set OA), MeasurableSet T →
      μ (rA k x y ⁻¹' T) = μ (rA k x y' ⁻¹' T))
    (hr₀ : ∀ k, Measurable fun p : HA × Λ => rA k p.1 y₀ p.2)
    (wA : ℕ → HA → OA → HA) (hwA : ∀ k, Measurable fun p : HA × OA => wA k p.1 p.2)
    (ρ₀ : Measure H) [SFinite ρ₀] {t t' : ℕ → H → SB} {step step' : ℕ → H → Λ → H}
    (hstep : ∀ k, Measurable fun p : H × Λ => step k p.1 p.2)
    (hstep' : ∀ k, Measurable fun p : H × Λ => step' k p.1 p.2)
    (hacc_step : ∀ k h l, acc (step k h l) = wA k (acc h) (rA k (acc h) (t k h) l))
    (hacc_step' : ∀ k h l, acc (step' k h l) = wA k (acc h) (rA k (acc h) (t' k h) l))
    (ht : ∀ k, Measurable fun p : H × Λ => rA k (acc p.1) (t k p.1) p.2)
    (ht' : ∀ k, Measurable fun p : H × Λ => rA k (acc p.1) (t' k p.1) p.2) :
    ∀ n : ℕ, (runLaw μ ρ₀ step n).map acc = (runLaw μ ρ₀ step' n).map acc
  | 0 => rfl
  | n + 1 => by
    have ih := adaptive_protocol_no_signalling μ hacc rA y₀ hns hr₀ wA hwA ρ₀ hstep hstep'
      hacc_step hacc_step' ht ht' n
    have key : ∀ (s : ℕ → H → Λ → H) (u : ℕ → H → SB)
        (_ : Measurable fun p : H × Λ => s n p.1 p.2)
        (_ : ∀ h l, acc (s n h l) = wA n (acc h) (rA n (acc h) (u n h) l))
        (_ : Measurable fun p : H × Λ => rA n (acc p.1) (u n p.1) p.2),
        (runLaw μ ρ₀ s (n + 1)).map acc
          = (((runLaw μ ρ₀ s n).prod μ).map
              (fun p => (acc p.1, rA n (acc p.1) (u n p.1) p.2))).map
              (fun q : HA × OA => wA n q.1 q.2) := by
      intro s u hs hsa hu
      have hm : Measurable fun p : H × Λ => (acc p.1, rA n (acc p.1) (u n p.1) p.2) :=
        (hacc.comp measurable_fst).prodMk hu
      rw [runLaw, map_map hacc hs, map_map (hwA n) hm]
      congr 1
      funext p
      exact hsa p.1 p.2
    rw [key step t (hstep n) (hacc_step n) (ht n), key step' t' (hstep' n) (hacc_step' n)
      (ht' n), run_step_no_signalling μ hacc (rA n) y₀ (hns n) (hr₀ n) ih (ht n) (ht' n)]

/-- ★★★ **Every event of the accessible history has the same probability** after `n`
runs, whatever the other side's strategy. -/
theorem history_conditioned_no_signalling (μ : Measure Λ) [SFinite μ] {acc : H → HA}
    (hacc : Measurable acc) (rA : ℕ → HA → SB → Λ → OA) (y₀ : SB)
    (hns : ∀ (k : ℕ) (x : HA) (y y' : SB) (T : Set OA), MeasurableSet T →
      μ (rA k x y ⁻¹' T) = μ (rA k x y' ⁻¹' T))
    (hr₀ : ∀ k, Measurable fun p : HA × Λ => rA k p.1 y₀ p.2)
    (wA : ℕ → HA → OA → HA) (hwA : ∀ k, Measurable fun p : HA × OA => wA k p.1 p.2)
    (ρ₀ : Measure H) [SFinite ρ₀] {t t' : ℕ → H → SB} {step step' : ℕ → H → Λ → H}
    (hstep : ∀ k, Measurable fun p : H × Λ => step k p.1 p.2)
    (hstep' : ∀ k, Measurable fun p : H × Λ => step' k p.1 p.2)
    (hacc_step : ∀ k h l, acc (step k h l) = wA k (acc h) (rA k (acc h) (t k h) l))
    (hacc_step' : ∀ k h l, acc (step' k h l) = wA k (acc h) (rA k (acc h) (t' k h) l))
    (ht : ∀ k, Measurable fun p : H × Λ => rA k (acc p.1) (t k p.1) p.2)
    (ht' : ∀ k, Measurable fun p : H × Λ => rA k (acc p.1) (t' k p.1) p.2) (n : ℕ)
    {E : Set HA} (hE : MeasurableSet E) :
    runLaw μ ρ₀ step n (acc ⁻¹' E) = runLaw μ ρ₀ step' n (acc ⁻¹' E) := by
  rw [← map_apply hacc hE, ← map_apply hacc hE,
    adaptive_protocol_no_signalling μ hacc rA y₀ hns hr₀ wA hwA ρ₀ hstep hstep' hacc_step
      hacc_step' ht ht' n]

end Runs

end CSD.RecordLayer

end
