/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedRecordHistoryBridge
public import CsdLean4.RecordLayer.HamiltonianBinaryMeasurement

/-!
# One interface for physical records: measurement, clock and communication records

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447 (RS1 of the programme "From physical
records to emergent spacetime"; nodes N1, N2 and N5 of
`specs/operational-spacetime-architecture.md`). No new assumption.

## What the audit found

The corpus has three families of record definitions, and one family that uses none of them.

1. **The SigmaLayer's record semantics** (`RecordSignature`, `RecordedFact`, `RecordSemantics`,
   `RecordHistory`, `compatibleSet`): facts as measurable sets of states.
2. **Tick readouts** (`TickReadout`, `IsTickCount`): the wall run, the released return and the
   torus arrivals. A `TickReadout` gives a `RecordSemantics` (`TickReadout.semantics`).
3. **Single writes** (`IsRecordWrite`, `ActualOccurrence`): one value written and held for a
   window, with its own two-time evolution and no `RecordSemantics`.
4. **The measurement constructions of BACKLOG #445** (`binaryFlow`, the towers, the chains) state
   their records as sets of pointer angles and use none of 1 to 3.

Families 2 and 4 share the mathematics: a flow of a `ConstraintDynamics`, and a fact that is the
preimage under the flow of a set of states. That is the interface here.

## The interface

* `RecordApparatus D R` — for each context and outcome a measurable set of states (the
  **distinguishable record predicate**), disjoint for different outcomes. The **state** and the
  **interaction** are those of `D`: its space, its measure and its one flow.
* `semantics` — its `RecordSemantics`: the fact `⟨c, v, t⟩` is the set of starts that the flow
  carries at `t` into the region of `(c, v)`;
* `Realised`, ★ `realised_iff` (**accessibility**: a fact is a condition on the state at its
  time), `realised_flow` (a fact of the trajectory), `Realised.unique`;
* ★★ `measure_event` — **the volume of the starts that realise a fact is the volume of its
  region, at every time** (the flow preserves the measure);
* `Formed` (**creation**), `PersistsOn` (**a persistence interval**), `PersistsOn.unique`;
* `RealisedHistory`, `realisedHistory_iff` — a record history of one trajectory;
* `OperationalEvent` — **an operational event**: a fact formed on the trajectory, with a control
  start on which it is not realised (the distinguishable consequence);
* `Requires` (a **physical dependency**: on a preparation set, a later fact is realised only if
  an earlier one is), `ReadBy` (**observability by another apparatus**: on a preparation set,
  another context's fact is realised exactly when this one is), with `ReadBy.requires`,
  `Requires.trans`.

## The maps into it

* `TickReadout.toApparatus`, `TickReadout.toApparatus_semantics` — **every tick readout is a
  record apparatus with the same semantics**, so the wall run, the released return and the torus
  arrivals are in the interface with nothing re-proved;
* ★★ `WallRadarRecords.realisedHistory` — **the spacetime instance**: the five counts of a radar
  run are a realised history of the wall run's apparatus, with the Lorentz statement about them;
* `binaryDynamics`, `binaryApparatus` — **the measurement instance**: the smooth binary detector
  of BACKLOG #445, with the outcome regions `Yes = (3L, 4L]`, `No = (2L, 3L]`;
* ★★ `binary_realised_yes_iff`, ★★ `binary_formed`, ★★ `volume_binary_realised_yes`,
  ★★ `binary_operationalEvent` — its outcome is formed between the times `0` and `L` from every
  ready pointer; `Yes` is realised exactly when `θ₁ > L (1 − ⟨P⟩)`; the ready pointers that
  realise `Yes` have volume `⟨P⟩` times the ready volume; and when `0 < ⟨P⟩ < 1` the outcome is an
  operational event.

## Exact scope

* **The structure is inhabited by empty regions**; an instance says nothing by itself. The
  content is in the theorems about the two instances, which are the existing ones read through
  the interface.
* **Single writes (family 3) are not mapped.** An `ActualOccurrence` carries its own evolution
  and is not tied to a `ConstraintDynamics`; mapping it needs its evolution to be a flow.
* **`Requires` and `ReadBy` are definitions with general lemmas only.** No instance of a record
  that controls a later interaction, or of one apparatus reading another's record, is given
  here: the controlled step (UA-20) and the released return (UA-22) are on arenas whose
  statements are not yet put in this form.
* **The two instances are on two arenas**, the binary detector's `ℂℙᴺ × T²` and the walled chain's
  five-pointer arena. One interface is not one arena. What stands between them is the list of
  `specs/operational-spacetime-architecture.md` §2.
* **No weight is derived.** `volume_binary_realised_yes` is `volume_binaryYes`, whose fraction is
  `⟨P⟩` by the calibration UA-24.

References: `specs/BACKLOG.md` #447, #445, #440, #437;
`specs/operational-spacetime-architecture.md`;
`specs/unified-record-spacetime-plan.md` (UA-18, UA-20, UA-22, UA-24, UO-25);
`SigmaLayer/RecordedFact.lean` (`RecordSemantics`, `compatibleSet`, `mem_compatibleSet`);
`RecordLayer/UnifiedRecordHistoryBridge.lean` (`TickReadout`, `WallRadarRecords`,
`csd_radar_record_history`); `RecordLayer/HamiltonianBinaryMeasurement.lean` (`binaryFlow`,
`volume_binaryYes`, `binaryFlow_mem_yes_iff`); `RecordLayer/RecordOccurrence.lean`
(`ActualOccurrence`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer MeasureTheory Set Projectivization
open scoped ContDiff Manifold

namespace CSD.RecordLayer

universe u v w

/-! ### The interface -/

section Interface

variable {X : Type w} [MeasurableSpace X]

/-- **A record apparatus on a dynamics**: for each context and outcome the set of states that
display that outcome, measurable, and disjoint for different outcomes of one context.

It is inhabited by empty regions: an instance says nothing by itself. -/
structure RecordApparatus (D : ConstraintDynamics X) (R : RecordSignature.{u, v}) where
  /-- The states that display outcome `v` of context `c`. -/
  region : (c : R.Context) → R.Outcome c → Set X
  measurableSet_region : ∀ c v, MeasurableSet (region c v)
  exclusive : ∀ (c : R.Context) (a b : R.Outcome c) (x : X),
    x ∈ region c a → x ∈ region c b → a = b

namespace RecordApparatus

variable {D : ConstraintDynamics X} {R : RecordSignature.{u, v}} (A : RecordApparatus D R)

/-- **The record semantics of an apparatus**: the fact `⟨c, v, t⟩` is the set of starts that the
flow carries at `t` into the region of `(c, v)`. -/
def semantics : RecordSemantics X R where
  event r := D.flow r.time ⁻¹' A.region r.context r.outcome
  measurable_event _ := D.measurable_flow _ (A.measurableSet_region _ _)
  exclusive c a b _ _ ha hb := A.exclusive c a b _ ha hb

/-- **A fact is realised on the trajectory of `x`.** -/
def Realised (x : X) (r : RecordedFact R) : Prop := x ∈ A.semantics.event r

/-- ★ **Accessibility**: a fact is a condition on the state at its time. -/
theorem realised_iff (x : X) (c : R.Context) (v : R.Outcome c) (t : ℝ) :
    A.Realised x ⟨c, v, t⟩ ↔ D.flow t x ∈ A.region c v := Iff.rfl

/-- A fact of a later point of the trajectory is the fact of the start at the later time. -/
theorem realised_flow (x : X) (c : R.Context) (v : R.Outcome c) (s t : ℝ) :
    A.Realised (D.flow s x) ⟨c, v, t⟩ ↔ A.Realised x ⟨c, v, t + s⟩ := by
  rw [realised_iff, realised_iff, D.flow_add]

/-- One trajectory realises at most one outcome of a context at a time. -/
theorem Realised.unique {x : X} {c : R.Context} {a b : R.Outcome c} {t : ℝ}
    (ha : A.Realised x ⟨c, a, t⟩) (hb : A.Realised x ⟨c, b, t⟩) : a = b :=
  A.exclusive c a b _ ha hb

/-- ★★ **The volume of the starts that realise a fact is the volume of its region, at every
time.** -/
theorem measure_event (r : RecordedFact R) :
    (D.muL : Measure X) (A.semantics.event r)
      = (D.muL : Measure X) (A.region r.context r.outcome) :=
  (D.flow_preserves r.time).measure_preimage (A.measurableSet_region _ _).nullMeasurableSet

/-- **Creation**: the fact is not realised at `t₀` and is realised at the later time `t₁`. -/
def Formed (x : X) (c : R.Context) (v : R.Outcome c) (t₀ t₁ : ℝ) : Prop :=
  t₀ < t₁ ∧ ¬ A.Realised x ⟨c, v, t₀⟩ ∧ A.Realised x ⟨c, v, t₁⟩

/-- **A persistence interval**: the fact is realised at every time of `I`. -/
def PersistsOn (x : X) (c : R.Context) (v : R.Outcome c) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, A.Realised x ⟨c, v, t⟩

variable {A} in
/-- While an outcome persists no other outcome of its context is realised. -/
theorem PersistsOn.unique {x : X} {c : R.Context} {v b : R.Outcome c} {I : Set ℝ}
    (h : A.PersistsOn x c v I) {t : ℝ} (ht : t ∈ I) (hb : A.Realised x ⟨c, b, t⟩) : b = v :=
  Realised.unique A hb (h t ht)

variable {A} in
/-- An outcome is not formed from a time at which it already persists. -/
theorem PersistsOn.not_formed {x : X} {c : R.Context} {v : R.Outcome c} {I : Set ℝ}
    (h : A.PersistsOn x c v I) {t₀ t₁ : ℝ} (ht : t₀ ∈ I) : ¬ A.Formed x c v t₀ t₁ :=
  fun hf => hf.2.1 (h t₀ ht)

/-- **A record history realised on the trajectory of `x`.** -/
def RealisedHistory (x : X) (H : RecordHistory R) : Prop := x ∈ compatibleSet A.semantics H

/-- A history is realised exactly when each of its facts is. -/
theorem realisedHistory_iff (x : X) (H : RecordHistory R) :
    A.RealisedHistory x H ↔ ∀ r ∈ H, A.Realised x r :=
  mem_compatibleSet A.semantics H x

/-- **An operational event** on the trajectory of `x`: a fact formed between two times, with a
control start on which the fact is not realised at the later time. -/
structure OperationalEvent (x : X) where
  /-- The context of the record. -/
  context : R.Context
  /-- The recorded outcome. -/
  outcome : R.Outcome context
  /-- A time before the record. -/
  before : ℝ
  /-- A time at which the record stands. -/
  after : ℝ
  /-- The record is formed between them on the trajectory of `x`. -/
  formed : A.Formed x context outcome before after
  /-- A control start. -/
  control : X
  /-- On the control the fact is not realised. -/
  control_not : ¬ A.Realised control ⟨context, outcome, after⟩

/-- The fact of an operational event. -/
def OperationalEvent.fact {x : X} (E : A.OperationalEvent x) : RecordedFact R :=
  ⟨E.context, E.outcome, E.after⟩

theorem OperationalEvent.realised {x : X} (E : A.OperationalEvent x) : A.Realised x E.fact :=
  E.formed.2.2

/-- The start and the control of an operational event are different states. -/
theorem OperationalEvent.control_ne {x : X} (E : A.OperationalEvent x) : E.control ≠ x :=
  fun h => E.control_not (by rw [h]; exact E.realised)

/-- **A physical dependency on a preparation set**: from every start of `S`, the fact `r₂` is
realised only if `r₁` is. -/
def Requires (S : Set X) (r₂ r₁ : RecordedFact R) : Prop :=
  ∀ x ∈ S, A.Realised x r₂ → A.Realised x r₁

/-- **Read by another apparatus on a preparation set**: from every start of `S`, the fact `r'`
is realised exactly when `r` is. -/
def ReadBy (S : Set X) (r r' : RecordedFact R) : Prop :=
  ∀ x ∈ S, (A.Realised x r ↔ A.Realised x r')

variable {A} in
theorem Requires.trans {S : Set X} {r₁ r₂ r₃ : RecordedFact R} (h₃₂ : A.Requires S r₃ r₂)
    (h₂₁ : A.Requires S r₂ r₁) : A.Requires S r₃ r₁ := fun x hx h => h₂₁ x hx (h₃₂ x hx h)

variable {A} in
/-- A reading requires the record it reads. -/
theorem ReadBy.requires {S : Set X} {r r' : RecordedFact R} (h : A.ReadBy S r r') :
    A.Requires S r' r := fun x hx h' => (h x hx).2 h'

end RecordApparatus

end Interface

/-! ### Tick readouts are record apparatus -/

section Ticks

variable {X : Type w} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {D : ConstraintDynamics X} {ι : Type u}

/-- **Every tick readout is a record apparatus**: the region of "pointer `i` counted `N` over
the window `W`" is the set of states whose last `W` of flow time holds `N` ticks. -/
def TickReadout.toApparatus (A : TickReadout D ι) : RecordApparatus D (tickSignature ι) where
  region c N := A.windowEvent c.1 c.2 N
  measurableSet_region c N := A.measurableSet_windowEvent c.1 c.2 N
  exclusive _ _ _ _ ha hb := IsTickCount.unique ha hb

/-- Its semantics is the tick readout's. -/
theorem TickReadout.toApparatus_semantics (A : TickReadout D ι) :
    A.toApparatus.semantics = A.semantics := rfl

end Ticks

/-! ### The spacetime instance: the radar run of the walled chain -/

section Wall

open CSD.LF4 CSD.CV

set_option synthInstance.maxSize 4096 in
/-- ★★ **The radar run's five counts are a realised history of one record apparatus, and they
satisfy the Lorentz statement.** From `WallRadarRecords` (which `csd_radar_record_history` gives
along the radar family): for every labelling, base point and reading times in the five windows
there are five counts whose facts are a realised history of the wall run's apparatus on the
trajectory of the run's start, with the two boost comparisons, the bound on the rest observer's
time and the comparison of intervals. -/
theorem WallRadarRecords.realisedHistory {n N M : ℕ} {μ Δ w gA gB : ℝ}
    {p : GenArena (ZMod (M + 1) × Fin 2)}
    {qa qb : GenArena ((ZMod (M + 1) × Fin 2) × Fin 2)} {θ ψ χ ξ ζ : KTorus}
    {R₀ v tb t3 t4 t5 tbM tcM tbR tcR E₁ E₂ T₀ B : ℝ}
    (h : WallRadarRecords n N M μ Δ w gA gB p qa qb θ ψ χ ξ ζ R₀ v tb t3 t4 t5 tbM tcM tbR tcR
      E₁ E₂ T₀ B) (D : ℕ)
    (e : (ZMod (M + 1) × Fin 2) × (((ZMod (M + 1) × Fin 2) × Fin 2)
      × ((ZMod (M + 1) × Fin 2) × Fin 2)) ≃ Fin (D + 1)) (p₀ : CPN (D + 1))
    {se sr sμ sρ sm : ℝ} (hse1 : tb ≤ se) (hse2 : se ≤ t3) (hsr1 : t4 ≤ sr) (hsr2 : sr ≤ t5)
    (hsμ1 : tbM ≤ sμ) (hsμ2 : sμ ≤ tcM) (hsρ1 : tbR ≤ sρ) (hsρ2 : sρ ≤ tcR)
    (hsm1 : tbM ≤ sm) (hsm2 : sm ≤ tcM) :
    ∃ Ne Nr Nμ Nρ Nm : ℕ,
      (wallReadout n N M μ Δ w gA gB e p₀).toApparatus.RealisedHistory
          (radarStart e p qa qb θ ψ χ ξ ζ) (radarHistory se sr sμ sρ sm Ne Nr Nμ Nρ Nm)
      ∧ |(lorentzBoost 1 (-v) (restEvent R₀ Nρ Nm)).1 - (movingEvent R₀ Ne Nr Nμ).1| ≤ E₁
      ∧ |(lorentzBoost 1 (-v) (restEvent R₀ Nρ Nm)).2 - (movingEvent R₀ Ne Nr Nμ).2| ≤ E₂
      ∧ |(restEvent R₀ Nρ Nm).1 - T₀| ≤ B
      ∧ |radarInterval (movingEvent R₀ Ne Nr Nμ) - radarInterval (restEvent R₀ Nρ Nm)|
          ≤ E₁ * (2 * ((|T₀| + B) / Real.sqrt (1 - v ^ 2)) + E₁)
            + E₂ * (2 * ((|T₀| + B) / Real.sqrt (1 - v ^ 2)) + E₂) := by
  obtain ⟨Ne, Nr, Nμ, Nρ, Nm, hx, -, i1, i2, i3, i4⟩ :=
    h D e p₀ se hse1 hse2 sr hsr1 hsr2 sμ hsμ1 hsμ2 sρ hsρ1 hsρ2 sm hsm1 hsm2
  exact ⟨Ne, Nr, Nμ, Nρ, Nm, hx, i1, i2, i3, i4⟩

end Wall

/-! ### The measurement instance: the smooth binary detector -/

section Binary

open CSD.LF4

variable {N : ℕ} {f : ℝ → ℝ} (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)

/-- **The binary detector as a `ConstraintDynamics`**: the Hamiltonian flow of
`(2 + ⟨P⟩) f(θ₂)` on `ℂℙᴺ × T²` with the arena's Liouville volume. -/
def binaryDynamics (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) :
    ConstraintDynamics (KSigma (N + 1)) where
  muL := ⟨arenaVolume N, inferInstance⟩
  flow := binaryFlow P hf hc
  measurable_flow t := ((arenaForm_isSymplectic N).continuous_hamiltonianFlow _ t).measurable
  flow_zero x :=
    integralFlow_zero ((arenaForm_isSymplectic N).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_coupledEnergy 0 (binaryB P) hf hc)) x
  flow_add s t x :=
    integralFlow_add ((arenaForm_isSymplectic N).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_coupledEnergy 0 (binaryB P) hf hc)) s t x
  flow_preserves t :=
    ⟨((arenaForm_isSymplectic N).continuous_hamiltonianFlow _ t).measurable,
      arenaVolume_map_binaryFlow hf hc t⟩

/-- The signature of a binary detector: one context, two outcomes. -/
def binarySignature : RecordSignature := ⟨Unit, fun _ => Bool⟩

/-- The pointer window of an outcome: `Yes = (3L, 4L]`, `No = (2L, 3L]`. -/
def binaryWindow (L : ℝ) (b : Bool) : Set ℝ :=
  if b then Ioc (3 * L) (4 * L) else Ioc (2 * L) (3 * L)

/-- **The binary detector's record apparatus**: the states whose pointer angle `θ₁` is in the
window of the outcome. -/
def binaryApparatus (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (L : ℝ) :
    RecordApparatus (binaryDynamics P hf hc) binarySignature where
  region _ b := {x | rep x.2.1 ∈ binaryWindow L b}
  measurableSet_region _ b := by
    have hm : Measurable fun x : KSigma (N + 1) => rep x.2.1 :=
      measurable_rep.comp (measurable_fst.comp measurable_snd)
    cases b
    · exact hm measurableSet_Ioc
    · exact hm measurableSet_Ioc
  exclusive _ a b x ha hb := by
    cases a <;> cases b <;> first | rfl | skip
    · exact absurd ⟨ha, hb⟩ (binaryFlow_not_no_and_yes (L := L) _)
    · exact absurd ⟨hb, ha⟩ (binaryFlow_not_no_and_yes (L := L) _)

variable {P} (hP : P.IsHermitian) (hPP : P * P = P) (hf : Function.Periodic f 1)
  (hc : ContDiff ℝ ∞ f)
  (hramp : ∀ φ : AddCircle (1 : ℝ), rep φ ∈ Ioc (0 : ℝ) (1 / 32) → hf.deriv_periodic.lift φ = 1)
  {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4)

include hP hPP hramp hL0 hL

/-- ★★ **`Yes` is realised at the time `L` exactly when `θ₁ > L (1 − ⟨P⟩)`**, from a ready
pointer. -/
theorem binary_realised_yes_iff (x : CPN (N + 1)) {q : KTorus} (hq : q ∈ binaryReady L) :
    (binaryApparatus P hf hc L).Realised (x, q) ⟨(), true, L⟩
      ↔ L * (1 - expectation P x) < rep q.1 :=
  binaryFlow_mem_yes_iff hP hPP hf hc hramp hL0 hL x hq

/-- ★★ **The outcome is formed between the times `0` and `L`**, from every ready pointer. -/
theorem binary_formed (x : CPN (N + 1)) {q : KTorus} (hq : q ∈ binaryReady L) :
    ∃ b : Bool, (binaryApparatus P hf hc L).Formed (x, q) () b 0 L := by
  have h0 : ∀ b : Bool, ¬ (binaryApparatus P hf hc L).Realised (x, q) ⟨(), b, 0⟩ := by
    intro b hb
    have hb' : rep ((binaryDynamics P hf hc).flow 0 (x, q)).2.1 ∈ binaryWindow L b := hb
    rw [(binaryDynamics P hf hc).flow_zero] at hb'
    have h1 := hq.1.2
    cases b
    · have h2 : 2 * L < rep q.1 := hb'.1
      linarith
    · have h2 : 3 * L < rep q.1 := hb'.1
      linarith
  rcases binaryFlow_mem_no_or_yes hP hPP hf hc hramp hL0 hL x hq with h | h
  · exact ⟨false, hL0, h0 false, h⟩
  · exact ⟨true, hL0, h0 true, h⟩

/-- ★★ **The ready pointers that realise `Yes` have volume `⟨P⟩` times the ready volume.** The
statement of `volume_binaryYes` in the record semantics. -/
theorem volume_binary_realised_yes (x : CPN (N + 1)) :
    volume {q : KTorus | q ∈ binaryReady L
        ∧ (binaryApparatus P hf hc L).Realised (x, q) ⟨(), true, L⟩}
      = ENNReal.ofReal (expectation P x) * volume (binaryReady L) :=
  volume_binaryYes hP hPP hf hc hramp hL0 hL x

/-- ★★ **The outcome of the binary detector is an operational event** when `0 < ⟨P⟩ < 1`: there
is a ready pointer from which `Yes` is formed between `0` and `L`, and a ready pointer, with the
same carrier, from which `Yes` is not realised. -/
theorem binary_operationalEvent (x : CPN (N + 1)) (h0 : 0 < expectation P x)
    (h1 : expectation P x < 1) :
    ∃ q ∈ binaryReady L, ∃ E : (binaryApparatus P hf hc L).OperationalEvent (x, q),
      E.fact = ⟨(), true, L⟩ ∧ ∃ q' ∈ binaryReady L, E.control = (x, q') := by
  have hLm : L ∈ Ioc (0 : ℝ) 1 := ⟨hL0, by linarith⟩
  have h32 : (1 / 32 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ha0 : 0 < L * (1 - expectation P x) := mul_pos hL0 (by linarith)
  have haL : L * (1 - expectation P x) < L := by nlinarith
  have ham : L * (1 - expectation P x) ∈ Ioc (0 : ℝ) 1 := ⟨ha0, by linarith⟩
  let q : KTorus := (((L : ℝ) : CircleFibre), ((1 / 32 : ℝ) : CircleFibre))
  let q' : KTorus := (((L * (1 - expectation P x) : ℝ) : CircleFibre),
    ((1 / 32 : ℝ) : CircleFibre))
  have hq : q ∈ binaryReady L :=
    ⟨by rw [show rep q.1 = L from rep_coe_of_mem_Ioc hLm]; exact ⟨hL0, le_rfl⟩,
      by rw [show rep q.2 = 1 / 32 from rep_coe_of_mem_Ioc h32]; exact ⟨by norm_num, le_rfl⟩⟩
  have hq' : q' ∈ binaryReady L :=
    ⟨by rw [show rep q'.1 = L * (1 - expectation P x) from rep_coe_of_mem_Ioc ham]
        exact ⟨ha0, haL.le⟩,
      by rw [show rep q'.2 = 1 / 32 from rep_coe_of_mem_Ioc h32]; exact ⟨by norm_num, le_rfl⟩⟩
  have hyes : (binaryApparatus P hf hc L).Realised (x, q) ⟨(), true, L⟩ := by
    rw [binary_realised_yes_iff hP hPP hf hc hramp hL0 hL x hq,
      show rep q.1 = L from rep_coe_of_mem_Ioc hLm]
    exact haL
  have hno : ¬ (binaryApparatus P hf hc L).Realised (x, q') ⟨(), true, L⟩ := by
    rw [binary_realised_yes_iff hP hPP hf hc hramp hL0 hL x hq',
      show rep q'.1 = L * (1 - expectation P x) from rep_coe_of_mem_Ioc ham]
    exact lt_irrefl _
  have hnot0 : ¬ (binaryApparatus P hf hc L).Realised (x, q) ⟨(), true, 0⟩ := by
    intro hb
    have hb0 : rep ((binaryDynamics P hf hc).flow 0 (x, q)).2.1 ∈ binaryWindow L true := hb
    rw [(binaryDynamics P hf hc).flow_zero] at hb0
    have hb' : 3 * L < rep q.1 := hb0.1
    rw [show rep q.1 = L from rep_coe_of_mem_Ioc hLm] at hb'
    linarith
  exact ⟨q, hq, ⟨(), true, 0, L, ⟨hL0, hnot0, hyes⟩, (x, q'), hno⟩, rfl, q', hq', rfl⟩

end Binary

end CSD.RecordLayer
