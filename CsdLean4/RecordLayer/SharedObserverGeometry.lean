/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordCoordinateReconstruction
public import CsdLean4.RecordLayer.UnifiedRadarGeometry

/-!
# Two observers reconstruct one geometry from their records

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8 ("Operational reconstruction of
coordinates"), tasks 9, 11, 13, 14 and 15 in `1 + 1`, the acceptance criterion at the level of
records, and criteria 3 to 6 of §9.6 at that level; obligations UO-27, UO-28 and UO-30. No
assumption of the plan is used in the theorems about records; the last section reads the wall
run of #423 (UA-4, UA-7, UA-8, UA-12, UA-18).

Two observers hold logs over their own labels. They share no label, no velocity, no unit and no
place of any event. The one hypothesis on the pair is `LogsRelated`: the logs are logs of the
same events, each count rescaled and shifted (`nullMap`), with scales, shifts and matching that
neither observer is given. `latent_logsRelated` shows that this holds for two inertial
observers of latent events.

* `fitOut`, `fitIn`, `diffRecord`;
* ★★★ `shared_geometry_from_records` — **from the two logs alone**:
  1. which label of one names the event of which label of the other (the ranks agree);
  2. the two scales, fitted from the records of two events, are the scales;
  3. the velocity read from them is below the signal's speed;
  4. **the other observer's two counts of every event are the predicted ones**, so each event
     after the first two is two tests of the one transformation;
  5. with the counts started at the first event and the ticks compared, **the second
     observer's chart of every event is the boost of the first observer's chart** by the
     velocity read;
  6. the interval between the first event and any other is the same for both, in compared
     ticks;
* ★★ `LogsRelated.rescale`, ★ `relVelocity_div`, ★ `tickRatio_div` — **the freedoms** (task 11):
  an observer may start its counts anywhere and use any tick; the velocity read does not
  change and the tick ratio changes by the factor of the ticks. With
  `LogsRelated.params_unique` and `LogsRelated.matching_unique` these and the synchronisation
  of `RadarRecord.chartEps` are the whole freedom;
* ★★★ `latent_logsRelated`, ★★★ `latent_shared_geometry` — **the comparison** (task 15): for
  an observer at rest with tick `τ` and an observer of velocity `v` with tick `τ'`, whose labels
  are permuted and whose counts start at any event, the velocity read is `v` and the tick ratio
  read is `τ/τ'`. The latent coordinates, the velocity and the ticks occur in these two
  theorems only;
* ★ `restEvent_eq_chart`, ★ `movingEvent_eq_chart` — the wall run's coordinates of the relay
  event are radar charts of records made of its tick counts, in the unit `2π/R₀`.

## How this stands against §9.6

* **3 (coordinates are functions of the counts; unit, offsets and velocity read or derived):**
  met here at the level of records. The velocity and the tick ratio are read; the shifts are
  free and are fitted.
* **4 (which readings belong to which event is a function of the counts):** met here at the
  level of records, for events with different outgoing counts.
* **5 (more events than fix the transformation, one transformation on all):** met here at the
  level of records: two events fix it, every further event tests it. For two groups of
  observers of the corpus's arenas it is met with two events (`torus_two_groups_family`).
* **6 (the lattice's coordinates only in a comparison):** met here; they occur in
  `latentRecord` and the `latent_` theorems only.
* **1, 2, 7 (one arena and flow with tick counts; events as encounters with launched carriers
  and both controls; errors tending to zero along an instantiated family):** not met by this
  module, which has no arena. The wall run meets 1 and, for one event, 7
  (`csd_operational_lorentz_from_records`); its one event is the relay, read in
  `movingEvent_eq_chart`. `RecordLayer/TwoClockRun.lean` meets 1, 5 and 7 together for two
  clocks at one place with no relative motion (`two_clock_run`, `two_clock_run_scaled`). A run
  with three or more events read by two observers **in relative motion**, the events being
  encounters with their controls, is not in the corpus, so **the seven are not met jointly**.
  What an arena must supply for that is exactly the hypothesis of `abs_predictCount_sub_le`:
  counts within stated errors of counts related by one `nullMap`.

## Exact scope

* **`1 + 1`.** `2 + 1` and `3 + 1` are in `RecordLayer/RecordSpaceChart.lean`, with the
  direction of the return read off the observer's own detectors.
* **`LogsRelated` is a hypothesis**, proved for latent inertial observers. It is not proved for
  the records of an arena beyond the one event of the wall run.
* **The signal's speed is the unit.** Which signal is at the limiting speed is tested from
  records in `RecordLayer/RecordSignalSpeed.lean` (`medium_tickRatio_eq_iff`).

References: `specs/BACKLOG.md` #447 (RS8), #443, #423; `specs/unified-record-spacetime-plan.md`
(UO-27, UO-28, UO-29, UO-30, UO-31, §9.6); `RecordLayer/InternalObserver.lean`;
`RecordLayer/RecordEventIdentity.lean` (`LogsRelated.apply_eq_iff`);
`RecordLayer/RecordCoordinateReconstruction.lean` (`LogsRelated.fit_and_predict`,
`chart_eq_lorentzBoost`, `latent_null_related`, `abs_predictCount_sub_le`);
`RecordLayer/UnifiedRadarGeometry.lean` (`restEvent`, `movingEvent`,
`csd_operational_lorentz_from_records`); `RecordLayer/UnifiedSharedGeometry.lean`
(`sharedChart_iff`, the same count of equations with a common origin);
`RecordLayer/ReceptionChart.lean`; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-- The scale of the outgoing count, fitted from the records of two events. -/
def fitOut {ι ι' : Type*} (L : ObserverLog ι) (L' : ObserverLog ι') (i₁ i₂ : ι) (j₁ j₂ : ι') : ℝ :=
  fitScale (L i₁).null.1 (L i₂).null.1 (L' j₁).null.1 (L' j₂).null.1

/-- The scale of the incoming count, fitted from the records of two events. -/
def fitIn {ι ι' : Type*} (L : ObserverLog ι) (L' : ObserverLog ι') (i₁ i₂ : ι) (j₁ j₂ : ι') : ℝ :=
  fitScale (L i₁).null.2 (L i₂).null.2 (L' j₁).null.2 (L' j₂).null.2

/-- The record `s` with the counts started at the event of the record `r`. -/
def diffRecord (r s : RadarRecord) : RadarRecord :=
  ⟨s.null.1 - r.null.1, s.null.2 - r.null.2, true⟩

theorem diffRecord_null (r s : RadarRecord) :
    (diffRecord r s).null = (s.null.1 - r.null.1, s.null.2 - r.null.2) := rfl

/-- ★★★ **Two observers reconstruct one geometry from their records.** -/
theorem shared_geometry_from_records {ι ι' : Type*} [Fintype ι] [Fintype ι'] {a b c d : ℝ}
    {L : ObserverLog ι} {L' : ObserverLog ι'} {σ : ι ≃ ι'} (h : LogsRelated a b c d L L' σ)
    (ha : 0 < a) (hb : 0 < b) (hinj : Function.Injective fun i => (L i).null.1) {i₁ i₂ : ι}
    {j₁ j₂ : ι'} (hj₁ : emitRank L' j₁ = emitRank L i₁) (hj₂ : emitRank L' j₂ = emitRank L i₂)
    (hne : i₁ ≠ i₂) (hW : (L i₁).null.2 ≠ (L i₂).null.2) :
    (∀ i j, σ i = j ↔ emitRank L' j = emitRank L i)
      ∧ fitOut L L' i₁ i₂ j₁ j₂ = a ∧ fitIn L L' i₁ i₂ j₁ j₂ = b
      ∧ |relVelocity (fitOut L L' i₁ i₂ j₁ j₂) (fitIn L L' i₁ i₂ j₁ j₂)| < 1
      ∧ (∀ i j, emitRank L' j = emitRank L i →
        (L' j).null
          = (predictCount (L i₁).null.1 (L i₂).null.1 (L' j₁).null.1 (L' j₂).null.1 (L i).null.1,
            predictCount (L i₁).null.2 (L i₂).null.2 (L' j₁).null.2 (L' j₂).null.2
              (L i).null.2))
      ∧ (∀ i j, emitRank L' j = emitRank L i →
        ((diffRecord (L' j₁) (L' j)).time
              / tickRatio (fitOut L L' i₁ i₂ j₁ j₂) (fitIn L L' i₁ i₂ j₁ j₂),
            (diffRecord (L' j₁) (L' j)).place
              / tickRatio (fitOut L L' i₁ i₂ j₁ j₂) (fitIn L L' i₁ i₂ j₁ j₂))
          = lorentzBoost 1 (relVelocity (fitOut L L' i₁ i₂ j₁ j₂) (fitIn L L' i₁ i₂ j₁ j₂))
              (diffRecord (L i₁) (L i)).chart)
      ∧ ∀ i j, emitRank L' j = emitRank L i →
        ((L' j).null.1 - (L' j₁).null.1) * ((L' j).null.2 - (L' j₁).null.2)
          = tickRatio (fitOut L L' i₁ i₂ j₁ j₂) (fitIn L L' i₁ i₂ j₁ j₂) ^ 2
            * (((L i).null.1 - (L i₁).null.1) * ((L i).null.2 - (L i₁).null.2)) := by
  have hid := fun i j => h.apply_eq_iff ha hinj i j
  have e₁ : σ i₁ = j₁ := (hid i₁ j₁).2 hj₁
  have e₂ : σ i₂ = j₂ := (hid i₂ j₂).2 hj₂
  have hU : (L i₁).null.1 ≠ (L i₂).null.1 := fun e => hne (hinj e)
  obtain ⟨fa, fb, fp⟩ := h.fit_and_predict hU hW
  rw [e₁, e₂] at fa fb fp
  have hfa : fitOut L L' i₁ i₂ j₁ j₂ = a := fa
  have hfb : fitIn L L' i₁ i₂ j₁ j₂ = b := fb
  refine ⟨hid, hfa, hfb, ?_, fun i j hr => ?_, fun i j hr => ?_, fun i j hr => ?_⟩
  · rw [hfa, hfb]
    exact abs_relVelocity_lt_one ha hb
  · rw [← (hid i j).2 hr]
    exact fp i
  · rw [hfa, hfb]
    refine chart_eq_lorentzBoost ha hb ?_
    rw [diffRecord_null, diffRecord_null, ← (hid i j).2 hr, ← e₁, h i, h i₁]
    simp only [nullMap]
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  · rw [hfa, hfb, tickRatio_sq ha hb, ← (hid i j).2 hr, ← e₁]
    exact interval_related (h i₁) (h i)

/-! ### The freedoms -/

/-- ★★ **An observer may start its counts anywhere and use any tick.** If the first observer's
counts are replaced by `lam · count + μ`, the logs stay related, with the scales divided by
`lam`. -/
theorem LogsRelated.rescale {ι ι' : Type*} {a b c d lam μ : ℝ} {L M : ObserverLog ι}
    {L' : ObserverLog ι'} {σ : ι ≃ ι'} (h : LogsRelated a b c d L L' σ) (hlam : lam ≠ 0)
    (hM : ∀ i, (M i).null = (lam * (L i).null.1 + μ, lam * (L i).null.2 + μ)) :
    LogsRelated (a / lam) (b / lam) (c - a / lam * μ) (d - b / lam * μ) M L' σ := fun i => by
  rw [h i, hM i]
  simp only [nullMap]
  refine Prod.ext ?_ ?_ <;> simp <;> field_simp <;> ring

/-- ★ The velocity read does not depend on the tick. -/
theorem relVelocity_div (a b : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    relVelocity (a / lam) (b / lam) = relVelocity a b := by
  unfold relVelocity
  rw [← sub_div, ← add_div, div_div_div_cancel_right₀ hlam]

/-- ★ The tick ratio read changes by the factor of the ticks. -/
theorem tickRatio_div (a b : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    tickRatio (a / lam) (b / lam) = tickRatio a b / lam := by
  unfold tickRatio
  rw [div_mul_div_comm, Real.sqrt_div' _ (mul_pos hlam hlam).le, Real.sqrt_mul_self hlam.le]

/-! ### The comparison: two inertial observers of latent events -/

/-- ★★★ **Two inertial observers' logs are related.** The first is at rest with tick `τ`; the
second has velocity `v`, tick `τ'`, counts that start at the latent event `o`, and its own
labels, permuted by `σ`. -/
theorem latent_logsRelated {ι ι' : Type*} {v τ τ' : ℝ} (hv : |v| < 1) (hτ : τ ≠ 0)
    (o : ℝ × ℝ) (p : ι → ℝ × ℝ) (σ : ι ≃ ι') :
    LogsRelated (latentScaleOut v τ τ') (latentScaleIn v τ τ')
      (-((1 + v) / Real.sqrt (1 - v ^ 2 / 1 ^ 2) * ((o.1 - o.2) / τ')))
      (-((1 - v) / Real.sqrt (1 - v ^ 2 / 1 ^ 2) * ((o.1 + o.2) / τ')))
      (fun i => latentRecord τ (p i))
      (fun j => latentRecord τ' (lorentzBoost 1 v (p (σ.symm j) - o))) σ := fun i => by
  show (latentRecord τ' (lorentzBoost 1 v (p (σ.symm (σ i)) - o))).null = _
  rw [Equiv.symm_apply_apply]
  exact latent_null_related hv hτ o (p i)

/-- ★★★ **The comparison**: for those two observers, the velocity read from the records of two
events is `v` and the tick ratio read is `τ/τ'`. -/
theorem latent_shared_geometry {ι ι' : Type*} [Fintype ι] [Fintype ι'] {v τ τ' : ℝ}
    (hv : |v| < 1) (hτ : 0 < τ) (hτ' : 0 < τ') (o : ℝ × ℝ) (p : ι → ℝ × ℝ) (σ : ι ≃ ι')
    (hinj : Function.Injective fun i => (latentRecord τ (p i)).null.1) {i₁ i₂ : ι} {j₁ j₂ : ι'}
    (hj₁ : emitRank (fun j => latentRecord τ' (lorentzBoost 1 v (p (σ.symm j) - o))) j₁
      = emitRank (fun i => latentRecord τ (p i)) i₁)
    (hj₂ : emitRank (fun j => latentRecord τ' (lorentzBoost 1 v (p (σ.symm j) - o))) j₂
      = emitRank (fun i => latentRecord τ (p i)) i₂)
    (hne : i₁ ≠ i₂)
    (hW : (latentRecord τ (p i₁)).null.2 ≠ (latentRecord τ (p i₂)).null.2) :
    σ i₁ = j₁ ∧ σ i₂ = j₂
      ∧ relVelocity
          (fitOut (fun i => latentRecord τ (p i))
            (fun j => latentRecord τ' (lorentzBoost 1 v (p (σ.symm j) - o))) i₁ i₂ j₁ j₂)
          (fitIn (fun i => latentRecord τ (p i))
            (fun j => latentRecord τ' (lorentzBoost 1 v (p (σ.symm j) - o))) i₁ i₂ j₁ j₂) = v
      ∧ tickRatio
          (fitOut (fun i => latentRecord τ (p i))
            (fun j => latentRecord τ' (lorentzBoost 1 v (p (σ.symm j) - o))) i₁ i₂ j₁ j₂)
          (fitIn (fun i => latentRecord τ (p i))
            (fun j => latentRecord τ' (lorentzBoost 1 v (p (σ.symm j) - o))) i₁ i₂ j₁ j₂)
        = τ / τ' := by
  have hs := sqrt_one_sub_pos (c := 1) (v := v) (by simpa using hv)
  have hr : 0 < τ / τ' := div_pos hτ hτ'
  have hv' := abs_lt.1 hv
  have ha : 0 < latentScaleOut v τ τ' :=
    mul_pos (div_pos (by linarith) hs) hr
  have hb : 0 < latentScaleIn v τ τ' :=
    mul_pos (div_pos (by linarith) hs) hr
  have hrel := latent_logsRelated (τ' := τ') hv hτ.ne' o p σ
  obtain ⟨hid, hfa, hfb, -⟩ := shared_geometry_from_records hrel ha hb hinj hj₁ hj₂ hne hW
  obtain ⟨e1, e2⟩ := latent_velocity_and_ticks hv hτ hτ'
  exact ⟨(hid i₁ j₁).2 hj₁, (hid i₂ j₂).2 hj₂, by rw [hfa, hfb]; exact e1,
    by rw [hfa, hfb]; exact e2⟩

/-! ### The wall run's coordinates are charts of records of its counts -/

/-- ★ The rest observer's coordinates of the relay event are the radar chart, in the unit
`2π/R₀`, of the record with both counts `N_ρ − N_m`. -/
theorem restEvent_eq_chart (R₀ : ℝ) (Nρ Nm : ℕ) :
    restEvent R₀ Nρ Nm
      = (2 * Real.pi / R₀) • (⟨(Nρ : ℝ) - Nm, (Nρ : ℝ) - Nm, true⟩ : RadarRecord).chart := by
  unfold restEvent RadarRecord.chart RadarRecord.time RadarRecord.place RadarRecord.null
  refine Prod.ext ?_ (by simp)
  simp
  ring

/-- ★ The moving observer's coordinates of the relay event are the radar chart, in the unit
`2π/R₀`, of the record with the counts `N_e − N_μ` and `N_e + N_r − N_μ`, received at the
backward detector. -/
theorem movingEvent_eq_chart (R₀ : ℝ) (Ne Nr Nμ : ℕ) :
    movingEvent R₀ Ne Nr Nμ
      = (2 * Real.pi / R₀)
        • (⟨(Ne : ℝ) - Nμ, (Ne : ℝ) + Nr - Nμ, false⟩ : RadarRecord).chart := by
  unfold movingEvent RadarRecord.chart RadarRecord.time RadarRecord.place RadarRecord.null
  refine Prod.ext ?_ ?_ <;> simp <;> ring

end CSD.RecordLayer

end
