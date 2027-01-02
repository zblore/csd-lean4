/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.NoSignallingFramework
public import CsdLean4.RecordLayer.PreparationIndependence

/-!
# Repeated Bell runs: a new fibre coordinate each run, and the same one read twice

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), task LC2;
BACKLOG #449; `specs/lorentzian-causality-programme.md` §32. Assumption examined: UA-28.
No new assumption.

**What was there.** The singlet's record rule on one fibre coordinate (`cdfSingletModel`,
`RecordLayer/OnticInfluence.lean`): wing A reads `+` exactly on `u ≤ 1/2`, whatever the
settings; on that arc wing B reads `+` on `(0, P₊₊(a, b)]`
(`RecordLayer/FibrePointKnowledge.lean`). It does not signal under the volume on `(0, 1]`
(`cdfSingletModel_noSignalling_window`), and does under the volume on `(0, 1/2]`
(`cdfSingletModel_signals_of_prior_record`).

**What is here.**

* `cdfSingletModel_wingB_map_eq` — under the volume on `(0, 1]`, wing B's record has one
  law for every setting of wing A: the hypothesis of the framework's runs, met.
* ★★★ `singlet_run_no_signalling_after_history` — **the framework's run, for the
  singlet's rule.** The history has a part `x` that wing B can read and a part that it
  cannot. Wing A's setting is any function of the whole history; wing B's is a function of
  `x`. With a fibre coordinate independent of the history, the law of `x` with wing B's
  new record is the same for any two strategies of wing A.
* ★★ `sameCoordinate_joint_volume` — one coordinate read in two runs: the volume on which
  wing A read `+` in the first (any settings) and wing B reads `+` in the second, at
  `(a, b)`, is `P₊₊(a, b)`.
* ★★★ `memory_correlations_signalling_counterexample` — **a single run that does not
  signal, and two runs that do.** Under the volume on `(0, 1]` the rule does not signal.
  With the same coordinate read in a second run, the probability of the event "wing A's
  first record was `+`, wing B's second record is `+`" changes with wing A's second
  setting, whenever `a·b ≠ a'·b`. Wing A's first record can have reached wing B by then by
  ordinary communication; so this is a signal.
* ★★ `remote_conditioning_depends_on_setting` — the same computation in one run: wing B's
  record **conditioned on wing A's record**, which is held remotely, depends on wing A's
  setting. It is not a signal until wing A's record has been communicated.

## What this establishes

Single-run no-signalling extends to many runs when each run's fibre point is independent
of the history (UA-28), with memory of any kind on both sides
(`adaptive_protocol_no_signalling`). It does not extend when the memory is of the fibre
point: the coordinate that both wings' records are functions of, carried to the next run.

## Exact scope

* The counterexample is for the corpus's CDF rule of the singlet on one coordinate. It
  shows the hypothesis of independence cannot be dropped, not that a given apparatus
  reuses the coordinate.
* `singlet_run_no_signalling_after_history` takes the history on countable types.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449;
`specs/lorentzian-causality-programme.md` (§9, §32);
`specs/unified-record-spacetime-plan.md` (UD-502, UD-545, UD-571);
`RecordLayer/NoSignallingFramework.lean` (`run_step_no_signalling`);
`RecordLayer/FibrePointKnowledge.lean` (`cdfSingletModel_wingA_plus_iff`,
`cdfSingletModel_wingB_plus_inter`); `RecordLayer/PreparationIndependence.lean`
(`windowLaw`, `cdfSingletModel_noSignalling_window`,
`measurableSet_cdfSingletModel_wingB`).
-/

@[expose] public section

noncomputable section

open CSD.LF3 MeasureTheory Measure Set

namespace CSD.RecordLayer

/-! ### A new coordinate each run -/

theorem measurable_cdfSingletModel_wingB (a b : DetectorSetting) :
    Measurable (cdfSingletModel.wingB ⟨a, b⟩) :=
  measurable_to_countable' fun t => measurableSet_cdfSingletModel_wingB a b t

/-- Under the volume on `(0, 1]`, wing B's record has one law for every setting of wing
A. -/
theorem cdfSingletModel_wingB_map_eq (a a' b : DetectorSetting) :
    (windowLaw 0).map (cdfSingletModel.wingB ⟨a, b⟩)
      = (windowLaw 0).map (cdfSingletModel.wingB ⟨a', b⟩) := by
  refine Measure.ext_of_singleton fun t => ?_
  rw [map_apply (measurable_cdfSingletModel_wingB a b) (measurableSet_singleton t),
    map_apply (measurable_cdfSingletModel_wingB a' b) (measurableSet_singleton t)]
  exact (cdfSingletModel_noSignalling_window (c := 0) (by norm_num)).2 a a' b t

/-- ★★★ **The framework's run, for the singlet's rule.** -/
theorem singlet_run_no_signalling_after_history {K₁ K₂ : Type*} [Countable K₁]
    [Countable K₂] [MeasurableSpace K₁] [MeasurableSpace K₂] [MeasurableSingletonClass K₁]
    [MeasurableSingletonClass K₂] (ρ : Measure (K₁ × K₂)) [SFinite ρ]
    (a₀ : DetectorSetting) (sB : K₁ → DetectorSetting) (t t' : K₁ × K₂ → DetectorSetting) :
    (ρ.prod (windowLaw 0)).map
        (fun p => (p.1.1, cdfSingletModel.wingB ⟨t p.1, sB p.1.1⟩ p.2))
      = (ρ.prod (windowLaw 0)).map
        (fun p => (p.1.1, cdfSingletModel.wingB ⟨t' p.1, sB p.1.1⟩ p.2)) := by
  have hns : ∀ (x : K₁) (y y' : DetectorSetting) (T : Set Sign), MeasurableSet T →
      windowLaw 0 ((fun u => cdfSingletModel.wingB ⟨y, sB x⟩ u) ⁻¹' T)
        = windowLaw 0 ((fun u => cdfSingletModel.wingB ⟨y', sB x⟩ u) ⁻¹' T) :=
    fun x y y' T hT => by
      rw [← map_apply (measurable_cdfSingletModel_wingB y (sB x)) hT,
        ← map_apply (measurable_cdfSingletModel_wingB y' (sB x)) hT,
        cdfSingletModel_wingB_map_eq]
  have : SFinite (windowLaw 0) := by unfold windowLaw; infer_instance
  have hr₀ : Measurable fun p : K₁ × ℝ => cdfSingletModel.wingB ⟨a₀, sB p.1⟩ p.2 :=
    measurable_from_prod_countable_right fun x => measurable_cdfSingletModel_wingB a₀ (sB x)
  have ht : ∀ u : K₁ × K₂ → DetectorSetting,
      Measurable fun p : (K₁ × K₂) × ℝ => cdfSingletModel.wingB ⟨u p.1, sB p.1.1⟩ p.2 :=
    fun u => measurable_from_prod_countable_right fun h =>
      measurable_cdfSingletModel_wingB (u h) (sB h.1)
  exact run_step_no_signalling (H := K₁ × K₂) (HA := K₁) (SB := DetectorSetting)
    (windowLaw 0) (acc := Prod.fst) measurable_fst
    (fun x y u => cdfSingletModel.wingB ⟨y, sB x⟩ u) a₀ hns hr₀ (ρ := ρ) (ρ' := ρ) rfl
    (t := t) (t' := t') (ht t) (ht t')

/-! ### The same coordinate read twice -/

/-- ★★ One coordinate read in two runs. -/
theorem sameCoordinate_joint_volume (a₁ b₁ a b : DetectorSetting) :
    volume ({u : ℝ | (cdfSingletModel.F ⟨a₁, b₁⟩ u).1 = Sign.plus
        ∧ cdfSingletModel.wingB ⟨a, b⟩ u = Sign.plus} ∩ Ioc 0 1)
      = ENNReal.ofReal (P_st a b Sign.plus Sign.plus) := by
  have e : {u : ℝ | (cdfSingletModel.F ⟨a₁, b₁⟩ u).1 = Sign.plus
        ∧ cdfSingletModel.wingB ⟨a, b⟩ u = Sign.plus} ∩ Ioc 0 1
      = {u : ℝ | cdfSingletModel.wingB ⟨a, b⟩ u = Sign.plus} ∩ Ioc 0 (1 / 2) := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, cdfSingletModel_wingA_plus_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, -⟩
      exact ⟨h2, h3, h1⟩
    · rintro ⟨h2, h3, h1⟩
      exact ⟨⟨h1, h2⟩, h3, by linarith⟩
  rw [e, cdfSingletModel_wingB_plus_inter, Real.volume_Ioc, sub_zero]

/-- ★★★ **A single run that does not signal, and two runs that do.** -/
theorem memory_correlations_signalling_counterexample {a a' b : DetectorSetting}
    (h : dotR a b ≠ dotR a' b) (a₁ b₁ : DetectorSetting) :
    OperationalNoSignalling (windowLaw 0) cdfSingletModel
      ∧ volume ({u : ℝ | (cdfSingletModel.F ⟨a₁, b₁⟩ u).1 = Sign.plus
            ∧ cdfSingletModel.wingB ⟨a, b⟩ u = Sign.plus} ∩ Ioc 0 1)
        ≠ volume ({u : ℝ | (cdfSingletModel.F ⟨a₁, b₁⟩ u).1 = Sign.plus
            ∧ cdfSingletModel.wingB ⟨a', b⟩ u = Sign.plus} ∩ Ioc 0 1) := by
  refine ⟨cdfSingletModel_noSignalling_window (by norm_num), fun h3 => ?_⟩
  rw [sameCoordinate_joint_volume, sameCoordinate_joint_volume,
    ENNReal.ofReal_eq_ofReal_iff (P_st_nonneg a b Sign.plus Sign.plus)
      (P_st_nonneg a' b Sign.plus Sign.plus)] at h3
  simp only [P_st, Sign.val_plus] at h3
  exact h (by linarith)

/-- ★★ **Conditioning on a record held remotely.** In one run, the volume on which both
wings read `+` changes with wing A's setting. -/
theorem remote_conditioning_depends_on_setting {a a' b : DetectorSetting}
    (h : dotR a b ≠ dotR a' b) :
    volume ({u : ℝ | (cdfSingletModel.F ⟨a, b⟩ u).1 = Sign.plus
          ∧ cdfSingletModel.wingB ⟨a, b⟩ u = Sign.plus} ∩ Ioc 0 1)
      ≠ volume ({u : ℝ | (cdfSingletModel.F ⟨a', b⟩ u).1 = Sign.plus
          ∧ cdfSingletModel.wingB ⟨a', b⟩ u = Sign.plus} ∩ Ioc 0 1) := by
  intro h3
  rw [sameCoordinate_joint_volume, sameCoordinate_joint_volume,
    ENNReal.ofReal_eq_ofReal_iff (P_st_nonneg a b Sign.plus Sign.plus)
      (P_st_nonneg a' b Sign.plus Sign.plus)] at h3
  simp only [P_st, Sign.val_plus] at h3
  exact h (by linarith)

end CSD.RecordLayer

end
