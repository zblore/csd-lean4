/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.CausalRecordNetworkRun

/-!
# The network's records from starts of non-zero volume

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS7 ("Causally generated event
networks"), the first item owed after the first landing. No new assumption.

`RecordLayer/CausalRecordNetworkRun.lean` states the counts of the full run and of its controls
from four prepared starts, which lie on the fibres where the four profiles vanish: a set of
volume zero. Here each of those counts holds from every start of an open set around the
prepared one, in every coordinate (carrier, moving angles, conserved angles), and the open sets
have non-zero symplectic volume.

The argument is the one of UD-293: the flow is continuous in its start; a count of `0` or `1`
is fixed by where the pointer's angle is over stretches of flow time; at the prepared start
those positions are strictly inside open arcs.

* ★ `isTickCount_zero_of_not_disp`, ★★ `isTickCount_one_of_stages` — a count from stages: never
  displaying up to `ta`, never resting from `ta` to `tb`, never displaying after `tb`, and
  displaying at some time;
* `torusArc`, `isOpen_torusArc` and the arcs' relations to the resting and displaying arcs;
* `isOpen_runTube`, `isOpen_runAt`;
* ★★ `open_count_zero`, ★★ `open_count_one` — **a pointer of a prepared start that only
  advances, by `D`: if `D T < 1/4` its count `0` at `T`, and if `1/4 < D T < 5/4` its count
  `1` at `T`, hold from every start of an open set around the prepared one**;
* ★★★ `causal_network_open_starts` — **four open sets of non-zero volume**, around the full
  start, the two one-channel starts and the absent start, from every start of which the counts
  at the flow time `18/5` are those of the prepared start; around the full start also `A` has
  counted `1` and `B`, `C`, `D` have counted `0` at `7/4`, and no pointer has counted at `3/4`.

## Exact scope

* **Open sets, not quantified**: no radius is given.
* **The counts are carried to open sets; the relation "held" is not.** Off the fibres a pointer
  acts back on the carrier, and "rests while the other has not displayed" is not proved there.
  So `network_order` and the dependences of `causal_network_dependence` remain statements about
  the starts on the fibres; what holds on the open sets is the counterfactual pattern of the
  counts.
* **For the absent start the open set is for the one time `18/5`**, not for every time.

References: `specs/BACKLOG.md` #447 (RS7); `specs/unified-record-spacetime-plan.md` (UD-293,
UD-393, UD-394); `RecordLayer/CausalRecordNetworkRun.lean` (`loaded_pointers`, `absent_pointers`,
`runS_ge`, `runS_le`, `runDD_late`); `RecordLayer/UnifiedReleasedStamp.lean`
(`isOpen_stampDetectorTube`, the same argument); `LF4/TowerVolume.lean`
(`isOpenPosMeasure_towerVolume`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer CSD.LF4 Projectivization MeasureTheory Set
open scoped Manifold ContDiff Matrix LinearAlgebra.Projectivization Topology

namespace CSD.RecordLayer

/-! ### A count from stages -/

/-- ★ A history that never displays up to `T` has the count `0` at `T`. -/
theorem isTickCount_zero_of_not_disp {X : Type*} {rest disp : Set X} {γ : ℝ → X} {T : ℝ}
    (h : ∀ u, 0 ≤ u → u ≤ T → γ u ∉ disp) : IsTickCount rest disp γ T 0 := by
  refine ⟨hasTicks_zero _ _ _ _, ?_⟩
  rintro ⟨a, b, hab, -⟩
  obtain ⟨h0, hlt, hb, -, hd⟩ := hab 0 (by norm_num)
  exact h (b 0) (h0.trans hlt.le) hb hd

/-- ★★ **A count of `1` from stages.** The history rests at `0` and displays at `tm`; it never
displays up to `ta`, never rests from `ta` to `tb`, and never displays after `tb`. -/
theorem isTickCount_one_of_stages {X : Type*} {rest disp : Set X} {γ : ℝ → X} {T ta tb tm : ℝ}
    (h0 : γ 0 ∈ rest) (htm0 : 0 < tm) (htmT : tm ≤ T) (hm : γ tm ∈ disp)
    (h1 : ∀ u, 0 ≤ u → u ≤ ta → γ u ∉ disp) (h2 : ∀ u, ta ≤ u → u ≤ tb → γ u ∉ rest)
    (h3 : ∀ u, tb < u → u ≤ T → γ u ∉ disp) : IsTickCount rest disp γ T 1 := by
  refine ⟨⟨fun _ => 0, fun _ => tm, fun _ _ => ⟨le_rfl, htm0, htmT, h0, hm⟩,
    fun i hi => absurd hi (by omega)⟩, ?_⟩
  rintro ⟨a, b, hab, hord⟩
  obtain ⟨a0, ab0, b0T, -, d0⟩ := hab 0 (by norm_num)
  obtain ⟨-, ab1, b1T, r1, d1⟩ := hab 1 (by norm_num)
  have h01 : b 0 < a 1 := hord 0 (by norm_num)
  have hb0 : ta < b 0 := by
    by_contra hc
    exact h1 (b 0) (a0.trans ab0.le) (not_lt.1 hc) d0
  have ha1 : tb < a 1 := by
    by_contra hc
    exact h2 (a 1) (by linarith) (not_lt.1 hc) r1
  exact h3 (b 1) (by linarith) b1T d1

/-! ### Open arcs of a pointer's moving angle -/

/-- The pointers whose moving angle is in the image of the open interval `(a, b)`. -/
def torusArc (a b : ℝ) : Set KTorus :=
  Prod.fst ⁻¹' (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo a b)

theorem isOpen_torusArc (a b : ℝ) : IsOpen (torusArc a b) :=
  (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage continuous_fst

theorem rep_of_mem_torusArc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) {q : KTorus}
    (hq : q ∈ torusArc a b) : a < rep q.1 ∧ rep q.1 < b := by
  obtain ⟨x, hx, hxq⟩ := hq
  rw [← hxq, rep_coe_of_mem_Ioc ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  exact hx

theorem mem_readyArc_of_torusArc {q : KTorus} (hq : q ∈ torusArc 0 (1 / 6)) :
    q ∈ readyArc 2 := by
  obtain ⟨h1, h2⟩ := rep_of_mem_torusArc le_rfl (by norm_num) hq
  show rep q.1 ∈ Ioc (0 : ℝ) (shearWidth 2)
  rw [shearWidth_two]
  exact ⟨h1, h2.le⟩

theorem mem_displayArc_of_torusArc {q : KTorus} (hq : q ∈ torusArc (1 / 3) (5 / 6)) :
    q ∈ displayArc := by
  obtain ⟨h1, h2⟩ := rep_of_mem_torusArc (by norm_num) (by norm_num) hq
  show rep q.1 ∈ Ioc (2 * shearWidth 2) (1 - shearWidth 2)
  rw [shearWidth_two]
  exact ⟨by linarith, by linarith⟩

theorem not_displayArc_of_torusArc_low {q : KTorus} (hq : q ∈ torusArc 0 (1 / 3)) :
    q ∉ displayArc := by
  obtain ⟨-, h2⟩ := rep_of_mem_torusArc le_rfl (by norm_num) hq
  intro hd
  change rep q.1 ∈ Ioc (2 * shearWidth 2) (1 - shearWidth 2) at hd
  rw [shearWidth_two] at hd
  linarith [hd.1]

theorem not_readyArc_of_torusArc {q : KTorus} (hq : q ∈ torusArc (1 / 6) 1) :
    q ∉ readyArc 2 := by
  obtain ⟨h1, -⟩ := rep_of_mem_torusArc (by norm_num) le_rfl hq
  intro hd
  change rep q.1 ∈ Ioc (0 : ℝ) (shearWidth 2) at hd
  rw [shearWidth_two] at hd
  linarith [hd.2]

/-- The arc past the displaying arc, through the turn, does not display. -/
theorem not_displayArc_of_torusArc_high {q : KTorus} (hq : q ∈ torusArc (5 / 6) (4 / 3)) :
    q ∉ displayArc := by
  obtain ⟨x, hx, hxq⟩ := hq
  intro hd
  change rep q.1 ∈ Ioc (2 * shearWidth 2) (1 - shearWidth 2) at hd
  rw [shearWidth_two, ← hxq] at hd
  rcases le_or_gt x 1 with h | h
  · rw [rep_coe_of_mem_Ioc ⟨by linarith [hx.1], h⟩] at hd
    linarith [hd.2, hx.1]
  · have e : ((x : ℝ) : AddCircle (1 : ℝ)) = ((x - 1 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [e, rep_coe_of_mem_Ioc ⟨by linarith, by linarith [hx.2]⟩] at hd
    linarith [hd.1, hx.2]

theorem pshift_mem_torusArc {a b d : ℝ} (h1 : a < 1 / 12 + d) (h2 : 1 / 12 + d < b) :
    pshift d netTheta ∈ torusArc a b :=
  ⟨1 / 12 + d, ⟨h1, h2⟩, by
    show _ = ((1 / 12 : ℝ) : AddCircle (1 : ℝ)) + ((d : ℝ) : AddCircle (1 : ℝ))
    rw [← AddCircle.coe_add]⟩

/-! ### Open sets of starts -/

theorem continuous_runPointer (j : Fin 4) :
    Continuous fun p : Tower 6 3 × ℝ => towerPointers 6 3 (runNet.flow p.2 p.1) j :=
  (continuous_towerPointers 6 3 j).comp
    (runNet.readout.continuous_flow.comp (continuous_snd.prodMk continuous_fst))

/-- The starts whose pointer `j` stays in an arc over a stretch of flow time are open. -/
theorem isOpen_runTube (j : Fin 4) (a b lo hi : ℝ) :
    IsOpen {z : Tower 6 3 | ∀ u ∈ Icc lo hi,
      towerPointers 6 3 (runNet.flow u z) j ∈ torusArc a b} := by
  rw [isOpen_iff_eventually]
  intro z hz
  exact isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (y : Tower 6 3) (t : ℝ) => towerPointers 6 3 (runNet.flow t y) j ∈ torusArc a b)
    fun t ht => ((isOpen_torusArc a b).preimage (continuous_runPointer j)).mem_nhds (hz t ht)

/-- The starts whose pointer `j` is in an arc at one flow time are open. -/
theorem isOpen_runAt (j : Fin 4) (a b t : ℝ) :
    IsOpen {z : Tower 6 3 | towerPointers 6 3 (runNet.flow t z) j ∈ torusArc a b} :=
  (isOpen_torusArc a b).preimage
    ((continuous_runPointer j).comp (continuous_id.prodMk continuous_const))

variable {z₀ : Tower 6 3} {D : ℝ → ℝ}

/-- ★★ **A count of `0` from an open set of starts.** -/
theorem open_count_zero (j : Fin 4) (hDm : Monotone D) (hD0 : D 0 = 0)
    (hp : ∀ t, 0 ≤ t → towerPointers 6 3 (runNet.flow t z₀) j = pshift (D t) netTheta) {T : ℝ}
    (h : D T < 1 / 4) :
    ∃ U : Set (Tower 6 3), IsOpen U ∧ z₀ ∈ U
      ∧ ∀ z ∈ U, z ∈ runNet.readout.semantics.event (TickReadout.startFact j T 0) := by
  refine ⟨_, isOpen_runTube j 0 (1 / 3) 0 T, fun u hu => ?_, fun z hz => ?_⟩
  · rw [hp u hu.1]
    have h0 : 0 ≤ D u := by
      have := hDm hu.1
      rwa [hD0] at this
    have h1 := hDm hu.2
    exact pshift_mem_torusArc (by linarith) (by linarith)
  · exact (runNet.readout.mem_event_startFact j T 0 z).2
      (isTickCount_zero_of_not_disp fun u h0 hu =>
        not_displayArc_of_torusArc_low (hz u ⟨h0, hu⟩))

/-- ★★ **A count of `1` from an open set of starts.** -/
theorem open_count_one (j : Fin 4) (hDc : Continuous D) (hDm : Monotone D) (hD0 : D 0 = 0)
    (hp : ∀ t, 0 ≤ t → towerPointers 6 3 (runNet.flow t z₀) j = pshift (D t) netTheta) {T : ℝ}
    (hT : 0 ≤ T) (h1 : 1 / 4 < D T) (h2 : D T < 5 / 4) :
    ∃ U : Set (Tower 6 3), IsOpen U ∧ z₀ ∈ U
      ∧ ∀ z ∈ U, z ∈ runNet.readout.semantics.event (TickReadout.startFact j T 1) := by
  obtain ⟨ta, hta, hDa⟩ : ∃ ta ∈ Icc (0 : ℝ) T, D ta = 1 / 8 :=
    intermediate_value_Icc hT hDc.continuousOn ⟨by rw [hD0]; norm_num, by linarith⟩
  obtain ⟨tm, htm, hDm'⟩ : ∃ tm ∈ Icc ta T, D tm = min (D T) (1 / 2) :=
    intermediate_value_Icc hta.2 hDc.continuousOn
      ⟨by rw [hDa]; exact le_min (by linarith) (by norm_num), min_le_left _ _⟩
  have hm1 : 1 / 4 < min (D T) (1 / 2) := lt_min h1 (by norm_num)
  have hm2 : min (D T) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have htm0 : 0 < tm := by
    rcases eq_or_lt_of_le (hta.1.trans htm.1) with e | e
    · rw [← e, hD0] at hDm'
      linarith
    · exact e
  have hstart : towerPointers 6 3 z₀ j ∈ torusArc 0 (1 / 6) := by
    have h := hp 0 le_rfl
    rw [show runNet.flow 0 z₀ = z₀ from runNet.dynamics.flow_zero z₀, hD0] at h
    rw [h]
    exact pshift_mem_torusArc (by norm_num) (by norm_num)
  have hrest : ∀ z : Tower 6 3, towerPointers 6 3 z j ∈ torusArc 0 (1 / 6) →
      runNet.dynamics.flow 0 z ∈ runNet.readout.rest j := fun z hz => by
    rw [runNet.dynamics.flow_zero]
    exact mem_readyArc_of_torusArc hz
  have hlow : ∀ u ∈ Icc (0 : ℝ) ta, towerPointers 6 3 (runNet.flow u z₀) j
      ∈ torusArc 0 (1 / 3) := fun u hu => by
    rw [hp u hu.1]
    have h0 : 0 ≤ D u := by
      have := hDm hu.1
      rwa [hD0] at this
    have := hDm hu.2
    exact pshift_mem_torusArc (by linarith) (by linarith)
  have hmid : towerPointers 6 3 (runNet.flow tm z₀) j ∈ torusArc (1 / 3) (5 / 6) := by
    rw [hp tm htm0.le, hDm']
    exact pshift_mem_torusArc (by linarith) (by linarith)
  rcases lt_or_ge (D T) (9 / 10) with hc | hc
  · refine ⟨{z | towerPointers 6 3 z j ∈ torusArc 0 (1 / 6)}
        ∩ ({z | ∀ u ∈ Icc (0 : ℝ) ta, towerPointers 6 3 (runNet.flow u z) j ∈ torusArc 0 (1 / 3)}
        ∩ ({z | ∀ u ∈ Icc ta T, towerPointers 6 3 (runNet.flow u z) j ∈ torusArc (1 / 6) 1}
        ∩ {z | towerPointers 6 3 (runNet.flow tm z) j ∈ torusArc (1 / 3) (5 / 6)})),
      ((isOpen_torusArc _ _).preimage (continuous_towerPointers 6 3 j)).inter
        ((isOpen_runTube j _ _ _ _).inter ((isOpen_runTube j _ _ _ _).inter
          (isOpen_runAt j _ _ _))),
      ⟨hstart, hlow, fun u hu => ?_, hmid⟩, fun z hz => ?_⟩
    · rw [hp u (hta.1.trans hu.1)]
      have ha := hDm hu.1
      have hb := hDm hu.2
      exact pshift_mem_torusArc (by linarith) (by linarith)
    · obtain ⟨z1, z2, z3, z4⟩ := hz
      exact (runNet.readout.mem_event_startFact j T 1 z).2
        (isTickCount_one_of_stages (ta := ta) (tb := T) (tm := tm) (hrest z z1) htm0 htm.2
          (mem_displayArc_of_torusArc z4)
          (fun u h0 hu => not_displayArc_of_torusArc_low (z2 u ⟨h0, hu⟩))
          (fun u h0 hu => not_readyArc_of_torusArc (z3 u ⟨h0, hu⟩))
          (fun u h0 hu => absurd hu (not_le.2 h0)))
  · obtain ⟨tb, htb, hDb⟩ : ∃ tb ∈ Icc tm T, D tb = 4 / 5 :=
      intermediate_value_Icc htm.2 hDc.continuousOn ⟨by rw [hDm']; linarith, by linarith⟩
    refine ⟨{z | towerPointers 6 3 z j ∈ torusArc 0 (1 / 6)}
        ∩ ({z | ∀ u ∈ Icc (0 : ℝ) ta, towerPointers 6 3 (runNet.flow u z) j ∈ torusArc 0 (1 / 3)}
        ∩ ({z | ∀ u ∈ Icc ta tb, towerPointers 6 3 (runNet.flow u z) j ∈ torusArc (1 / 6) 1}
        ∩ ({z | towerPointers 6 3 (runNet.flow tm z) j ∈ torusArc (1 / 3) (5 / 6)}
        ∩ {z | ∀ u ∈ Icc tb T, towerPointers 6 3 (runNet.flow u z) j
          ∈ torusArc (5 / 6) (4 / 3)}))),
      ((isOpen_torusArc _ _).preimage (continuous_towerPointers 6 3 j)).inter
        ((isOpen_runTube j _ _ _ _).inter ((isOpen_runTube j _ _ _ _).inter
          ((isOpen_runAt j _ _ _).inter (isOpen_runTube j _ _ _ _)))),
      ⟨hstart, hlow, fun u hu => ?_, hmid, fun u hu => ?_⟩, fun z hz => ?_⟩
    · rw [hp u (hta.1.trans hu.1)]
      have ha := hDm hu.1
      have hb := hDm hu.2
      exact pshift_mem_torusArc (by linarith) (by linarith)
    · rw [hp u (htm0.le.trans (htb.1.trans hu.1))]
      have ha := hDm hu.1
      have hb := hDm hu.2
      exact pshift_mem_torusArc (by linarith) (by linarith)
    · obtain ⟨z1, z2, z3, z4, z5⟩ := hz
      exact (runNet.readout.mem_event_startFact j T 1 z).2
        (isTickCount_one_of_stages (ta := ta) (tb := tb) (tm := tm) (hrest z z1) htm0 htm.2
          (mem_displayArc_of_torusArc z4)
          (fun u h0 hu => not_displayArc_of_torusArc_low (z2 u ⟨h0, hu⟩))
          (fun u h0 hu => not_readyArc_of_torusArc (z3 u ⟨h0, hu⟩))
          (fun u h0 hu => not_displayArc_of_torusArc_high (z5 u ⟨h0.le, hu⟩)))

/-- Open sets for the four pointers together. -/
theorem open_forall_pointers {P : Fin 4 → Tower 6 3 → Prop}
    (h : ∀ j : Fin 4, ∃ U : Set (Tower 6 3), IsOpen U ∧ z₀ ∈ U ∧ ∀ z ∈ U, P j z) :
    ∃ U : Set (Tower 6 3), IsOpen U ∧ z₀ ∈ U ∧ ∀ z ∈ U, ∀ j, P j z := by
  choose U hU hz hP using h
  exact ⟨⋂ j, U j, isOpen_iInter_of_finite hU, Set.mem_iInter.2 hz,
    fun z hzU j => hP j z (Set.mem_iInter.1 hzU j)⟩

theorem fullStart_pointers (t : ℝ) :
    towerPointers 6 3 (runNet.flow t fullStart) 0 = pshift (t / 4) netTheta
      ∧ towerPointers 6 3 (runNet.flow t fullStart) 1 = pshift (runS 1 t) netTheta
      ∧ towerPointers 6 3 (runNet.flow t fullStart) 2 = pshift (runS 1 t) netTheta
      ∧ towerPointers 6 3 (runNet.flow t fullStart) 3 = pshift (runDD t) netTheta :=
  loaded_pointers (by norm_num) (netVec_ne_zero (by norm_num)) t

theorem onlyBStart_pointers (t : ℝ) :
    towerPointers 6 3 (runNet.flow t onlyBStart) 0 = pshift (t / 4) netTheta
      ∧ towerPointers 6 3 (runNet.flow t onlyBStart) 1 = pshift (runS 1 t) netTheta
      ∧ towerPointers 6 3 (runNet.flow t onlyBStart) 2 = pshift (runS 0 t) netTheta
      ∧ towerPointers 6 3 (runNet.flow t onlyBStart) 3
        = pshift ((fun _ : ℝ => (0 : ℝ)) t) netTheta := by
  obtain ⟨h0, h1, h2, h3⟩ :=
    loaded_pointers (α := 1) (β := 0) (γ := 1) (by norm_num) (netVec_ne_zero (by norm_num)) t
  exact ⟨h0, h1, h2, h3.trans (by rw [joint_zero_right])⟩

theorem onlyCStart_pointers (t : ℝ) :
    towerPointers 6 3 (runNet.flow t onlyCStart) 0 = pshift (t / 4) netTheta
      ∧ towerPointers 6 3 (runNet.flow t onlyCStart) 1 = pshift (runS 0 t) netTheta
      ∧ towerPointers 6 3 (runNet.flow t onlyCStart) 2 = pshift (runS 1 t) netTheta
      ∧ towerPointers 6 3 (runNet.flow t onlyCStart) 3
        = pshift ((fun _ : ℝ => (0 : ℝ)) t) netTheta := by
  obtain ⟨h0, h1, h2, h3⟩ :=
    loaded_pointers (α := 0) (β := 1) (γ := 1) (by norm_num) (netVec_ne_zero (by norm_num)) t
  exact ⟨h0, h1, h2, h3.trans (by rw [joint_zero_left])⟩

/-- ★★★ **The network's records from starts of non-zero volume.** Four open sets of the arena,
of non-zero symplectic volume, around the four prepared starts:

* around the full start: at `3/4` no pointer has counted; at `7/4` pointer `A` has counted `1`
  and `B`, `C`, `D` have counted `0`; at `18/5` each of the four has counted `1`;
* around the absent start: at `18/5` no pointer has counted;
* around each one-channel start: at `18/5` pointer `A` and that channel's detector have counted
  `1`, and the other detector and `D` have counted `0`. -/
theorem causal_network_open_starts :
    (∃ U : Set (Tower 6 3), IsOpen U ∧ fullStart ∈ U ∧ 0 < towerVolume 6 3 U ∧ ∀ z ∈ U,
        (∀ j : Fin 4, z ∈ runNet.readout.semantics.event (TickReadout.startFact j (3 / 4) 0))
          ∧ z ∈ runNet.readout.semantics.event (TickReadout.startFact 0 (7 / 4) 1)
          ∧ z ∈ runNet.readout.semantics.event (TickReadout.startFact 1 (7 / 4) 0)
          ∧ z ∈ runNet.readout.semantics.event (TickReadout.startFact 2 (7 / 4) 0)
          ∧ z ∈ runNet.readout.semantics.event (TickReadout.startFact 3 (7 / 4) 0)
          ∧ ∀ j : Fin 4, z ∈ runNet.readout.semantics.event (TickReadout.startFact j (18 / 5) 1))
      ∧ (∃ U : Set (Tower 6 3), IsOpen U ∧ absentStart ∈ U ∧ 0 < towerVolume 6 3 U ∧ ∀ z ∈ U,
        ∀ j : Fin 4, z ∈ runNet.readout.semantics.event (TickReadout.startFact j (18 / 5) 0))
      ∧ (∃ U : Set (Tower 6 3), IsOpen U ∧ onlyBStart ∈ U ∧ 0 < towerVolume 6 3 U ∧ ∀ z ∈ U,
        z ∈ runNet.readout.semantics.event (TickReadout.startFact 0 (18 / 5) 1)
          ∧ z ∈ runNet.readout.semantics.event (TickReadout.startFact 1 (18 / 5) 1)
          ∧ z ∈ runNet.readout.semantics.event (TickReadout.startFact 2 (18 / 5) 0)
          ∧ z ∈ runNet.readout.semantics.event (TickReadout.startFact 3 (18 / 5) 0))
      ∧ ∃ U : Set (Tower 6 3), IsOpen U ∧ onlyCStart ∈ U ∧ 0 < towerVolume 6 3 U ∧ ∀ z ∈ U,
        z ∈ runNet.readout.semantics.event (TickReadout.startFact 0 (18 / 5) 1)
          ∧ z ∈ runNet.readout.semantics.event (TickReadout.startFact 1 (18 / 5) 0)
          ∧ z ∈ runNet.readout.semantics.event (TickReadout.startFact 2 (18 / 5) 1)
          ∧ z ∈ runNet.readout.semantics.event (TickReadout.startFact 3 (18 / 5) 0) := by
  have s0 : runS 1 (3 / 4) = 0 := runS_early 1 (by norm_num) (by norm_num)
  have s1 : runS 1 (7 / 4) = 0 := runS_early 1 (by norm_num) le_rfl
  have d0 : runDD (3 / 4) = 0 := runDD_early (by norm_num) (by norm_num)
  have d1 : runDD (7 / 4) = 0 := runDD_early (by norm_num) (by norm_num)
  have s3a := runS_ge 1 (t := 18 / 5) (by norm_num) (by norm_num)
  have s3b := runS_le 1 (t := 18 / 5) (by norm_num)
  obtain ⟨d3a, d3b⟩ := runDD_late
  have q0 : ((0 : ℝ) / 4) = 0 := by norm_num
  -- the four displacements of each start
  have fA := fun t (_ : (0 : ℝ) ≤ t) => (fullStart_pointers t).1
  have fB := fun t (_ : (0 : ℝ) ≤ t) => (fullStart_pointers t).2.1
  have fC := fun t (_ : (0 : ℝ) ≤ t) => (fullStart_pointers t).2.2.1
  have fD := fun t (_ : (0 : ℝ) ≤ t) => (fullStart_pointers t).2.2.2
  have bA := fun t (_ : (0 : ℝ) ≤ t) => (onlyBStart_pointers t).1
  have bB := fun t (_ : (0 : ℝ) ≤ t) => (onlyBStart_pointers t).2.1
  have bC := fun t (_ : (0 : ℝ) ≤ t) => (onlyBStart_pointers t).2.2.1
  have bD := fun t (_ : (0 : ℝ) ≤ t) => (onlyBStart_pointers t).2.2.2
  have cA := fun t (_ : (0 : ℝ) ≤ t) => (onlyCStart_pointers t).1
  have cB := fun t (_ : (0 : ℝ) ≤ t) => (onlyCStart_pointers t).2.1
  have cC := fun t (_ : (0 : ℝ) ≤ t) => (onlyCStart_pointers t).2.2.1
  have cD := fun t (_ : (0 : ℝ) ≤ t) => (onlyCStart_pointers t).2.2.2
  have mz : Monotone fun _ : ℝ => (0 : ℝ) := monotone_const
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the full start
    obtain ⟨U1, o1, m1, p1⟩ := open_forall_pointers (z₀ := fullStart)
      (P := fun j z => z ∈ runNet.readout.semantics.event (TickReadout.startFact j (3 / 4) 0))
      (fun j => by
        fin_cases j
        · exact open_count_zero 0 monotone_quarter q0 fA (by norm_num)
        · exact open_count_zero 1 (monotone_runS 1) (runS_zero 1) fB (by rw [s0]; norm_num)
        · exact open_count_zero 2 (monotone_runS 1) (runS_zero 1) fC (by rw [s0]; norm_num)
        · exact open_count_zero 3 monotone_runDD runDD_zero fD (by rw [d0]; norm_num))
    obtain ⟨U2, o2, m2, p2⟩ := open_count_one (z₀ := fullStart) 0 continuous_quarter
      monotone_quarter q0 fA (T := 7 / 4) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨U3, o3, m3, p3⟩ := open_count_zero (z₀ := fullStart) 1 (monotone_runS 1)
      (runS_zero 1) fB (T := 7 / 4) (by rw [s1]; norm_num)
    obtain ⟨U4, o4, m4, p4⟩ := open_count_zero (z₀ := fullStart) 2 (monotone_runS 1)
      (runS_zero 1) fC (T := 7 / 4) (by rw [s1]; norm_num)
    obtain ⟨U5, o5, m5, p5⟩ := open_count_zero (z₀ := fullStart) 3 monotone_runDD runDD_zero fD
      (T := 7 / 4) (by rw [d1]; norm_num)
    obtain ⟨U6, o6, m6, p6⟩ := open_forall_pointers (z₀ := fullStart)
      (P := fun j z => z ∈ runNet.readout.semantics.event (TickReadout.startFact j (18 / 5) 1))
      (fun j => by
        fin_cases j
        · exact open_count_one 0 continuous_quarter monotone_quarter q0 fA (by norm_num)
            (by norm_num) (by norm_num)
        · exact open_count_one 1 (continuous_runS 1) (monotone_runS 1) (runS_zero 1) fB
            (by norm_num) (by linarith) (by linarith)
        · exact open_count_one 2 (continuous_runS 1) (monotone_runS 1) (runS_zero 1) fC
            (by norm_num) (by linarith) (by linarith)
        · exact open_count_one 3 continuous_runDD monotone_runDD runDD_zero fD (by norm_num)
            (by linarith) (by linarith))
    refine ⟨U1 ∩ (U2 ∩ (U3 ∩ (U4 ∩ (U5 ∩ U6)))),
      o1.inter (o2.inter (o3.inter (o4.inter (o5.inter o6)))),
      ⟨m1, m2, m3, m4, m5, m6⟩, ?_, fun z hz => ⟨p1 z hz.1, p2 z hz.2.1, p3 z hz.2.2.1,
        p4 z hz.2.2.2.1, p5 z hz.2.2.2.2.1, p6 z hz.2.2.2.2.2⟩⟩
    exact (o1.inter (o2.inter (o3.inter (o4.inter (o5.inter o6))))).measure_pos _
      ⟨fullStart, m1, m2, m3, m4, m5, m6⟩
  · -- the absent start
    obtain ⟨U, o, m, p⟩ := open_forall_pointers (z₀ := absentStart)
      (P := fun j z => z ∈ runNet.readout.semantics.event (TickReadout.startFact j (18 / 5) 0))
      (fun j => open_count_zero j mz rfl (absent_pointers j) (by norm_num))
    exact ⟨U, o, m, o.measure_pos _ ⟨_, m⟩, p⟩
  · -- the first channel only
    obtain ⟨U1, o1, m1, p1⟩ := open_count_one (z₀ := onlyBStart) 0 continuous_quarter
      monotone_quarter q0 bA (T := 18 / 5) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨U2, o2, m2, p2⟩ := open_count_one (z₀ := onlyBStart) 1 (continuous_runS 1)
      (monotone_runS 1) (runS_zero 1) bB (T := 18 / 5) (by norm_num) (by linarith) (by linarith)
    obtain ⟨U3, o3, m3, p3⟩ := open_count_zero (z₀ := onlyBStart) 2 (monotone_runS 0)
      (runS_zero 0) bC (T := 18 / 5) (by rw [runS_of_zero]; norm_num)
    obtain ⟨U4, o4, m4, p4⟩ := open_count_zero (z₀ := onlyBStart) 3 mz rfl bD (T := 18 / 5)
      (by norm_num)
    exact ⟨U1 ∩ (U2 ∩ (U3 ∩ U4)), o1.inter (o2.inter (o3.inter o4)), ⟨m1, m2, m3, m4⟩,
      (o1.inter (o2.inter (o3.inter o4))).measure_pos _ ⟨_, m1, m2, m3, m4⟩,
      fun z hz => ⟨p1 z hz.1, p2 z hz.2.1, p3 z hz.2.2.1, p4 z hz.2.2.2⟩⟩
  · -- the second channel only
    obtain ⟨U1, o1, m1, p1⟩ := open_count_one (z₀ := onlyCStart) 0 continuous_quarter
      monotone_quarter q0 cA (T := 18 / 5) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨U2, o2, m2, p2⟩ := open_count_zero (z₀ := onlyCStart) 1 (monotone_runS 0)
      (runS_zero 0) cB (T := 18 / 5) (by rw [runS_of_zero]; norm_num)
    obtain ⟨U3, o3, m3, p3⟩ := open_count_one (z₀ := onlyCStart) 2 (continuous_runS 1)
      (monotone_runS 1) (runS_zero 1) cC (T := 18 / 5) (by norm_num) (by linarith) (by linarith)
    obtain ⟨U4, o4, m4, p4⟩ := open_count_zero (z₀ := onlyCStart) 3 mz rfl cD (T := 18 / 5)
      (by norm_num)
    exact ⟨U1 ∩ (U2 ∩ (U3 ∩ U4)), o1.inter (o2.inter (o3.inter o4)), ⟨m1, m2, m3, m4⟩,
      (o1.inter (o2.inter (o3.inter o4))).measure_pos _ ⟨_, m1, m2, m3, m4⟩,
      fun z hz => ⟨p1 z hz.1, p2 z hz.2.1, p3 z hz.2.2.1, p4 z hz.2.2.2⟩⟩

end CSD.RecordLayer

end
