/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RotorSignalRun
public import CsdLean4.RecordLayer.LapCounter

/-!
# The rotor run from an open set of starts; no count is held for good

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8, the items owed after UD-401:
an open set of starts for the run of `RecordLayer/RotorSignalRun.lean`, and whether a count can
be held for good. No new assumption. Plan row UD-402 of
`specs/unified-record-spacetime-plan.md`; the route is `specs/future-work.md` §9.6.

`rotor_signal_run` and `rotor_signal_held` are for one start, on the fibres where the profiles
vanish: a set of volume zero. Off those fibres the pointers act back on one another and there is
no closed form. Here the counts are carried to an open set by the continuity of the flow in its
start, with one general statement: a pointer that stays within `1/24` of a turn of a monotone
angle has a tick count within `1` of that angle's advance.

* `nearZero`, `angleTube`, `isOpen_angleTube` — the starts whose pointer stays near a given
  angle up to a flow time are an open set;
* `ready_display_iff`, `HasTicks.imp`, `exists_isTickCount_of_not_hasTicks`;
* ★★★ `angleTube_count` — **from every start of a tube, at every flow time the pointer has a
  tick count within `1` of the angle's advance**;
* ★★ `angleTube_firstDisplay` — from every start of a tube the first display is between two
  flow times read off the angle;
* ★★ `open_emit_count`, ★★ `open_held_count`, `rotOpen`, `isOpen_rotOpen`,
  `rotStart_mem_rotOpen`;
* ★★★ `rotor_signal_open` — **for `R ≥ 80`: an open set of non-zero symplectic volume around the
  prepared start, from every start of which `A`'s counts at that start's own first displays of
  the three signals and the three latched clocks' counts in the holding intervals are recorded
  facts, and the third latched count predicted from the first two signals is within
  `6 (2 + 16ρ/3)` of the recorded one**;
* ★★★ `rot_no_stop_for_good` — **for almost every start, a pointer whose state is the same at
  all flow times `k τ` from some `k` on is at its starting state.** A latched clock that has
  advanced therefore does not stay stopped for ever, outside a set of starts of volume zero.

## Exact scope

* **The open set is not quantified**: no radius is given. It is the set of starts whose seven
  pointers (three signals, `A`'s clock, three latched clocks) stay near the prepared run's
  angles up to the flow time `1`.
* **Counts are carried, exact times are not.** From a start of the open set the first display of
  a signal is within `1/R` of the prepared start's, and the affine relation between first
  displays is not stated there. The holding intervals are those of the prepared start and are
  supplied; a latched clock's count may differ by one between two flow times of its interval.
* **"Held for good" is false for almost every start**, by Poincaré recurrence
  (`tower_ae_eq_of_eventually_eq`); it is not a property that an open set of starts can have.
  The no-go says nothing about the starts on the fibres, and gives no time of return.
* Everything `RecordLayer/RotorSignalRun.lean` states under "Exact scope" holds here too: the
  motion is Galilean, places are pointer angles, the carrier is a point, signals go one way.

References: `specs/BACKLOG.md` #447 (RS8); `specs/unified-record-spacetime-plan.md` (UD-293,
UD-401); `RecordLayer/RotorSignalRun.lean` (`rot_pointers`, `latD_hold`, `sigJ_linear`);
`RecordLayer/CausalRecordNetworkOpen.lean` (the same argument for counts `0` and `1`);
`RecordLayer/LapCounter.lean` (`tower_ae_eq_of_eventually_eq`); `RecordLayer/TickCountLaw.lean`
(`isTickCount_line`); `LF4/TowerVolume.lean` (`isOpenPosMeasure_towerVolume`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer CSD.LF4 Projectivization MeasureTheory Set Filter
open scoped Manifold ContDiff Matrix LinearAlgebra.Projectivization Topology

namespace CSD.RecordLayer

/-! ### A count from every start near a prepared one -/

/-- The angles within `ε` of `0`. -/
def nearZero (ε : ℝ) : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (-ε) ε

theorem isOpen_nearZero (ε : ℝ) : IsOpen (nearZero ε) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

theorem nearZero_mono {ε ε' : ℝ} (h : ε ≤ ε') : nearZero ε ⊆ nearZero ε' := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩

section Tube

variable {X : Type*} [TopologicalSpace X] {Φ : ℝ → X → X} {π : X → KTorus} {A : ℝ → ℝ}

/-- **The starts whose pointer stays within `ε` of the angle `A t`** up to the flow time `T`. -/
def angleTube (Φ : ℝ → X → X) (π : X → KTorus) (A : ℝ → ℝ) (ε T : ℝ) : Set X :=
  {z | ∀ t ∈ Icc (0 : ℝ) T, (π (Φ t z)).1 - ((A t : ℝ) : AddCircle (1 : ℝ)) ∈ nearZero ε}

theorem isOpen_angleTube (hΦ : Continuous fun p : ℝ × X => Φ p.1 p.2) (hπ : Continuous π)
    (hA : Continuous A) (ε T : ℝ) : IsOpen (angleTube Φ π A ε T) := by
  have hc : Continuous fun p : X × ℝ =>
      (π (Φ p.2 p.1)).1 - ((A p.2 : ℝ) : AddCircle (1 : ℝ)) :=
    (continuous_fst.comp (hπ.comp (hΦ.comp (continuous_snd.prodMk continuous_fst)))).sub
      ((AddCircle.continuous_mk' (1 : ℝ)).comp (hA.comp continuous_snd))
  rw [isOpen_iff_eventually]
  intro z hz
  exact isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (y : X) (t : ℝ) => (π (Φ t y)).1 - ((A t : ℝ) : AddCircle (1 : ℝ)) ∈ nearZero ε)
    fun t ht => ((isOpen_nearZero ε).preimage hc).mem_nhds (hz t ht)

omit [TopologicalSpace X] in
theorem angleTube_mono {ε ε' T T' : ℝ} (hε : ε ≤ ε') (hT : T' ≤ T) :
    angleTube Φ π A ε T ⊆ angleTube Φ π A ε' T' :=
  fun _ hz t ht => nearZero_mono hε (hz t ⟨ht.1, ht.2.trans hT⟩)

omit [TopologicalSpace X] in
theorem mem_angleTube_of_eq {z : X} {ε T : ℝ} (hε : 0 < ε)
    (h : ∀ t, (π (Φ t z)).1 = ((A t : ℝ) : AddCircle (1 : ℝ))) : z ∈ angleTube Φ π A ε T :=
  fun t _ => ⟨0, ⟨by linarith, hε⟩, by rw [h t, sub_self]; rfl⟩

end Tube

theorem periodicArc_sub {a b y s ε : ℝ} (hy : y ∈ periodicArc a b) (hs : |s| < ε) :
    y - s ∈ periodicArc (a - ε) (b + ε) := by
  obtain ⟨k, hk⟩ := hy
  obtain ⟨s1, s2⟩ := abs_lt.1 hs
  exact ⟨k, ⟨by linarith [hk.1], by linarith [hk.2]⟩⟩

theorem periodicArc_add {a b y s ε : ℝ} (hy : y ∈ periodicArc (a + ε) (b - ε)) (hs : |s| < ε) :
    y + s ∈ periodicArc a b := by
  obtain ⟨k, hk⟩ := hy
  obtain ⟨s1, s2⟩ := abs_lt.1 hs
  exact ⟨k, ⟨by linarith [hk.1], by linarith [hk.2]⟩⟩

/-- A pointer state whose angle is `y + s`: it rests iff `y + s` is in the resting arc, and
displays iff `y + s` is in the displaying arc. -/
theorem ready_display_iff {q : KTorus} {y : ℝ} (hq : q.1 = ((y : ℝ) : AddCircle (1 : ℝ))) :
    (q ∈ readyArc 2 ↔ y ∈ periodicArc 0 (1 / 6))
      ∧ (q ∈ displayArc ↔ y ∈ periodicArc (1 / 3) (5 / 6)) := by
  have hrep : rep netTheta.1 = 1 / 12 := rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  have e : q.1 = netTheta.1 + ((y - 1 / 12 : ℝ) : CircleFibre) := by
    rw [hq]
    show _ = ((1 / 12 : ℝ) : AddCircle (1 : ℝ)) + ((y - 1 / 12 : ℝ) : AddCircle (1 : ℝ))
    rw [← AddCircle.coe_add]
    congr 1
    ring
  have ey : rep netTheta.1 + (y - 1 / 12) = y := by rw [hrep]; ring
  constructor
  · show rep q.1 ∈ Ioc (0 : ℝ) (shearWidth 2) ↔ _
    rw [shearWidth_two, e, rep_add_coe_mem_Ioc_iff netTheta.1 (y - 1 / 12) le_rfl (by norm_num),
      ey]
  · show rep q.1 ∈ Ioc (2 * shearWidth 2) (1 - shearWidth 2) ↔ _
    rw [shearWidth_two, show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num,
      show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, e,
      rep_add_coe_mem_Ioc_iff netTheta.1 (y - 1 / 12) (by norm_num) (by norm_num), ey]

/-- Ticks are carried along an implication of the resting and of the displaying sets. -/
theorem HasTicks.imp {X Y : Type*} {rest disp : Set X} {rest' disp' : Set Y} {γ : ℝ → X}
    {γ' : ℝ → Y} {T : ℝ}
    (h : ∀ t, 0 ≤ t → t ≤ T → (γ t ∈ rest → γ' t ∈ rest') ∧ (γ t ∈ disp → γ' t ∈ disp'))
    {n : ℕ} (hn : HasTicks rest disp γ T n) : HasTicks rest' disp' γ' T n := by
  obtain ⟨a, b, h1, h2⟩ := hn
  refine ⟨a, b, fun i hi => ?_, h2⟩
  obtain ⟨ha, hab, hb, hr, hd⟩ := h1 i hi
  exact ⟨ha, hab, hb, (h (a i) ha (hab.le.trans hb)).1 hr, (h (b i) (ha.trans hab.le) hb).2 hd⟩

/-- A history whose number of ticks is bounded has a count. -/
theorem exists_isTickCount_of_not_hasTicks {X : Type*} {rest disp : Set X} {γ : ℝ → X} {T : ℝ}
    {M : ℕ} (h : ¬ HasTicks rest disp γ T (M + 1)) :
    ∃ N, N ≤ M ∧ IsTickCount rest disp γ T N := by
  classical
  have hex : ∃ n, ¬ HasTicks rest disp γ T (n + 1) := ⟨M, h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0]
    exact hasTicks_zero _ _ _ _
  · have hm := Nat.find_min hex (Nat.sub_lt h0 one_pos)
    rw [not_not] at hm
    have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [e] at hm
    exact hm

theorem card_tickIndices_shrunk_ge {Δ : ℝ} :
    Δ - 7 / 24 ≤ ((tickIndices (1 / 6 - 1 / 24) (1 / 3 + 1 / 24) (1 / 12) Δ).card : ℝ) := by
  rw [card_tickIndices]
  have h0 : ⌈(1 / 12 : ℝ) - (1 / 6 - 1 / 24)⌉ = 0 := by
    rw [Int.ceil_eq_iff]
    constructor <;> norm_num
  rw [h0, sub_zero]
  have h1 := Int.le_ceil ((1 / 12 : ℝ) + Δ - (1 / 3 + 1 / 24))
  have h2 : ((⌈(1 / 12 : ℝ) + Δ - (1 / 3 + 1 / 24)⌉ : ℤ) : ℝ)
      ≤ ((⌈(1 / 12 : ℝ) + Δ - (1 / 3 + 1 / 24)⌉.toNat : ℕ) : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  linarith

theorem card_tickIndices_enlarged_le {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ((tickIndices (1 / 6 + 1 / 24) (1 / 3 - 1 / 24) (1 / 12) Δ).card : ℝ) ≤ Δ + 19 / 24 := by
  rw [card_tickIndices]
  have h0 : ⌈(1 / 12 : ℝ) - (1 / 6 + 1 / 24)⌉ = 0 := by
    rw [Int.ceil_eq_iff]
    constructor <;> norm_num
  rw [h0, sub_zero]
  have hm0 : 0 ≤ ⌈(1 / 12 : ℝ) + Δ - (1 / 3 - 1 / 24)⌉ := by
    have : ((-1 : ℤ) : ℝ) < (1 / 12 : ℝ) + Δ - (1 / 3 - 1 / 24) := by
      push_cast
      linarith
    have h1 := Int.lt_ceil.2 this
    omega
  have hcast : ((⌈(1 / 12 : ℝ) + Δ - (1 / 3 - 1 / 24)⌉.toNat : ℕ) : ℝ)
      = (⌈(1 / 12 : ℝ) + Δ - (1 / 3 - 1 / 24)⌉ : ℝ) := by
    have := Int.toNat_of_nonneg hm0
    exact_mod_cast this
  rw [hcast]
  have h2 := Int.ceil_lt_add_one ((1 / 12 : ℝ) + Δ - (1 / 3 - 1 / 24))
  linarith

section TubeCount

variable {X : Type*} {Φ : ℝ → X → X} {π : X → KTorus} {A : ℝ → ℝ}

/-- ★★★ **A count from every start of a tube.** Let the angle `A` be continuous, monotone and
start at `1/12`. From every start whose pointer stays within `1/24` of `A` up to `Tm`, at every
flow time `T` of `[0, Tm]` the pointer has a tick count, and it is within `1` of `A T − 1/12`. -/
theorem angleTube_count (hAc : Continuous A) (hAm : Monotone A) (hA0 : A 0 = 1 / 12) {Tm : ℝ}
    {z : X} (hz : z ∈ angleTube Φ π A (1 / 24) Tm) {T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ Tm) :
    ∃ N : ℕ, IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc}
        (fun s => Φ s z) T N ∧ |(N : ℝ) - (A T - 1 / 12)| ≤ 1 := by
  have hs : ∀ t, 0 ≤ t → t ≤ T → ∃ s : ℝ, |s| < 1 / 24
      ∧ (π (Φ t z)).1 = ((A t + s : ℝ) : AddCircle (1 : ℝ)) := fun t h0 h1 => by
    obtain ⟨s, hs, hsq⟩ := hz t ⟨h0, h1.trans hT⟩
    refine ⟨s, abs_lt.2 hs, ?_⟩
    rw [AddCircle.coe_add, hsq]
    abel
  have hΔ : 0 ≤ A T - 1 / 12 := by
    have := hAm hT0
    linarith
  have hup := isTickCount_line (x := A) (x₀ := 1 / 12) (Δ := A T - 1 / 12)
    (r1 := 0 - 1 / 24) (r2 := 1 / 6 + 1 / 24) (p1 := 1 / 3 - 1 / 24) (p2 := 5 / 6 + 1 / 24)
    hAc.continuousOn (hAm.monotoneOn _) hT0 hA0 (by ring) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hlo := isTickCount_line (x := A) (x₀ := 1 / 12) (Δ := A T - 1 / 12)
    (r1 := 0 + 1 / 24) (r2 := 1 / 6 - 1 / 24) (p1 := 1 / 3 + 1 / 24) (p2 := 5 / 6 - 1 / 24)
    hAc.continuousOn (hAm.monotoneOn _) hT0 hA0 (by ring) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hnot : ¬ HasTicks {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc}
      (fun s => Φ s z) T ((tickIndices (1 / 6 + 1 / 24) (1 / 3 - 1 / 24) (1 / 12)
        (A T - 1 / 12)).card + 1) := fun h =>
    hup.2 (h.imp fun t h0 h1 => by
      obtain ⟨s, hs, hq⟩ := hs t h0 h1
      obtain ⟨r1, r2⟩ := ready_display_iff hq
      constructor
      · intro hr
        have := periodicArc_sub (r1.1 hr) hs
        rwa [add_sub_cancel_right] at this
      · intro hd
        have := periodicArc_sub (r2.1 hd) hs
        rwa [add_sub_cancel_right] at this)
  obtain ⟨N, hNle, hN⟩ := exists_isTickCount_of_not_hasTicks hnot
  have hge : (tickIndices (1 / 6 - 1 / 24) (1 / 3 + 1 / 24) (1 / 12) (A T - 1 / 12)).card ≤ N := by
    by_contra hc
    rw [not_le] at hc
    refine hN.2 ((hlo.1.imp fun t h0 h1 => ?_).mono_count hc)
    obtain ⟨s, hs, hq⟩ := hs t h0 h1
    obtain ⟨r1, r2⟩ := ready_display_iff hq
    exact ⟨fun hr => r1.2 (periodicArc_add hr hs), fun hd => r2.2 (periodicArc_add hd hs)⟩
  refine ⟨N, hN, ?_⟩
  have u1 := card_tickIndices_enlarged_le hΔ
  have u2 := card_tickIndices_shrunk_ge (Δ := A T - 1 / 12)
  have c1 : (N : ℝ) ≤ ((tickIndices (1 / 6 + 1 / 24) (1 / 3 - 1 / 24) (1 / 12)
      (A T - 1 / 12)).card : ℝ) := by exact_mod_cast hNle
  have c2 : ((tickIndices (1 / 6 - 1 / 24) (1 / 3 + 1 / 24) (1 / 12)
      (A T - 1 / 12)).card : ℝ) ≤ N := by exact_mod_cast hge
  rw [abs_le]
  constructor <;> linarith

/-- ★★ **The first display from every start of a tube.** Let `A` be monotone from `1/12`. From
every start whose pointer stays within `ε ≤ 1/24` of `A` up to `Tm`: if `A` is at most
`1/3 − ε` at `tlo` and between `1/3 + ε` and `5/6 − ε` at `thi ≤ Tm`, the pointer first displays
between `tlo` and `thi`. -/
theorem angleTube_firstDisplay (hAm : Monotone A) (hA0 : A 0 = 1 / 12) {ε Tm : ℝ}
    (hε : ε ≤ 1 / 24) {z : X} (hz : z ∈ angleTube Φ π A ε Tm) {tlo thi : ℝ} (h0 : 0 ≤ tlo)
    (hlt : tlo ≤ thi) (hTm : thi ≤ Tm) (hlo : A tlo ≤ 1 / 3 - ε) (hhi1 : 1 / 3 + ε ≤ A thi)
    (hhi2 : A thi ≤ 5 / 6 - ε) :
    tlo ≤ sInf {u : ℝ | 0 ≤ u ∧ π (Φ u z) ∈ displayArc}
      ∧ sInf {u : ℝ | 0 ≤ u ∧ π (Φ u z) ∈ displayArc} ≤ thi := by
  have hs : ∀ t, 0 ≤ t → t ≤ Tm → ∃ s : ℝ, |s| < ε
      ∧ (π (Φ t z)).1 = ((A t + s : ℝ) : AddCircle (1 : ℝ)) := fun t h0 h1 => by
    obtain ⟨s, hs, hsq⟩ := hz t ⟨h0, h1⟩
    refine ⟨s, abs_lt.2 hs, ?_⟩
    rw [AddCircle.coe_add, hsq]
    abel
  have hmem : thi ∈ {u : ℝ | 0 ≤ u ∧ π (Φ u z) ∈ displayArc} := by
    refine ⟨h0.trans hlt, ?_⟩
    obtain ⟨s, hs, hq⟩ := hs thi (h0.trans hlt) hTm
    obtain ⟨s1, s2⟩ := abs_lt.1 hs
    exact (ready_display_iff hq).2.2 ⟨0, ⟨by simp only [Int.cast_zero]; linarith,
      by simp only [Int.cast_zero]; linarith⟩⟩
  refine ⟨le_csInf ⟨_, hmem⟩ fun u hu => ?_, csInf_le ⟨0, fun _ hu => hu.1⟩ hmem⟩
  by_contra hc
  rw [not_le] at hc
  obtain ⟨s, hs, hq⟩ := hs u hu.1 (hc.le.trans (hlt.trans hTm))
  obtain ⟨s1, s2⟩ := abs_lt.1 hs
  obtain ⟨k, hk1, hk2⟩ := (ready_display_iff hq).2.1 hu.2
  have a1 : A u ≤ A tlo := hAm hc.le
  have a2 : 1 / 12 ≤ A u := by
    have := hAm hu.1
    linarith
  have b1 : ((-1 : ℤ) : ℝ) < (k : ℝ) := by
    push_cast
    linarith
  have b2 : (k : ℝ) < ((0 : ℤ) : ℝ) := by
    push_cast
    linarith
  have b3 : (-1 : ℤ) < k := by exact_mod_cast b1
  have b4 : k < 0 := by exact_mod_cast b2
  omega

end TubeCount

/-! ### The rotor run from an open set of starts -/

theorem monotone_sigPos (μ : ℝ) : Monotone (sigPos μ) := fun a b h => by
  have hm : (∫ u in (0 : ℝ)..a, sigWk μ u) ≤ ∫ u in (0 : ℝ)..b, sigWk μ u :=
    monotone_primitive_zero (contDiff_sigWk μ).continuous (fun _ => arcWindow_nonneg _ _ _ _) h
  unfold sigPos
  linarith

theorem sigPos_zero (μ : ℝ) : sigPos μ 0 = 1 / 12 := by
  unfold sigPos
  rw [intervalIntegral.integral_same, mul_zero, add_zero]

theorem continuous_latAng (r μ : ℝ) : Continuous (latAng r μ) :=
  continuous_const.add (continuous_const.mul (continuous_primitive_zero (continuous_latInt μ)))

theorem monotone_latAng {r : ℝ} (hr : 0 ≤ r) (μ : ℝ) : Monotone (latAng r μ) := fun a b h => by
  have hm : (∫ u in (0 : ℝ)..a, latW (arrAng μ u)) ≤ ∫ u in (0 : ℝ)..b, latW (arrAng μ u) :=
    monotone_primitive_zero (continuous_latInt μ) (fun _ => arcWindow_nonneg _ _ _ _) h
  unfold latAng
  nlinarith

theorem latAng_zero (r μ : ℝ) : latAng r μ 0 = 1 / 12 := by
  unfold latAng
  rw [intervalIntegral.integral_same, mul_zero, add_zero]

/-- The tube of pointer `i` of the rotor arena about the angle `A`. -/
def rotTube (R ρ : ℝ) (i : Fin 13) (A : ℝ → ℝ) (ε : ℝ) : Set (Tower 0 12) :=
  angleTube (rotDyn R ρ).flow (fun y : Tower 0 12 => towerPointers 0 12 y i) A ε 1

theorem isOpen_rotTube (R ρ : ℝ) (i : Fin 13) {A : ℝ → ℝ} (hA : Continuous A) (ε : ℝ) :
    IsOpen (rotTube R ρ i A ε) :=
  isOpen_angleTube (rotRead R ρ).continuous_flow (continuous_towerPointers 0 12 i) hA ε 1

theorem rotStart_mem_rotTube (R ρ : ℝ) (x : CPN 1) (i : Fin 13) {A : ℝ → ℝ}
    (hi : rotA R ρ i = A) {ε : ℝ} (hε : 0 < ε) : rotStart R ρ x ∈ rotTube R ρ i A ε :=
  mem_angleTube_of_eq hε fun t => by
    rw [← hi]
    exact congrArg Prod.fst (rot_pointers R ρ x t i)

/-- ★★ **`A`'s count at a signal's first display, from every start of two tubes**: within `2`
of `R` times the prepared start's first display. -/
theorem open_emit_count {R ρ : ℝ} (hR : 80 ≤ R) (i : Fin 13) {μ : ℝ} (hμ0 : 1 / 10 ≤ μ)
    (hμ1 : μ ≤ 3 / 10) {z : Tower 0 12} (hz : z ∈ rotTube R ρ i (sigPos μ) (2 / R))
    (hzc : z ∈ rotTube R ρ 1 (fun t => 1 / 12 + R * t) (1 / 24)) :
    ∃ n : ℕ, z ∈ (rotRead R ρ).semantics.event
        (TickReadout.startFact 1 ((rotRead R ρ).firstDisplay i z) n)
      ∧ |(n : ℝ) - R * (μ + sigLam + 1 / 8)| ≤ 2 := by
  obtain ⟨l0, l1⟩ := sigLam_bounds
  have hR0 : 0 < R := by linarith
  have hinv : 1 / R ≤ 1 / 80 := one_div_le_one_div_of_le (by norm_num) hR
  have hinv0 : 0 < 1 / R := by positivity
  have e2 : 2 / R = 2 * (1 / R) := by ring
  have hA : ∀ t : ℝ, μ + 1 / 100 ≤ t → t ≤ μ + 59 / 100 →
      sigPos μ t = 1 / 12 + 2 * (t - μ - sigLam) := fun t h1 h2 => by
    rw [sigPos_eq (by linarith) (by linarith), sigJ_linear (by linarith) (by linarith)]
  obtain ⟨f1, f2⟩ := angleTube_firstDisplay (Φ := (rotDyn R ρ).flow)
    (π := fun y : Tower 0 12 => towerPointers 0 12 y i) (monotone_sigPos μ) (sigPos_zero μ)
    (ε := 2 / R) (Tm := 1) (by rw [e2]; linarith) hz
    (tlo := μ + sigLam + 1 / 8 - 1 / R) (thi := μ + sigLam + 1 / 8 + 1 / R)
    (by linarith) (by linarith) (by linarith)
    (by rw [hA _ (by linarith) (by linarith), e2]; linarith)
    (by rw [hA _ (by linarith) (by linarith), e2]; linarith)
    (by rw [hA _ (by linarith) (by linarith), e2]; linarith)
  have g1 : μ + sigLam + 1 / 8 - 1 / R ≤ (rotRead R ρ).firstDisplay i z := f1
  have g2 : (rotRead R ρ).firstDisplay i z ≤ μ + sigLam + 1 / 8 + 1 / R := f2
  obtain ⟨n, hn, hn'⟩ := angleTube_count (Φ := (rotDyn R ρ).flow)
    (π := fun y : Tower 0 12 => towerPointers 0 12 y 1) (A := fun t => 1 / 12 + R * t)
    (by fun_prop) (fun a b h => by
      have := mul_le_mul_of_nonneg_left h hR0.le
      show 1 / 12 + R * a ≤ 1 / 12 + R * b
      linarith) (by norm_num) hzc
    (T := (rotRead R ρ).firstDisplay i z) (by linarith) (by linarith)
  refine ⟨n, ((rotRead R ρ).mem_event_startFact 1 _ _ _).2 hn, ?_⟩
  have hn2 : |(n : ℝ) - R * (rotRead R ρ).firstDisplay i z| ≤ 1 := by
    have e : (1 / 12 + R * (rotRead R ρ).firstDisplay i z - 1 / 12 : ℝ)
        = R * (rotRead R ρ).firstDisplay i z := by ring
    rw [← e]
    exact hn'
  have hRR : R * (1 / R) = 1 := by field_simp
  have b1 := mul_le_mul_of_nonneg_left g1 hR0.le
  have b2 := mul_le_mul_of_nonneg_left g2 hR0.le
  rw [abs_le] at hn2 ⊢
  constructor <;> nlinarith

/-- ★★ **A latched clock's count from every start of its tube**: at every flow time of the
prepared start's holding interval, within `1` of the rate times the arrival time plus the
constant. -/
theorem open_held_count {R ρ r : ℝ} (hr : 0 ≤ r) (i : Fin 13) {μ : ℝ} (hμ0 : 1 / 10 ≤ μ)
    (hμ1 : μ ≤ 3 / 10) {z : Tower 0 12} (hz : z ∈ rotTube R ρ i (latAng r μ) (1 / 24)) {T : ℝ}
    (h1 : sigT μ + 1 / 6 ≤ T) (h2 : T ≤ μ + 59 / 100) :
    ∃ m : ℕ, z ∈ (rotRead R ρ).semantics.event (TickReadout.startFact i T m)
      ∧ |(m : ℝ) - r * (sigT μ + latK0)| ≤ 1 := by
  obtain ⟨l0, l1⟩ := sigLam_bounds
  have hT0 : 0 ≤ sigT μ := by unfold sigT; linarith
  obtain ⟨m, hm, hm'⟩ := angleTube_count (Φ := (rotDyn R ρ).flow)
    (π := fun y : Tower 0 12 => towerPointers 0 12 y i) (continuous_latAng r μ)
    (monotone_latAng hr μ) (latAng_zero r μ) hz (T := T) (by linarith) (by linarith)
  refine ⟨m, ((rotRead R ρ).mem_event_startFact i T _ _).2 hm, ?_⟩
  have e : latAng r μ T - 1 / 12 = r * (sigT μ + latK0) := by
    rw [← latD_hold hμ0 hμ1 h1 h2]
    unfold latAng latD
    ring
  rw [← e]
  exact hm'

/-- The prediction for the third signal, from counts within `2` and `1` of an affine law. -/
theorem rot_predict_three_open {R ρ c : ℝ} (hR : 80 ≤ R) (hρ : 0 ≤ ρ) {n m : Fin 3 → ℕ}
    (keyn : ∀ k : Fin 3, |(n k : ℝ) - R * (((k : ℕ) + 1) / 10 + sigLam + 1 / 8)| ≤ 2)
    (key : ∀ k : Fin 3, |(m k : ℝ) - (4 * ρ / 3 * (R * (((k : ℕ) + 1) / 10 + sigLam + 1 / 8))
      + c)| ≤ 1) :
    |predictCount (n 0) (n 1) (m 0) (m 1) (n 2) - m 2| ≤ 6 * (2 + 16 * ρ / 3) := by
  have w0 : ((((0 : Fin 3) : ℕ) : ℝ) + 1) / 10 + sigLam + 1 / 8 = sigLam + 9 / 40 := by
    norm_num; ring
  have w1 : ((((1 : Fin 3) : ℕ) : ℝ) + 1) / 10 + sigLam + 1 / 8 = sigLam + 13 / 40 := by
    norm_num; ring
  have w2 : ((((2 : Fin 3) : ℕ) : ℝ) + 1) / 10 + sigLam + 1 / 8 = sigLam + 17 / 40 := by
    norm_num; ring
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have n0 := keyn 0
  have n1 := keyn 1
  have n2 := keyn 2
  rw [w0] at k0 n0
  rw [w1] at k1 n1
  rw [w2] at k2 n2
  have d1 : sigLam + 13 / 40 - (sigLam + 9 / 40) = 1 / 10 := by ring
  have d2 : sigLam + 17 / 40 - (sigLam + 9 / 40) = 2 / 10 := by ring
  have hb := abs_predictCount_sub_le_scaled (a := 4 * ρ / 3) (c := c)
    (δ := 2) (δ' := 1) (N := R) (w₁ := sigLam + 9 / 40) (w₂ := sigLam + 13 / 40)
    (w := sigLam + 17 / 40) (by positivity) (by norm_num) zero_le_one (by linarith)
    (by rw [d1, abs_of_pos (by norm_num)]; linarith) (by linarith) n0 n1 n2 k0 k1 k2
  have h3 : (2 + 2 * |(2 / 10 : ℝ)| / |(1 / 10 : ℝ)|) = 6 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 10), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    norm_num
  rw [d1, d2, h3] at hb
  linarith

/-- **The open set of starts**: the tubes of the three signals, of `A`'s clock and of the three
latched clocks about the prepared run's angles. -/
def rotOpen (R ρ : ℝ) : Set (Tower 0 12) :=
  ((⋂ k : Fin 3, rotTube R ρ ⟨4 + k, by omega⟩ (sigPos (((k : ℕ) + 1) / 10)) (2 / R))
    ∩ rotTube R ρ 1 (fun t => 1 / 12 + R * t) (1 / 24))
    ∩ ⋂ k : Fin 3, rotTube R ρ ⟨10 + k, by omega⟩ (latAng (ρ * R) (((k : ℕ) + 1) / 10)) (1 / 24)

theorem isOpen_rotOpen (R ρ : ℝ) : IsOpen (rotOpen R ρ) :=
  ((isOpen_iInter_of_finite fun _ => isOpen_rotTube R ρ _ (continuous_sigPos _) _).inter
    (isOpen_rotTube R ρ 1 (by fun_prop) _)).inter
    (isOpen_iInter_of_finite fun _ => isOpen_rotTube R ρ _ (continuous_latAng _ _) _)

theorem rotStart_mem_rotOpen {R ρ : ℝ} (hR : 0 < R) (x : CPN 1) :
    rotStart R ρ x ∈ rotOpen R ρ := by
  refine ⟨⟨Set.mem_iInter.2 fun k => ?_, rotStart_mem_rotTube R ρ x 1 rfl (by norm_num)⟩,
    Set.mem_iInter.2 fun k => ?_⟩
  · refine rotStart_mem_rotTube R ρ x _ ?_ (by positivity)
    fin_cases k
    · show sigPos (1 / 10) = sigPos (((0 : ℕ) + 1) / 10)
      norm_num
    · show sigPos (2 / 10) = sigPos (((1 : ℕ) + 1) / 10)
      norm_num
    · show sigPos (3 / 10) = sigPos (((2 : ℕ) + 1) / 10)
      norm_num
  · refine rotStart_mem_rotTube R ρ x _ ?_ (by norm_num)
    fin_cases k
    · show latAng (ρ * R) (1 / 10) = latAng (ρ * R) (((0 : ℕ) + 1) / 10)
      norm_num
    · show latAng (ρ * R) (2 / 10) = latAng (ρ * R) (((1 : ℕ) + 1) / 10)
      norm_num
    · show latAng (ρ * R) (3 / 10) = latAng (ρ * R) (((2 : ℕ) + 1) / 10)
      norm_num

/-- ★★★ **The rotor run from an open set of starts of non-zero volume.** For `R ≥ 80` there is
an open set of the arena, of non-zero symplectic volume and containing the prepared start, from
every start `z` of which: for any three flow times `T k` in the prepared start's holding
intervals there are counts `n k` of `A`'s clock **at `z`'s own first display of the `k`-th
signal** and counts `m k` of the `k`-th latched clock at `T k`, all recorded facts of `z`'s run,
such that `m 2`, predicted from the first two signals, is within `6 (2 + 16ρ/3)` of the
recorded one. -/
theorem rotor_signal_open {R ρ : ℝ} (hR : 80 ≤ R) (hρ : 0 ≤ ρ) (x : CPN 1) :
    IsOpen (rotOpen R ρ) ∧ rotStart R ρ x ∈ rotOpen R ρ ∧ 0 < towerVolume 0 12 (rotOpen R ρ)
      ∧ ∀ z ∈ rotOpen R ρ, ∀ T : Fin 3 → ℝ,
        (∀ k : Fin 3, sigT (((k : ℕ) + 1) / 10) + 1 / 6 ≤ T k
          ∧ T k ≤ ((k : ℕ) + 1) / 10 + 59 / 100) →
        ∃ n m : Fin 3 → ℕ,
          (∀ k : Fin 3, z ∈ (rotRead R ρ).semantics.event
            (TickReadout.startFact 1 ((rotRead R ρ).firstDisplay ⟨4 + k, by omega⟩ z) (n k)))
          ∧ (∀ k : Fin 3, z ∈ (rotRead R ρ).semantics.event
            (TickReadout.startFact ⟨10 + k, by omega⟩ (T k) (m k)))
          ∧ |predictCount (n 0) (n 1) (m 0) (m 1) (n 2) - m 2| ≤ 6 * (2 + 16 * ρ / 3) := by
  have hR0 : 0 < R := by linarith
  have hstart := rotStart_mem_rotOpen (ρ := ρ) hR0 x
  refine ⟨isOpen_rotOpen R ρ, hstart, (isOpen_rotOpen R ρ).measure_pos _ ⟨_, hstart⟩,
    fun z hz T hT => ?_⟩
  obtain ⟨⟨hz1, hzc⟩, hz2⟩ := hz
  have hk : ∀ k : Fin 3, (1 : ℝ) / 10 ≤ ((k : ℕ) + 1) / 10 ∧ (((k : ℕ) : ℝ) + 1) / 10 ≤ 3 / 10 :=
    fun k => by
      have h2 : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 k.2
      have h0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith
  choose n hn hn' using fun k : Fin 3 =>
    open_emit_count hR ⟨4 + k, by omega⟩ (hk k).1 (hk k).2 (Set.mem_iInter.1 hz1 k) hzc
  choose m hm hm' using fun k : Fin 3 =>
    open_held_count (mul_nonneg hρ hR0.le) ⟨10 + k, by omega⟩ (hk k).1 (hk k).2
      (Set.mem_iInter.1 hz2 k) (hT k).1 (hT k).2
  refine ⟨n, m, hn, hm, rot_predict_three_open (c := ρ * R * (latK0 - 1 / 30)) hR hρ hn'
    fun k => ?_⟩
  have h := hm' k
  rwa [show 4 * ρ / 3 * (R * (((k : ℕ) + 1) / 10 + sigLam + 1 / 8)) + ρ * R * (latK0 - 1 / 30)
    = ρ * R * (sigT (((k : ℕ) + 1) / 10) + latK0) by unfold sigT; ring]

/-! ### No count is held for good -/

/-- ★★★ **No pointer of the rotor arena stops for good after moving.** For any time step `τ`
and any pointer: for almost every start, if the pointer's state is the same at all the flow
times `k τ` from some `k` on, that state is its starting state. So a latched clock that has
advanced does not stay stopped for ever, outside a set of starts of volume zero. -/
theorem rot_no_stop_for_good (R ρ τ : ℝ) (i : Fin 13) :
    ∀ᵐ z ∂towerVolume 0 12, ∀ y : KTorus,
      (∀ᶠ k in atTop, towerPointers 0 12 ((rotFlow R ρ 12 τ)^[k] z) i = y)
        → y = towerPointers 0 12 z i :=
  tower_ae_eq_of_eventually_eq
    (contMDiff_cascadeEnergy (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic
      contDiff_rampF 12) τ (continuous_towerPointers 0 12 i)

end CSD.RecordLayer

end
