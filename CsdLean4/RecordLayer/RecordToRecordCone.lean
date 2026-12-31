/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordConeOrder
public import CsdLean4.RecordLayer.CausalRecordNetwork
public import CsdLean4.RecordLayer.DiracPointerThreshold

/-!
# A remote apparatus's setting, and one record after another, against the cone

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), item M2 of
`specs/lorentzian-causality-programme.md` §7; BACKLOG #449. It continues
`RecordLayer/RecordConeOrder.lean` (UD-544), whose intervention was a kick on the carrier.
No new assumption.

## A remote apparatus as a term of the energy (M2 (a))

An apparatus at a place is a term `W` of the carrier's energy supported on the sites near
that place; its setting is which `W`. For the lattice Dirac field of any Clifford family on
the torus, with `W` Hermitian and supported within `ρ` of the site `c`:

* ★★★ `norm_heisenbergFlow_remote_term_torus_le` — an observable `D` on the site `x` evolves
  under `H + W` as under `H`, within
  `2 ‖D‖ ‖W‖ exp(−λ (siteDist c x − ρ) + 2|J| sinh(λ) t) · t`, for every `λ ≥ 0`;
* ★★★ `abs_arenaObs_two_settings_torus_le` — **two settings `W`, `W'` of the remote
  apparatus**: a reading at `x` after the flow time `t` differs between them by at most
  `2 ‖D‖ (‖W‖ + ‖W'‖) exp(−λ (siteDist c x − ρ) + 2|J| sinh(λ) t) · t`;
* ★★★ `abs_arenaObs_two_settings_outside_cone` — outside the cone by a margin `m`, at most
  `2 ‖D‖ (‖W‖ + ‖W'‖) e^{−λ m} t`;
* ★★ `abs_integral_two_settings_outside_cone` — a pointer's displacement `∫₀ᵗ ⟨D⟩` differs
  between the two settings by at most that bound times `t`.

So the other wing's operation may be the whole coupling of an apparatus with any setting,
not only a kick: outside the cone, up to the tail, the reading here is the same for every
setting there.

## One record after another, in the record network (M2 (b))

`RecordLayer/CausalRecordNetwork.lean` has four pointers on one carrier with one energy.
Pointer `A`'s display opens a window `b`; while it is open the carrier moves by `C₀`, at the
rate `c b`; pointer `B` is driven by the carrier's observable `G_B`. On the fibres of that
module the run is in closed form, and the carrier's motion is `exp(−i τ C₀)` at the clock
`τ = c ∫ b`.

* `RecordNet.continuous_window_angle`; ★★ `RecordNet.clock_mem_Icc` — with `c ≥ 0` and
  `0 ≤ b ≤ b_max`: if the window is shut before the time `s`, the clock at `t ≥ s` is between
  `0` and `c b_max (t − s)`;
* ★★ `RecordNet.abs_shift_le_of_not_reached` — if the carrier released from `x` reads at most
  `η` on `G` up to the clock `τ₀`, and the clock stays in `[0, τ₀]`, a pointer driven by `G`
  is displaced by at most `|ζ| η t`;
* ★★★ `RecordNet.not_display_B_before_cone` — **`B` has no record before the cone of `A`'s
  record reaches it**: if `A` has not displayed before `s`, the carrier released from the
  start reads at most `η` at `B`'s detector up to the clock `τ₀`, `c b_max (t − s) ≤ τ₀`,
  and `|ζ_B| η t < 1/6`, then `B` is not displaying at `t`;
* ★★★ `RecordNet.record_B_inside_cone_of_A` — the same read the other way: **if `B` displays
  at `t`, the released carrier's clock since `A`'s record exceeds `τ₀`**:
  `τ₀ < c b_max (t − s)` for every `s` before which `A` had not displayed.

**Reading with the torus.** If the carrier's energy `C₀` is the lattice Dirac energy, `B`'s
detector is on the site `x` and the start is confined within `ρ` of the site `c`, the
weighted bound gives `η` of order `e^{−λ m}` up to the clock
`τ₀ = (siteDist c x − ρ − m)/v_λ`. Then `record_B_inside_cone_of_A` says
`siteDist c x − ρ − m < v_λ c b_max (t − s)`: the event of `B`'s record is in the cone of
the event of `A`'s record, the cone's speed being `v_λ c b_max` and its opening `ρ + m`.

## Exact scope

* **Part (a) is a bound with a tail**, linear in the flow time and in `‖W‖ + ‖W'‖`. The
  apparatus is a constant term of the carrier's energy: on the fibre where its pointer does
  not act back. A pointer off the fibre makes the term depend on time, which is not treated.
* **Part (b) is on the fibres of `CausalRecordNetwork.lean`**, where the four profiles
  vanish and the carrier starts with `⟨C₀⟩ = 0`.
* **The hypothesis "the released carrier reads at most `η` at the detector up to the clock
  `τ₀`" is not derived here for the torus.** The record network's carrier is indexed by
  `Fin (N + 1)`; the weighted bound of `RecordLayer/TorusRoundCone.lean` is on the torus's
  own index. The paragraph "Reading with the torus" is what the two give together once the
  carrier is identified with the lattice's; that identification is not in this module.
  It is `RecordLayer/RecordNetworkOnLattice.lean` (UD-547),
  `diracNet_record_B_in_cone_of_A`.
* **The window's height and the release's strength enter the cone's speed.** `c b_max` is
  how fast the released carrier's clock runs against the flow time; it is supplied.
* **Done before, on rings, and more strongly.** `RecordLayer/UnifiedReleasedNotBefore.lean`
  (UD-307) and `RecordLayer/UnifiedReleasedTransit.lean` (BACKLOG #437) prove "the
  detector has counted `0` up to the event's time plus the return's transit" on every
  fibre and from any start, with a prepared packet as the instance. Part (b) here is the
  same argument on the fibres only, for the network of `CausalRecordNetwork.lean`.
* **One direction.** `B`'s record needs `A`'s cone to have reached it. That `B` does record
  once it has is `RecordLayer/CausalRecordNetworkRun.lean`'s, for its own carrier.
* **The order of flow times is supplied** (UA-7), as in `RecordConeOrder.lean`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #448,
#447; `specs/lorentzian-causality-programme.md` (§7 M2, §10);
`specs/unified-record-spacetime-plan.md` (UA-7, UA-20, UA-22, UD-544, UD-546);
`RecordLayer/RecordConeOrder.lean` (`siteDist`, `coordWeightAt`,
`abs_arenaObs_kick_sub_torus_le`); `RecordLayer/WeightedTransfer.lean`
(`norm_heisenbergFlow_sub_weighted_le`); `RecordLayer/CausalRecordNetwork.lean`
(`RecordNet`, `RecordNet.flow_start`, `RecordNet.heldBy_A_B`);
`RecordLayer/BellApparatusInArena.lean` (`abs_freeShift_two_settings_sub_le`, the same with
the factorial bound); `RecordLayer/AdaptiveNoSignalling.lean` (the exact statement for two
factors); `RecordLayer/DiracPointerThreshold.lean` (`pshift_notMem_displayArc`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Matrix NormedSpace MeasureTheory Projectivization
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

/-! ### A remote apparatus as a term of the energy -/

section Torus

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★★★ **A term of the energy near `c` moves an observable at `x` by at most the weighted
tail.** -/
theorem norm_heisenbergFlow_remote_term_torus_le (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {Y : Set (ι → ZMod L)}
    {D W : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ} (hD : SiteSuppG Prod.fst {x} D)
    (hWh : W.IsHermitian) (hW : SiteSuppG Prod.fst Y W) {lam ρ : ℝ} (hlam : 0 ≤ lam)
    (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) {t : ℝ} (ht : 0 ≤ t) :
    ‖heisenbergFlow ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + W)) t D
        - heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) t D‖
      ≤ 2 * ‖D‖ * ‖W‖
        * Real.exp (-lam * (siteDist L c x - ρ) + 2 * |J| * Real.sinh lam * t) * t := by
  obtain ⟨n, hn, hn1, hnx⟩ := exists_dir_coordWeightAt_eq c x
  have hH := latticeDiracHam_isHermitian (L := L) h J μ
  have hS : ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + W))ᴴ
      = -((-Complex.I) • (latticeDiracHam (L := L) α β J μ + W)) := by
    rw [Matrix.conjTranspose_smul, (hH.add hWh).eq]
    simp
    exact add_comm _ _
  have hS' : ((-Complex.I) • latticeDiracHam (L := L) α β J μ)ᴴ
      = -((-Complex.I) • latticeDiracHam (L := L) α β J μ) := by
    rw [Matrix.conjTranspose_smul, hH.eq]
    simp
  have hsum : (-Complex.I) • (latticeDiracHam (L := L) α β J μ + W)
      - (-Complex.I) • latticeDiracHam (L := L) α β J μ
        = ∑ _k : Unit, (-Complex.I) • W := by
    rw [smul_add, add_sub_cancel_left]
    simp
  have hWs : SiteSuppG Prod.fst Y ((-Complex.I) • W) := fun p q hne =>
    hW p q fun h0 => hne (by rw [Matrix.smul_apply, h0, smul_zero])
  have key := norm_heisenbergFlow_sub_weighted_le (κ := Unit) hS hS' hD
    (fun _ => (-Complex.I) • W) hsum (fun _ => Y) (fun _ => hWs)
    (fun _ => coordWeightAt L n c) (fun _ => lam) (fun _ => siteDist L c x) (fun _ => ρ)
    (fun _ => 2 * |J| * Real.sinh lam) (fun _ => hlam)
    (fun _ => mul_nonneg (by positivity) (Real.sinh_nonneg_iff.2 hlam))
    (fun _ p hp => by rw [Set.mem_singleton_iff.1 hp]; exact hnx.ge)
    (fun _ p hp => (coordWeightAt_le_siteDist hn1 c _).trans (hY _ hp)) ht
    (fun _ u hu _ => (norm_weighted_torus_propagator_le_sqrt (L := L) h J μ
      (axisLip_coordWeightAt hn c) (axisSep_coordWeightAt n c) hlam hu).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_sum_sinh_sq_le hn hn1 hlam) (by positivity)) hu)))
  simp only [Finset.univ_unique, Finset.sum_singleton, norm_neg_I_smul] at key
  exact key

/-- ★★★ **Two settings of a remote apparatus.** The carrier's energy is the lattice Dirac
energy plus a term near `c`, `W` or `W'`. A reading `D` on the site `x`, after the flow time
`t ≥ 0`, differs between the two by at most
`2 ‖D‖ (‖W‖ + ‖W'‖) exp(−λ (siteDist c x − ρ) + 2|J| sinh(λ) t) · t`. -/
theorem abs_arenaObs_two_settings_torus_le (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {Y : Set (ι → ZMod L)}
    {D W W' : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ}
    (hD : SiteSuppG Prod.fst {x} D) (hWh : W.IsHermitian) (hW : SiteSuppG Prod.fst Y W)
    (hWh' : W'.IsHermitian) (hW' : SiteSuppG Prod.fst Y W') {lam ρ : ℝ} (hlam : 0 ≤ lam)
    (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) {t : ℝ} (ht : 0 ≤ t)
    {U U' : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ}
    (hU : U.val = exp (t • ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + W))))
    (hU' : U'.val = exp (t • ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + W'))))
    (p : GenArena ((ι → ZMod L) × S)) :
    |arenaObs D (arenaKick U p) - arenaObs D (arenaKick U' p)|
      ≤ 2 * ‖D‖ * (‖W‖ + ‖W'‖)
        * Real.exp (-lam * (siteDist L c x - ρ) + 2 * |J| * Real.sinh lam * t) * t := by
  have hH := latticeDiracHam_isHermitian (L := L) h J μ
  have hS : ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + W))ᴴ
      = -((-Complex.I) • (latticeDiracHam (L := L) α β J μ + W)) := by
    rw [Matrix.conjTranspose_smul, (hH.add hWh).eq]
    simp
    exact add_comm _ _
  have hS' : ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + W'))ᴴ
      = -((-Complex.I) • (latticeDiracHam (L := L) α β J μ + W')) := by
    rw [Matrix.conjTranspose_smul, (hH.add hWh').eq]
    simp
    exact add_comm _ _
  rw [arenaObs_kick_conj U D p, arenaObs_kick_conj U' D p, hU, hU',
    star_exp_smul_mul_exp_smul hS t D, star_exp_smul_mul_exp_smul hS' t D]
  refine (arenaObs_sub_le _ _ p).trans ?_
  have h1 := norm_heisenbergFlow_remote_term_torus_le h J μ c x hD hWh hW hlam hY ht
  have h2 := norm_heisenbergFlow_remote_term_torus_le h J μ c x hD hWh' hW' hlam hY ht
  have h3 := norm_sub_le_norm_sub_add_norm_sub
    (heisenbergFlow ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + W)) t D)
    (heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) t D)
    (heisenbergFlow ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + W')) t D)
  rw [norm_sub_rev (heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) t D)] at h3
  nlinarith [h1, h2, h3]

/-- ★★★ **Outside the cone by a margin, the reading is the same for every setting of the
remote apparatus, up to the tail.** -/
theorem abs_arenaObs_two_settings_outside_cone (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {Y : Set (ι → ZMod L)}
    {D W W' : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ}
    (hD : SiteSuppG Prod.fst {x} D) (hWh : W.IsHermitian) (hW : SiteSuppG Prod.fst Y W)
    (hWh' : W'.IsHermitian) (hW' : SiteSuppG Prod.fst Y W') {lam ρ m : ℝ} (hlam : 0 < lam)
    (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) {t : ℝ} (ht : 0 ≤ t)
    (hout : 2 * |J| * Real.sinh lam / lam * t + ρ + m ≤ siteDist L c x)
    {U U' : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ}
    (hU : U.val = exp (t • ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + W))))
    (hU' : U'.val = exp (t • ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + W'))))
    (p : GenArena ((ι → ZMod L) × S)) :
    |arenaObs D (arenaKick U p) - arenaObs D (arenaKick U' p)|
      ≤ 2 * ‖D‖ * (‖W‖ + ‖W'‖) * Real.exp (-lam * m) * t := by
  refine (abs_arenaObs_two_settings_torus_le h J μ c x hD hWh hW hWh' hW' hlam.le hY ht hU
    hU' p).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (by positivity)) ht
  have e : lam * (2 * |J| * Real.sinh lam / lam * t) = 2 * |J| * Real.sinh lam * t := by
    field_simp
  have h1 := mul_le_mul_of_nonneg_left hout hlam.le
  rw [mul_add, mul_add, e] at h1
  linarith

/-- ★★ **A pointer's displacement, for two settings of the remote apparatus.** The integral
`∫₀ᵗ ⟨D⟩` along the two flows differs by at most
`2 ‖D‖ (‖W‖ + ‖W'‖) e^{−λ m} t · t` when `(t, x)` is outside the cone by `m`. -/
theorem abs_integral_two_settings_outside_cone (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {Y : Set (ι → ZMod L)}
    {D W W' : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ}
    (hD : SiteSuppG Prod.fst {x} D) (hWh : W.IsHermitian) (hW : SiteSuppG Prod.fst Y W)
    (hWh' : W'.IsHermitian) (hW' : SiteSuppG Prod.fst Y W') {lam ρ m : ℝ} (hlam : 0 < lam)
    (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) {t : ℝ} (ht : 0 ≤ t)
    (hout : 2 * |J| * Real.sinh lam / lam * t + ρ + m ≤ siteDist L c x)
    {U U' : ℝ → Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ} (hUc : Continuous U)
    (hUc' : Continuous U')
    (hU : ∀ s, (U s).val
      = exp (s • ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + W))))
    (hU' : ∀ s, (U' s).val
      = exp (s • ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + W'))))
    (p : GenArena ((ι → ZMod L) × S)) :
    |(∫ s in (0 : ℝ)..t, arenaObs D (arenaKick (U s) p))
        - ∫ s in (0 : ℝ)..t, arenaObs D (arenaKick (U' s) p)|
      ≤ 2 * ‖D‖ * (‖W‖ + ‖W'‖) * Real.exp (-lam * m) * t * t := by
  have hv : 0 ≤ 2 * |J| * Real.sinh lam / lam := by
    have := Real.sinh_nonneg_iff.2 hlam.le
    positivity
  refine abs_integral_sub_integral_le_of_abs_sub_le
    ((continuous_arenaObs D).comp (hUc.arenaKick continuous_const))
    ((continuous_arenaObs D).comp (hUc'.arenaKick continuous_const)) ht fun s hs hst => ?_
  refine (abs_arenaObs_two_settings_outside_cone (m := m) h J μ c x hD hWh hW hWh' hW' hlam
    hY hs
    (by
      have := mul_le_mul_of_nonneg_left hst hv
      linarith) (hU s) (hU' s) p).trans ?_
  exact mul_le_mul_of_nonneg_left hst (by positivity)

end Torus

/-! ### One record after another, in the record network -/

namespace RecordNet

variable {N : ℕ} (P : RecordNet N)

theorem continuous_window_angle (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) :
    Continuous fun u : ℝ => P.b (P.angle x a₀ φ u) := by
  refine P.hcb.continuous.comp ?_
  unfold angle
  fun_prop

/-- ★★ **The released carrier's clock, after the window opens.** With `c ≥ 0` and
`0 ≤ b ≤ b_max`: if the window is shut before `s`, the clock at `t ≥ s` is between `0` and
`c b_max (t − s)`. -/
theorem clock_mem_Icc {x : CPN (N + 1)} {a₀ : ℝ} {φ : AddCircle (1 : ℝ)} {s t bmax : ℝ}
    (hc : 0 ≤ P.c) (hb0 : ∀ y, 0 ≤ P.b y) (hbm : ∀ y, P.b y ≤ bmax) (hs : 0 ≤ s)
    (hst : s ≤ t) (h : ∀ u, 0 ≤ u → u < s → P.b (P.angle x a₀ φ u) = 0) :
    0 ≤ P.clock x a₀ φ t ∧ P.clock x a₀ φ t ≤ P.c * bmax * (t - s) := by
  have hcont := P.continuous_window_angle x a₀ φ
  have hsplit : (∫ u in (0 : ℝ)..t, P.b (P.angle x a₀ φ u))
      = ∫ u in s..t, P.b (P.angle x a₀ φ u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 s)
      (hcont.intervalIntegrable s t), intervalIntegral_eq_zero_of_Ico hs h, zero_add]
  have h0 : 0 ≤ ∫ u in s..t, P.b (P.angle x a₀ φ u) :=
    intervalIntegral.integral_nonneg hst fun u _ => hb0 _
  have h1 : (∫ u in s..t, P.b (P.angle x a₀ φ u)) ≤ bmax * (t - s) := by
    have hn : ‖∫ u in s..t, P.b (P.angle x a₀ φ u)‖ ≤ bmax * |t - s| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb0 _)]
        exact hbm _
    rw [abs_of_nonneg (sub_nonneg.2 hst), Real.norm_eq_abs] at hn
    exact (le_abs_self _).trans hn
  unfold clock
  rw [hsplit]
  exact ⟨mul_nonneg hc h0, by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hc⟩

/-- ★★ **A pointer driven by an observable the released carrier has not reached.** If the
carrier released from `x` reads at most `η` on `G` up to the clock `τ₀`, and the clock stays
in `[0, τ₀]` up to `t`, the pointer's displacement at `t` is at most `|ζ| η t`. -/
theorem abs_shift_le_of_not_reached (G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (ζ : ℝ)
    {x : CPN (N + 1)} {a₀ : ℝ} {φ : AddCircle (1 : ℝ)} {t τ₀ η : ℝ} (ht : 0 ≤ t)
    (hreach : ∀ τ, 0 ≤ τ → τ ≤ τ₀ →
      |schrodingerHamiltonian G (Matrix.schrodingerUnitary P.hC₀ τ • x)| ≤ η)
    (hclock : ∀ u, 0 ≤ u → u ≤ t → 0 ≤ P.clock x a₀ φ u ∧ P.clock x a₀ φ u ≤ τ₀) :
    |P.shift G ζ x a₀ φ t| ≤ |ζ| * η * t := by
  rw [P.shift_eq, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ζ)
  have hn : ‖∫ u in (0 : ℝ)..t, schrodingerHamiltonian G (P.ray x a₀ φ u)‖
      ≤ η * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
      rw [Set.uIoc_of_le ht] at hu
      obtain ⟨c0, c1⟩ := hclock u hu.1.le hu.2
      rw [Real.norm_eq_abs]
      exact hreach _ c0 c1
  rwa [sub_zero, abs_of_nonneg ht, Real.norm_eq_abs] at hn

/-- ★★★ **`B` has no record before the cone of `A`'s record reaches it.** From a start of
the network's fibres with `B` at rest: if `A` has not displayed before `s`, the carrier
released from the start reads at most `η` at `B`'s detector up to the clock `τ₀`, the clock
since `s` cannot exceed `τ₀` by `t` (`c b_max (t − s) ≤ τ₀`), and `|ζ_B| η t < 1/6`, then
`B` is not displaying at `t`. -/
theorem not_display_B_before_cone {x : CPN (N + 1)} (a₀ : ℝ) {φ : AddCircle (1 : ℝ)}
    {θB θC θD : KTorus} (hφ : P.hf.lift φ = 0) (hB : P.hg.lift θB.2 = 0)
    (hC : P.hg.lift θC.2 = 0) (hD : P.hg.lift θD.2 = 0)
    (hx : schrodingerHamiltonian P.C₀ x = 0) (rB : θB ∈ readyArc 2) {s t bmax τ₀ η : ℝ}
    (hc : 0 ≤ P.c) (hb0 : ∀ y, 0 ≤ P.b y) (hbm : ∀ y, P.b y ≤ bmax) (hs : 0 ≤ s)
    (hst : s ≤ t)
    (hpre : ∀ u, 0 ≤ u → u < s →
      P.dynamics.flow u (netStart x ((a₀ : AddCircle (1 : ℝ)), φ) θB θC θD)
        ∉ P.readout.disp 0)
    (hreach : ∀ τ, 0 ≤ τ → τ ≤ τ₀ →
      |schrodingerHamiltonian P.GB (Matrix.schrodingerUnitary P.hC₀ τ • x)| ≤ η)
    (hτ : P.c * bmax * (t - s) ≤ τ₀)
    (hsmall : |P.hg.deriv_periodic.lift θB.2| * η * t < 1 / 6) :
    P.dynamics.flow t (netStart x ((a₀ : AddCircle (1 : ℝ)), φ) θB θC θD)
      ∉ P.readout.disp 1 := by
  have hbz := P.b_eq_zero_of_not_disp hφ hB hC hD hx hpre
  have hbm0 : 0 ≤ bmax := (hb0 0).trans (hbm 0)
  have hclock : ∀ u, 0 ≤ u → u ≤ t →
      0 ≤ P.clock x a₀ φ u ∧ P.clock x a₀ φ u ≤ τ₀ := by
    intro u hu0 hut
    rcases le_total u s with hus | hsu
    · have hz := P.clock_eq_zero hu0 fun v hv0 hvu => hbz v hv0 (lt_of_lt_of_le hvu hus)
      rw [hz]
      exact ⟨le_rfl, le_trans (mul_nonneg (mul_nonneg hc hbm0) (sub_nonneg.2 hst)) hτ⟩
    · obtain ⟨c0, c1⟩ := P.clock_mem_Icc hc hb0 hbm hs hsu hbz
      exact ⟨c0, c1.trans ((mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg hc hbm0)).trans hτ)⟩
  have hsh := P.abs_shift_le_of_not_reached P.GB (P.hg.deriv_periodic.lift θB.2)
    (hs.trans hst) hreach hclock
  show towerPointers N 3 (P.flow t (netStart x ((a₀ : AddCircle (1 : ℝ)), φ) θB θC θD)) 1
    ∉ displayArc
  rw [P.flow_start a₀ hφ hB hC hD hx t, towerPointers_netStart_one]
  exact pshift_notMem_displayArc rB (lt_of_le_of_lt hsh hsmall)

/-- ★★★ **If `B` displays, the released carrier's clock since `A`'s record exceeds `τ₀`.**
The same hypotheses with `B` displaying at `t`: `τ₀ < c b_max (t − s)` for every `s ≤ t`
before which `A` had not displayed. -/
theorem record_B_inside_cone_of_A {x : CPN (N + 1)} (a₀ : ℝ) {φ : AddCircle (1 : ℝ)}
    {θB θC θD : KTorus} (hφ : P.hf.lift φ = 0) (hB : P.hg.lift θB.2 = 0)
    (hC : P.hg.lift θC.2 = 0) (hD : P.hg.lift θD.2 = 0)
    (hx : schrodingerHamiltonian P.C₀ x = 0) (rB : θB ∈ readyArc 2) {s t bmax τ₀ η : ℝ}
    (hc : 0 ≤ P.c) (hb0 : ∀ y, 0 ≤ P.b y) (hbm : ∀ y, P.b y ≤ bmax) (hs : 0 ≤ s)
    (hst : s ≤ t)
    (hpre : ∀ u, 0 ≤ u → u < s →
      P.dynamics.flow u (netStart x ((a₀ : AddCircle (1 : ℝ)), φ) θB θC θD)
        ∉ P.readout.disp 0)
    (hreach : ∀ τ, 0 ≤ τ → τ ≤ τ₀ →
      |schrodingerHamiltonian P.GB (Matrix.schrodingerUnitary P.hC₀ τ • x)| ≤ η)
    (hsmall : |P.hg.deriv_periodic.lift θB.2| * η * t < 1 / 6)
    (hdisp : P.dynamics.flow t (netStart x ((a₀ : AddCircle (1 : ℝ)), φ) θB θC θD)
      ∈ P.readout.disp 1) :
    τ₀ < P.c * bmax * (t - s) := by
  by_contra hle
  exact P.not_display_B_before_cone a₀ hφ hB hC hD hx rB hc hb0 hbm hs hst hpre hreach
    (not_lt.1 hle) hsmall hdisp

end RecordNet

end CSD.RecordLayer

end
