/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusRestCharts
public import CsdLean4.RecordLayer.UnifiedTorusMovingChartOneRun
public import CsdLean4.LF4.ProductFlow

/-!
# Two events, two groups, twenty pointers of one flow

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, twenty-ninth brick: obligations
UO-17, UO-29 and UO-30 in `3 + 1`; link L4 of `specs/unified-record-spacetime-plan.md` §9.1.
No new assumption: the arena is a product of four five-pointer arenas of UA-18 (#389), side by
side as in #372 (`LF4/ProductFlow.lean`), and each coupling has the form of UA-18.

UD-336 put the moving group's five clocks of the first event on one flow. UD-337 to UD-339
charted two events by both groups from twenty tick counts, each count of its own flow. Here
the twenty pairs of carriers (a messenger and a clock each) are four composites of ten
carriers, one for each group and event, and the twenty gated pointers are the pointers of
one arena `(ℂℙⁿ × (T²)⁵ × ℂℙᵐ × (T²)⁵) × (ℂℙⁿ × (T²)⁵ × ℂℙᵐ × (T²)⁵)` with one Hamiltonian
flow. On the fibre where the twenty profiles vanish, from a product start, each pointer turns
exactly as it does in its own flow, so the twenty counts are counts of one flow line, and
the four charts and their comparisons hold for them.

* `ptrStart`, `pentaPtr` — the pointers' start and pointer `i` of the five-pointer arena;
* `pairFiveEnergy`, `contMDiff_pairFiveEnergy`, `pairFiveStart`, `pairFiveRun` — five pairs of
  carriers with one pointer each, on one five-pointer arena;
* ★★ `pairFiveRun_ptr`, ★★ `pairFiveRun_tickCount` — **pointer `i` of that run turns as the
  pointer of pair `i`'s own run, so it has that run's tick counts**;
* `fourFiveFlow`, ★★ `fourFiveFlow_apply` — four five-pointer arenas side by side: one
  Hamiltonian flow that moves each factor by its own flow;
* `movGatesFirst`, `movGatesSecond`, `restGatesFirst`, `restGatesSecond`, `msgRays`,
  `twoEventsRun`, `twoEventsRun_eq` — the twenty gates, the starts, the one run;
* `twoEventsRun_ptr_movFirst`, `twoEventsRun_tick_movFirst` and the same for `restFirst`,
  `movSecond`, `restSecond` — a factor's pointer, and its tick counts, on the one run;
* `MovFit`, `RestFitFirst`, `RestFitSecond` — a point fits a group's five corrected readings;
* ★★ `velocity_read_of_charts`, `fivePlace_second_event` — **a velocity read from two charted
  events**: the displacement of two chart points over their elapsed time is near the
  velocity that joins the events (since UD-341);
* ★★★ `torus_two_events_one_arena` — **the twenty pointers of one flow line have tick counts;
  for the first event the moving chart is within `537 Q`/`264 Q` of the origin, the resting
  chart within `286 Q`/`197 Q`, and the boost of every resting-chart point is within `725 Q`
  in time and `1043 Q` in place of every moving-chart point; for the second event the charts
  and the comparison of UD-339, with the Galilean image `206 Q` later; and the velocity read
  by the resting group from its charts of the two events, which the moving group's charts put
  at its own origin: for every pair of resting-chart points, at least `3443 Q` apart in time,
  the displacement over the elapsed time is within `1/4` of `3/5` along the first axis
  (since UD-341).**

## Exact scope

* **The same counts, by an identity of pointer angles.** Nothing new is estimated: on the
  fibre where the twenty profiles vanish no pointer acts on a carrier, and the flow of the
  product is the product of the four flows (`hamiltonianFlow_prodEnergy`).
* **Four factors side by side, nothing coupling them**; inside each factor, ten carriers each
  on its own copy of the lattice index. The messengers of one event are ten packets with one
  start, and the second event's are the first event's packets with gates translated by the
  preparation's offsets (UD-337), not packets that travel from the first event.
* **Only the fibre where all twenty profiles vanish, and only product starts**: a null set.
  Each count is read at its own flow time.
* **Everything else UD-339 leaves open stays open**: the events are where prepared packets
  cross; places, velocity, the moving group's offsets and the common starts are supplied; the
  comparison bounds are wider than the Lorentz–Galilean gap of the second event, and its
  separation is the Galilean conjunct; at the first event the boost and the Galilean change of
  frame agree (both fix the origin), so the first comparison tests neither against the other.
  One instance (UO-31 open).
* **The velocity read (UD-341) is loose and is not used.** It is within `1/4` of `3/5`, so the
  speed read lies between `0.35` and `0.85`. That the two events are on the moving group's
  origin is read from the moving group's charts only to within `537 Q` and `715 Q`, and that
  error is not folded into the velocity's bound. The boost, the moving readings' offsets and
  the moving clocks' places still use the supplied `3/5`; the offsets and places within the
  group are not read from radar between its members. UO-28 is not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-18, UO-17, UO-29, UO-30, UD-336, UD-337, UD-339);
`LF4/ProductFlow.lean` (`hamiltonianFlow_prodEnergy`); `LF4/PentaCoupledFlow.lean`
(`fiveCoupledEnergy`, `pentaForm`); `RecordLayer/UnifiedTorusMovingChartOneRun.lean`
(`fiveCarrierFlow`, `fiveCarrier_run`); `RecordLayer/UnifiedTorusOneArena.lean`
(`coincFlow_snd`, `isTickCount_pointer_congr`); `RecordLayer/UnifiedTorusRestCharts.lean`
(`torus_rest_first_event_chart`, `torus_two_groups_second_event`);
`RecordLayer/UnifiedTorusMovingChart.lean` (`torus_moving_group_chart`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Pointers of the five-pointer arena -/

/-- The start of every gated pointer: `(1/12, 0)`. -/
def ptrStart : KTorus := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))

/-- Pointer `i` of the five-pointer arena. -/
def pentaPtr {n : ℕ} (i : Fin 5) (x : PentaSigma n) : KTorus :=
  (![x.1.1.1.1.2, x.1.1.1.2, x.1.1.2, x.1.2, x.2] : Fin 5 → KTorus) i

/-! ### Five pairs of carriers with one pointer each -/

section Generic

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {n : ℕ}
  (e : ((ν × ν) × (ν × ν)) × ν ≃ Fin (n + 1))

/-- **The energy of five carriers with five pointers**, pointer `i` coupled to the observable
`G i` of carrier `i` alone, every profile `scaledTrainF w`: the energy of `fiveCarrierFlow`. -/
def pairFiveEnergy (H : Matrix ν ν ℂ) (G : Fin 5 → Matrix ν ν ℂ) (w : ℝ) : PentaSigma n → ℝ :=
  fiveCoupledEnergy
    (Matrix.reindex e e (compositeH (compositeH (compositeH H H) (compositeH H H)) H))
    (Matrix.reindex e e (((G 0 ⊗ₖ (1 : Matrix ν ν ℂ)) ⊗ₖ (1 : Matrix (ν × ν) (ν × ν) ℂ))
      ⊗ₖ (1 : Matrix ν ν ℂ)))
    (Matrix.reindex e e ((((1 : Matrix ν ν ℂ) ⊗ₖ G 1) ⊗ₖ (1 : Matrix (ν × ν) (ν × ν) ℂ))
      ⊗ₖ (1 : Matrix ν ν ℂ)))
    (Matrix.reindex e e (((1 : Matrix (ν × ν) (ν × ν) ℂ) ⊗ₖ (G 2 ⊗ₖ (1 : Matrix ν ν ℂ)))
      ⊗ₖ (1 : Matrix ν ν ℂ)))
    (Matrix.reindex e e (((1 : Matrix (ν × ν) (ν × ν) ℂ) ⊗ₖ ((1 : Matrix ν ν ℂ) ⊗ₖ G 3))
      ⊗ₖ (1 : Matrix ν ν ℂ)))
    (Matrix.reindex e e ((1 : Matrix ((ν × ν) × (ν × ν)) ((ν × ν) × (ν × ν)) ℂ) ⊗ₖ G 4))
    (scaledTrainF_periodic w) (scaledTrainF_periodic w) (scaledTrainF_periodic w)
    (scaledTrainF_periodic w) (scaledTrainF_periodic w)

omit [Fintype ν] in
theorem contMDiff_pairFiveEnergy (H : Matrix ν ν ℂ) (G : Fin 5 → Matrix ν ν ℂ) (w : ℝ) :
    ContMDiff 𝓘(ℝ, PentaModel n) 𝓘(ℝ, ℝ) ∞ (pairFiveEnergy e H G w) :=
  contMDiff_fiveCoupledEnergy _ _ _ _ _ _ _ _ _ _ _ (contDiff_scaledTrainF w)
    (contDiff_scaledTrainF w) (contDiff_scaledTrainF w) (contDiff_scaledTrainF w)
    (contDiff_scaledTrainF w)

/-- The product start of five carriers, every pointer at `ptrStart`. -/
def pairFiveStart (r : Fin 5 → GenArena ν) : PentaSigma n :=
  (((((idxArenaEquiv e (prodRay (prodRay (prodRay (r 0) (r 1)) (prodRay (r 2) (r 3))) (r 4)),
    ptrStart), ptrStart), ptrStart), ptrStart), ptrStart)

/-- **The run of five carriers and five pointers** from the product start. -/
def pairFiveRun (H : Matrix ν ν ℂ) (G : Fin 5 → Matrix ν ν ℂ) (r : Fin 5 → GenArena ν)
    (w : ℝ) (s : ℝ) : PentaSigma n :=
  (pentaForm_isSymplectic n).hamiltonianFlow (contMDiff_pairFiveEnergy e H G w) s
    (pairFiveStart e r)

/-- ★★ **Pointer `i` of the run turns by `freeShift` of carrier `i` alone.** -/
theorem pairFiveRun_ptr {H : Matrix ν ν ℂ} {G : Fin 5 → Matrix ν ν ℂ} (hH : H.IsHermitian)
    (hG0 : (G 0).IsHermitian) (hG1 : (G 1).IsHermitian) (r : Fin 5 → GenArena ν) (w : ℝ)
    (i : Fin 5) (s : ℝ) :
    pentaPtr i (pairFiveRun e H G r w s)
      = pshift (freeShift hH (G i) ((scaledTrainF_periodic w).deriv_periodic.lift 0) (r i) s)
          ptrStart := by
  have hz := scaledTrainF_lift_zero w
  have h := fiveCarrier_run e hH hH hH hH hH hG0 hG1 (G₃ := G 2) (G₄ := G 3) (G₅ := G 4)
    (scaledTrainF_periodic w) (scaledTrainF_periodic w) (scaledTrainF_periodic w)
    (scaledTrainF_periodic w) (scaledTrainF_periodic w) (contDiff_scaledTrainF w)
    (contDiff_scaledTrainF w) (contDiff_scaledTrainF w) (contDiff_scaledTrainF w)
    (contDiff_scaledTrainF w) (r 0) (r 1) (r 2) (r 3) (r 4) (θ := ptrStart) (ψ := ptrStart)
    (χ := ptrStart) (ξ := ptrStart) (ζ := ptrStart) hz hz hz hz hz s
  have h' : pairFiveRun e H G r w s
      = fiveCarrierFlow e H H H H H (G 0) (G 1) (G 2) (G 3) (G 4) (scaledTrainF_periodic w)
          (scaledTrainF_periodic w) (scaledTrainF_periodic w) (scaledTrainF_periodic w)
          (scaledTrainF_periodic w) (contDiff_scaledTrainF w) (contDiff_scaledTrainF w)
          (contDiff_scaledTrainF w) (contDiff_scaledTrainF w) (contDiff_scaledTrainF w) s
          (((((idxArenaEquiv e (prodRay (prodRay (prodRay (r 0) (r 1)) (prodRay (r 2) (r 3)))
            (r 4)), ptrStart), ptrStart), ptrStart), ptrStart), ptrStart) := rfl
  rw [h', h]
  fin_cases i <;> rfl

/-- ★★ **Pointer `i` of the run has the tick counts of pair `i`'s own run.** For five pairs of
carriers (a messenger and a clock each), with pair `i`'s gate `G i`: whatever tick count the
gated pointer of pair `i` has in its own two-pointer flow, pointer `i` of the five-pair run has
it too. -/
theorem pairFiveRun_tickCount {ν₁ ν₂ : Type*} [Fintype ν₁] [DecidableEq ν₁] [Fintype ν₂]
    [DecidableEq ν₂] {a b n : ℕ} (e₁ : ν₁ ≃ Fin (a + 1)) (e₂ : ν₂ ≃ Fin (b + 1))
    (e : (((ν₁ × ν₂) × (ν₁ × ν₂)) × ((ν₁ × ν₂) × (ν₁ × ν₂))) × (ν₁ × ν₂) ≃ Fin (n + 1))
    {Hm : Matrix ν₁ ν₁ ℂ} {Hd : Matrix ν₂ ν₂ ℂ} (hm : Hm.IsHermitian) (hd : Hd.IsHermitian)
    {G : Fin 5 → Matrix (ν₁ × ν₂) (ν₁ × ν₂) ℂ} (hG : ∀ i, (G i).IsHermitian)
    (p : Fin 5 → GenArena ν₁) (q : Fin 5 → GenArena ν₂) (w : ℝ) (i : Fin 5) {T : ℝ} {N : ℕ}
    (h : IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (fun s => coincFlow e₁ e₂ Hm Hd 0 (G i) trainF_periodic (scaledTrainF_periodic w)
        contDiff_trainF (contDiff_scaledTrainF w) s
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay (p i) (q i)), arrivalFibre), ptrStart)) T N) :
    IsTickCount {x : PentaSigma n | pentaPtr i x ∈ readyArc 2}
      {x : PentaSigma n | pentaPtr i x ∈ displayArc}
      (pairFiveRun e (compositeH Hm Hd) G (fun j => prodRay (p j) (q j)) w) T N :=
  (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
    (π' := pentaPtr i)
    (fun s _ _ => (coincFlow_snd e₁ e₂ hm hd Matrix.isHermitian_zero (hG i) trainF_periodic
      (scaledTrainF_periodic w) contDiff_trainF (contDiff_scaledTrainF w) s (p i) (q i)
      trainF_lift_zero (scaledTrainF_lift_zero w)).trans
      (pairFiveRun_ptr e (compositeH_isHermitian hm hd) (hG 0) (hG 1)
        (fun j => prodRay (p j) (q j)) w i s).symm) N).1 h

end Generic

/-! ### Four five-pointer arenas side by side -/

section Joint

-- the product of two five-pointer arenas needs a deeper instance search than the default
set_option synthInstance.maxSize 512

variable {n m : ℕ} {E₁ E₃ : PentaSigma n → ℝ} {E₂ E₄ : PentaSigma m → ℝ}

/-- **Four five-pointer arenas side by side**: the Hamiltonian flow of
`E₁(x₁) + E₂(x₂) + E₃(x₃) + E₄(x₄)` on the product, with the sum of the four forms. -/
def fourFiveFlow (h₁ : ContMDiff 𝓘(ℝ, PentaModel n) 𝓘(ℝ, ℝ) ∞ E₁)
    (h₂ : ContMDiff 𝓘(ℝ, PentaModel m) 𝓘(ℝ, ℝ) ∞ E₂)
    (h₃ : ContMDiff 𝓘(ℝ, PentaModel n) 𝓘(ℝ, ℝ) ∞ E₃)
    (h₄ : ContMDiff 𝓘(ℝ, PentaModel m) 𝓘(ℝ, ℝ) ∞ E₄) (s : ℝ) :
    (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m)
      → (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) :=
  (((pentaForm_isSymplectic n).prodForm (pentaForm_isSymplectic m)).prodForm
    ((pentaForm_isSymplectic n).prodForm (pentaForm_isSymplectic m))).hamiltonianFlow
    (contMDiff_prodEnergy (contMDiff_prodEnergy h₁ h₂) (contMDiff_prodEnergy h₃ h₄)) s

/-- ★★ **The four arenas move side by side**: the joint flow moves each factor by its own
flow. -/
theorem fourFiveFlow_apply (h₁ : ContMDiff 𝓘(ℝ, PentaModel n) 𝓘(ℝ, ℝ) ∞ E₁)
    (h₂ : ContMDiff 𝓘(ℝ, PentaModel m) 𝓘(ℝ, ℝ) ∞ E₂)
    (h₃ : ContMDiff 𝓘(ℝ, PentaModel n) 𝓘(ℝ, ℝ) ∞ E₃)
    (h₄ : ContMDiff 𝓘(ℝ, PentaModel m) 𝓘(ℝ, ℝ) ∞ E₄) (s : ℝ) (x₁ x₃ : PentaSigma n)
    (x₂ x₄ : PentaSigma m) :
    fourFiveFlow h₁ h₂ h₃ h₄ s ((x₁, x₂), (x₃, x₄))
      = (((pentaForm_isSymplectic n).hamiltonianFlow h₁ s x₁,
          (pentaForm_isSymplectic m).hamiltonianFlow h₂ s x₂),
        ((pentaForm_isSymplectic n).hamiltonianFlow h₃ s x₃,
          (pentaForm_isSymplectic m).hamiltonianFlow h₄ s x₄)) := by
  rw [fourFiveFlow, hamiltonianFlow_prodEnergy
      ((pentaForm_isSymplectic n).prodForm (pentaForm_isSymplectic m))
      ((pentaForm_isSymplectic n).prodForm (pentaForm_isSymplectic m))
      (contMDiff_prodEnergy h₁ h₂) (contMDiff_prodEnergy h₃ h₄),
    hamiltonianFlow_prodEnergy (pentaForm_isSymplectic n) (pentaForm_isSymplectic m) h₁ h₂,
    hamiltonianFlow_prodEnergy (pentaForm_isSymplectic n) (pentaForm_isSymplectic m) h₃ h₄]

end Joint

/-! ### A velocity read from two charted events -/

/-- ★★ **A velocity read from two charted events.** Two events `(T₀₁, p₁)` and `(T₀₂, p₂)` with
`p₂ − p₁ = v (T₀₂ − T₀₁) d`, `‖d‖ = 1`, and points `(T₁, y₁)`, `(T₂, y₂)` of a chart within
`τ₁`, `R₁` and `τ₂`, `R₂` of them. If `T₀₂ − T₀₁ > τ₁ + τ₂`, the read velocity
`(y₂ − y₁)/(T₂ − T₁)` is within `(R₁ + R₂ + |v| (τ₁ + τ₂))/(T₀₂ − T₀₁ − τ₁ − τ₂)` of `v d`. -/
theorem velocity_read_of_charts {T₀₁ T₀₂ T₁ T₂ R₁ R₂ τ₁ τ₂ v : ℝ}
    {p₁ p₂ y₁ y₂ d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1)
    (hp : p₂ - p₁ = (v * (T₀₂ - T₀₁)) • d) (hy₁ : ‖y₁ - p₁‖ ≤ R₁) (hT₁ : |T₁ - T₀₁| ≤ τ₁)
    (hy₂ : ‖y₂ - p₂‖ ≤ R₂) (hT₂ : |T₂ - T₀₂| ≤ τ₂) (hgap : τ₁ + τ₂ < T₀₂ - T₀₁) :
    T₀₂ - T₀₁ - (τ₁ + τ₂) ≤ T₂ - T₁
      ∧ ‖(T₂ - T₁)⁻¹ • (y₂ - y₁) - v • d‖
        ≤ (R₁ + R₂ + |v| * (τ₁ + τ₂)) / (T₀₂ - T₀₁ - (τ₁ + τ₂)) := by
  have a1 := abs_le.1 hT₁
  have a2 := abs_le.1 hT₂
  have hΔ : T₀₂ - T₀₁ - (τ₁ + τ₂) ≤ T₂ - T₁ := by linarith
  have hpos : 0 < T₀₂ - T₀₁ - (τ₁ + τ₂) := by linarith
  have hΔpos : 0 < T₂ - T₁ := lt_of_lt_of_le hpos hΔ
  have hdiff : |(T₀₂ - T₀₁) - (T₂ - T₁)| ≤ τ₁ + τ₂ := abs_le.2 ⟨by linarith, by linarith⟩
  have hsplit : (y₂ - y₁) - (v * (T₂ - T₁)) • d
      = (y₂ - p₂) - (y₁ - p₁) + (v * ((T₀₂ - T₀₁) - (T₂ - T₁))) • d := by
    have : (v * ((T₀₂ - T₀₁) - (T₂ - T₁))) • d
        = (v * (T₀₂ - T₀₁)) • d - (v * (T₂ - T₁)) • d := by
      rw [← sub_smul]; ring_nf
    rw [this, ← hp]
    abel
  have hB : ‖(y₂ - y₁) - (v * (T₂ - T₁)) • d‖ ≤ R₁ + R₂ + |v| * (τ₁ + τ₂) := by
    rw [hsplit]
    have e3 : ‖(v * ((T₀₂ - T₀₁) - (T₂ - T₁))) • d‖ ≤ |v| * (τ₁ + τ₂) := by
      rw [norm_smul, hd, mul_one, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg v)
    calc ‖(y₂ - p₂) - (y₁ - p₁) + (v * ((T₀₂ - T₀₁) - (T₂ - T₁))) • d‖
        ≤ ‖(y₂ - p₂) - (y₁ - p₁)‖ + ‖(v * ((T₀₂ - T₀₁) - (T₂ - T₁))) • d‖ := norm_add_le _ _
      _ ≤ (‖y₂ - p₂‖ + ‖y₁ - p₁‖) + |v| * (τ₁ + τ₂) := add_le_add (norm_sub_le _ _) e3
      _ ≤ R₁ + R₂ + |v| * (τ₁ + τ₂) := by linarith
  refine ⟨hΔ, ?_⟩
  have heq : (T₂ - T₁)⁻¹ • (y₂ - y₁) - v • d
      = (T₂ - T₁)⁻¹ • ((y₂ - y₁) - (v * (T₂ - T₁)) • d) := by
    have hv : (T₂ - T₁)⁻¹ * (v * (T₂ - T₁)) = v := by field_simp
    simp only [smul_sub, smul_smul, hv]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔpos, inv_mul_eq_div]
  calc ‖(y₂ - y₁) - (v * (T₂ - T₁)) • d‖ / (T₂ - T₁)
      ≤ (R₁ + R₂ + |v| * (τ₁ + τ₂)) / (T₂ - T₁) := div_le_div_of_nonneg_right hB hΔpos.le
    _ ≤ (R₁ + R₂ + |v| * (τ₁ + τ₂)) / (T₀₂ - T₀₁ - (τ₁ + τ₂)) :=
        div_le_div_of_nonneg_left ((norm_nonneg _).trans hB) hpos hΔ

/-- The second event's resting place is `3/5` of its resting time along `fiveDir`. -/
theorem fivePlace_second_event (Q : ℝ) :
    fivePlace Q (9 / 4) 0 0 - 0 = (3 / 5 * (3840 * Q - 0)) • fiveDir := by
  ext k
  fin_cases k
  · simp [fivePlace, fiveDir]; ring
  · simp [fivePlace, fiveDir]
  · simp [fivePlace, fiveDir]

/-! ### Fits of a group's readings -/

/-- **A point fits the moving group's five corrected readings**, within `e` (`eE` for the
fifth clock): the clocks' places and offsets are UD-334's. -/
def MovFit (Q : ℝ) (N : Fin 4 → ℕ) (NE : ℕ) (e eE T : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  |‖y - fivePlace Q (15 / 2) 0 0‖
      - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / Q))) 6 - T)| ≤ e
    ∧ |‖y - fivePlace Q (-45 / 4) 15 0‖
      - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / Q))) (-9) - T)| ≤ e
    ∧ |‖y - fivePlace Q (-45 / 4) 0 15‖
      - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / Q))) (-9) - T)| ≤ e
    ∧ |‖y - fivePlace Q (5 / 4) 10 5‖
      - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / Q))) 1 - T)| ≤ e
    ∧ |‖y - fivePlace Q 10 0 0‖
      - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / Q))) 8 - T)| ≤ eE

/-- **A point fits the resting group's readings of the first event** within `24 Q`. -/
def RestFitFirst (Q : ℝ) (M : Fin 4 → ℕ) (MF : ℕ) (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  |‖y - fivePlace Q 24 0 0‖ - (restReading Q (M 0) - T)| ≤ 24 * Q
    ∧ |‖y - fivePlace Q 0 24 0‖ - (restReading Q (M 1) - T)| ≤ 24 * Q
    ∧ |‖y - fivePlace Q 0 0 24‖ - (restReading Q (M 2) - T)| ≤ 24 * Q
    ∧ |‖y - fivePlace Q 16 16 8‖ - (restReading Q (M 3) - T)| ≤ 24 * Q
    ∧ |‖y - fivePlace Q 20 0 0‖ - (restReading Q MF - T)| ≤ 24 * Q

/-- **A point fits the resting group's readings of the second event** within `24 Q`. -/
def RestFitSecond (Q : ℝ) (M : Fin 4 → ℕ) (MF : ℕ) (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  |‖y - fivePlace Q (45 / 2) 0 0‖ - (restReading Q (M 0) - T)| ≤ 24 * Q
    ∧ |‖y - fivePlace Q (9 / 4) (81 / 4) 0‖ - (restReading Q (M 1) - T)| ≤ 24 * Q
    ∧ |‖y - fivePlace Q (9 / 4) 0 (81 / 4)‖ - (restReading Q (M 2) - T)| ≤ 24 * Q
    ∧ |‖y - fivePlace Q (63 / 4) (27 / 2) (27 / 4)‖ - (restReading Q (M 3) - T)| ≤ 24 * Q
    ∧ |‖y - fivePlace Q (37 / 2) 0 0‖ - (restReading Q MF - T)| ≤ 24 * Q

/-! ### The twenty gates and the one run -/

section Runs

set_option synthInstance.maxSize 512

variable {L : ℕ} [NeZero L]

/-- The index of one pair is finite (named, so that products of five are found quickly). -/
local instance : Fintype (MovIdx L) := inferInstance

/-- The index of one resting pair is finite. -/
local instance : Fintype (ChartIdx L) := inferInstance

/-- The moving group's five gates for the first event (UD-334). -/
def movGatesFirst (L Q : ℕ) [NeZero L] (i : Fin 5) : Matrix (MovIdx L) (MovIdx L) ℂ :=
  gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (shiftedDeviceSiteD (S := Fin 2 × Fin 2)
      (Fin.snoc (α := fun _ => Fin 3 → ZMod L) (recSite L Q) (movSite L Q) i))
    (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
    (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))

/-- The moving group's five gates for the second event (UD-337): messengers prepared at
`laterStart` and `movLaterStart`. -/
def movGatesSecond (L Q : ℕ) [NeZero L] (i : Fin 5) : Matrix (MovIdx L) (MovIdx L) ℂ :=
  gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) =>
      p.1 + Fin.snoc (α := fun _ => Fin 3 → ZMod L) (laterStart L Q) (movLaterStart L Q) i)
    (shiftedDeviceSiteD (S := Fin 2 × Fin 2)
      (Fin.snoc (α := fun _ => Fin 3 → ZMod L) (recSite L Q) (movSite L Q) i))
    (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
    (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))

/-- The resting group's five gates for the first event (UD-321, UD-331). -/
def restGatesFirst (L Q : ℕ) [NeZero L] (i : Fin 5) : Matrix (ChartIdx L) (ChartIdx L) ℂ :=
  gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (fun _ : Fin 2 => Fin.snoc (α := fun _ => Fin 3 → ZMod L) (fastSite L Q) (meetSite L Q) i)
    (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY

/-- The resting group's five gates for the second event (UD-339). -/
def restGatesSecond (L Q : ℕ) [NeZero L] (i : Fin 5) : Matrix (ChartIdx L) (ChartIdx L) ℂ :=
  gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) =>
      p.1 + Fin.snoc (α := fun _ => Fin 3 → ZMod L) (laterStart L Q) (laterStart L Q 0) i)
    (fun _ : Fin 2 =>
      Fin.snoc (α := fun _ => Fin 3 → ZMod L) (restLaterSite L Q) (meetLaterSite L Q) i)
    (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY

/-- The five messengers' starts: UD-321's four packets and the first again. -/
def msgRays {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) :
    Fin 5 → GenArena ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) :=
  Fin.snoc (α := fun _ => GenArena ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))
    (fun j => Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
    (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))

/-- **The one run**: both groups' clocks for both events, forty carriers in four composites
of ten, and their twenty gated pointers, on four five-pointer arenas side by side, every
pointer started at `(1/12, 0)`. -/
def twoEventsRun {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) {n m : ℕ}
    (en : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × MovIdx L ≃ Fin (n + 1))
    (em : ((ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L)) × ChartIdx L ≃ Fin (m + 1))
    (s : ℝ) : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) :=
  fourFiveFlow
    (contMDiff_pairFiveEnergy en
      (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
        (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
      (movGatesFirst L Q) (16 / (10 * (Q : ℝ))))
    (contMDiff_pairFiveEnergy em
      (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu) (tickClockH (50 / (Q : ℝ))))
      (restGatesFirst L Q) (50 / (8 * (Q : ℝ))))
    (contMDiff_pairFiveEnergy en
      (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
        (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
      (movGatesSecond L Q) (16 / (10 * (Q : ℝ))))
    (contMDiff_pairFiveEnergy em
      (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu) (tickClockH (50 / (Q : ℝ))))
      (restGatesSecond L Q) (50 / (8 * (Q : ℝ)))) s
    ((pairFiveStart en (fun i => prodRay (msgRays hQ hL i)
        (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL)))
      , pairFiveStart em (fun i => prodRay (msgRays hQ hL i)
        (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero))),
     (pairFiveStart en (fun i => prodRay (msgRays hQ hL i)
        (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL)))
      , pairFiveStart em (fun i => prodRay (msgRays hQ hL i)
        (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero))))

/-- The one run is the four five-pair runs side by side. -/
theorem twoEventsRun_eq {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) {n m : ℕ}
    (en : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × MovIdx L ≃ Fin (n + 1))
    (em : ((ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L)) × ChartIdx L ≃ Fin (m + 1))
    (s : ℝ) :
    twoEventsRun hQ hL en em s
      = ((pairFiveRun en
            (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
                (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
              (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
                (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
            (movGatesFirst L Q) (fun i => prodRay (msgRays hQ hL i)
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))) (16 / (10 * (Q : ℝ))) s,
          pairFiveRun em
            (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
                (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
              (tickClockH (50 / (Q : ℝ))))
            (restGatesFirst L Q) (fun i => prodRay (msgRays hQ hL i)
              (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)) (50 / (8 * (Q : ℝ))) s),
        (pairFiveRun en
            (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
                (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
              (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
                (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
            (movGatesSecond L Q) (fun i => prodRay (msgRays hQ hL i)
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))) (16 / (10 * (Q : ℝ))) s,
          pairFiveRun em
            (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
                (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
              (tickClockH (50 / (Q : ℝ))))
            (restGatesSecond L Q) (fun i => prodRay (msgRays hQ hL i)
              (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)) (50 / (8 * (Q : ℝ)))
            s)) :=
  fourFiveFlow_apply _ _ _ _ s _ _ _ _

/-- The pointer equation behind `twoEventsRun_tick_movFirst`. -/
theorem twoEventsRun_ptr_movFirst {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) {n m : ℕ}
    (en : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × MovIdx L ≃ Fin (n + 1))
    (em : ((ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L)) × ChartIdx L ≃ Fin (m + 1))
    (i : Fin 5) (r : ℝ) :
    pentaPtr i (pairFiveRun en
        (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
        (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
        (movGatesFirst L Q) (fun i => prodRay (msgRays hQ hL i)
        (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))) (16 / (10 * (Q : ℝ))) r)
      = pentaPtr i (twoEventsRun hQ hL en em r).1.1 := by
  rw [twoEventsRun_eq]

/-- Pointer `i` of the moving group's first-event factor, read on the one run. -/
theorem twoEventsRun_tick_movFirst {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) {n m : ℕ}
    (en : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × MovIdx L ≃ Fin (n + 1))
    (em : ((ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L)) × ChartIdx L ≃ Fin (m + 1))
    (i : Fin 5) {T : ℝ} {K : ℕ}
    (h : IsTickCount {x : PentaSigma n | pentaPtr i x ∈ readyArc 2}
      {x : PentaSigma n | pentaPtr i x ∈ displayArc}
      (pairFiveRun en
        (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
        (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
        (movGatesFirst L Q) (fun i => prodRay (msgRays hQ hL i)
        (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))) (16 / (10 * (Q : ℝ)))) T K) :
    IsTickCount {x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) |
        pentaPtr i x.1.1 ∈ readyArc 2} {x | pentaPtr i x.1.1 ∈ displayArc}
      (twoEventsRun hQ hL en em) T K :=
  by
  have e : ∀ r : ℝ, 0 ≤ r → r ≤ T → pentaPtr i (pairFiveRun en
          (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
          (movGatesFirst L Q) (fun i => prodRay (msgRays hQ hL i)
          (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))) (16 / (10 * (Q : ℝ))) r)
      = (fun x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) =>
          pentaPtr i x.1.1) (twoEventsRun hQ hL en em r) :=
    fun r _ _ => twoEventsRun_ptr_movFirst hQ hL en em i r
  exact (isTickCount_pointer_congr e K).1 h

/-- The pointer equation behind `twoEventsRun_tick_restFirst`. -/
theorem twoEventsRun_ptr_restFirst {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) {n m : ℕ}
    (en : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × MovIdx L ≃ Fin (n + 1))
    (em : ((ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L)) × ChartIdx L ≃ Fin (m + 1))
    (i : Fin 5) (r : ℝ) :
    pentaPtr i (pairFiveRun em
        (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu) (tickClockH (50 / (Q : ℝ))))
        (restGatesFirst L Q) (fun i => prodRay (msgRays hQ hL i)
        (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)) (50 / (8 * (Q : ℝ))) r)
      = pentaPtr i (twoEventsRun hQ hL en em r).1.2 := by
  rw [twoEventsRun_eq]

/-- Pointer `i` of the resting group's first-event factor, read on the one run. -/
theorem twoEventsRun_tick_restFirst {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) {n m : ℕ}
    (en : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × MovIdx L ≃ Fin (n + 1))
    (em : ((ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L)) × ChartIdx L ≃ Fin (m + 1))
    (i : Fin 5) {T : ℝ} {K : ℕ}
    (h : IsTickCount {x : PentaSigma m | pentaPtr i x ∈ readyArc 2}
      {x : PentaSigma m | pentaPtr i x ∈ displayArc}
      (pairFiveRun em
        (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu) (tickClockH (50 / (Q : ℝ))))
        (restGatesFirst L Q) (fun i => prodRay (msgRays hQ hL i)
        (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)) (50 / (8 * (Q : ℝ)))) T K) :
    IsTickCount {x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) |
        pentaPtr i x.1.2 ∈ readyArc 2} {x | pentaPtr i x.1.2 ∈ displayArc}
      (twoEventsRun hQ hL en em) T K :=
  by
  have e : ∀ r : ℝ, 0 ≤ r → r ≤ T → pentaPtr i (pairFiveRun em
          (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu) (tickClockH (50 / (Q : ℝ))))
          (restGatesFirst L Q) (fun i => prodRay (msgRays hQ hL i)
          (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)) (50 / (8 * (Q : ℝ))) r)
      = (fun x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) =>
          pentaPtr i x.1.2) (twoEventsRun hQ hL en em r) :=
    fun r _ _ => twoEventsRun_ptr_restFirst hQ hL en em i r
  exact (isTickCount_pointer_congr e K).1 h

/-- The pointer equation behind `twoEventsRun_tick_movSecond`. -/
theorem twoEventsRun_ptr_movSecond {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) {n m : ℕ}
    (en : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × MovIdx L ≃ Fin (n + 1))
    (em : ((ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L)) × ChartIdx L ≃ Fin (m + 1))
    (i : Fin 5) (r : ℝ) :
    pentaPtr i (pairFiveRun en
        (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
        (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
        (movGatesSecond L Q) (fun i => prodRay (msgRays hQ hL i)
        (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))) (16 / (10 * (Q : ℝ))) r)
      = pentaPtr i (twoEventsRun hQ hL en em r).2.1 := by
  rw [twoEventsRun_eq]

/-- Pointer `i` of the moving group's second-event factor, read on the one run. -/
theorem twoEventsRun_tick_movSecond {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) {n m : ℕ}
    (en : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × MovIdx L ≃ Fin (n + 1))
    (em : ((ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L)) × ChartIdx L ≃ Fin (m + 1))
    (i : Fin 5) {T : ℝ} {K : ℕ}
    (h : IsTickCount {x : PentaSigma n | pentaPtr i x ∈ readyArc 2}
      {x : PentaSigma n | pentaPtr i x ∈ displayArc}
      (pairFiveRun en
        (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
        (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
        (movGatesSecond L Q) (fun i => prodRay (msgRays hQ hL i)
        (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))) (16 / (10 * (Q : ℝ)))) T K) :
    IsTickCount {x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) |
        pentaPtr i x.2.1 ∈ readyArc 2} {x | pentaPtr i x.2.1 ∈ displayArc}
      (twoEventsRun hQ hL en em) T K :=
  by
  have e : ∀ r : ℝ, 0 ≤ r → r ≤ T → pentaPtr i (pairFiveRun en
          (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
          (movGatesSecond L Q) (fun i => prodRay (msgRays hQ hL i)
          (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))) (16 / (10 * (Q : ℝ))) r)
      = (fun x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) =>
          pentaPtr i x.2.1) (twoEventsRun hQ hL en em r) :=
    fun r _ _ => twoEventsRun_ptr_movSecond hQ hL en em i r
  exact (isTickCount_pointer_congr e K).1 h

/-- The pointer equation behind `twoEventsRun_tick_restSecond`. -/
theorem twoEventsRun_ptr_restSecond {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) {n m : ℕ}
    (en : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × MovIdx L ≃ Fin (n + 1))
    (em : ((ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L)) × ChartIdx L ≃ Fin (m + 1))
    (i : Fin 5) (r : ℝ) :
    pentaPtr i (pairFiveRun em
        (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu) (tickClockH (50 / (Q : ℝ))))
        (restGatesSecond L Q) (fun i => prodRay (msgRays hQ hL i)
        (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)) (50 / (8 * (Q : ℝ))) r)
      = pentaPtr i (twoEventsRun hQ hL en em r).2.2 := by
  rw [twoEventsRun_eq]

/-- Pointer `i` of the resting group's second-event factor, read on the one run. -/
theorem twoEventsRun_tick_restSecond {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) {n m : ℕ}
    (en : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × MovIdx L ≃ Fin (n + 1))
    (em : ((ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L)) × ChartIdx L ≃ Fin (m + 1))
    (i : Fin 5) {T : ℝ} {K : ℕ}
    (h : IsTickCount {x : PentaSigma m | pentaPtr i x ∈ readyArc 2}
      {x : PentaSigma m | pentaPtr i x ∈ displayArc}
      (pairFiveRun em
        (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu) (tickClockH (50 / (Q : ℝ))))
        (restGatesSecond L Q) (fun i => prodRay (msgRays hQ hL i)
        (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)) (50 / (8 * (Q : ℝ)))) T K) :
    IsTickCount {x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) |
        pentaPtr i x.2.2 ∈ readyArc 2} {x | pentaPtr i x.2.2 ∈ displayArc}
      (twoEventsRun hQ hL en em) T K :=
  by
  have e : ∀ r : ℝ, 0 ≤ r → r ≤ T → pentaPtr i (pairFiveRun em
          (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu) (tickClockH (50 / (Q : ℝ))))
          (restGatesSecond L Q) (fun i => prodRay (msgRays hQ hL i)
          (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)) (50 / (8 * (Q : ℝ))) r)
      = (fun x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) =>
          pentaPtr i x.2.2) (twoEventsRun hQ hL en em r) :=
    fun r _ _ => twoEventsRun_ptr_restSecond hQ hL en em i r
  exact (isTickCount_pointer_congr e K).1 h

set_option maxHeartbeats 3200000 in
/-- ★★★ **Two events, two groups, twenty pointers of one flow.** The moving group's five
clocks and the resting group's five clocks, for the origin and for the second event of UD-337,
with their messengers: forty carriers and twenty gated pointers on one arena
(`twoEventsRun`). For reading times in the windows of UD-334, UD-337 and UD-339, the twenty
pointers of that one flow line have tick counts, and with them:

* first event: the origin fits both groups' readings; every point fitting the moving
  readings is within `537 Q`/`264 Q` of it, every point fitting the resting readings within
  `286 Q`/`197 Q`; and the boost of every resting-chart point is within `725 Q` in time and
  `1043 Q` in place of every moving-chart point;
* second event: its boost `(3072 Q, 0)` fits the moving readings and its Galilean image
  `(3840 Q, 0)` does not; it fits the resting readings; the charts are within
  `715 Q`/`362 Q` and `289 Q`/`200 Q`; and the boost of every resting-chart point is within
  `829 Q` in time and `1227 Q` in place of every moving-chart point, while its Galilean image is
  at least `206 Q` later;
* the velocity: for every resting-chart point of the first event and every one of the second,
  the second is at least `3443 Q` later, and their displacement over the elapsed time is within
  `1/4` of `3/5` along the first axis. -/
theorem torus_two_events_one_arena {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q) {n m : ℕ}
    (en : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × MovIdx L ≃ Fin (n + 1))
    (em : ((ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L)) × ChartIdx L ≃ Fin (m + 1))
    (t : Fin 4 → ℝ) (ht1 : ∀ j, 3840 * (Q : ℝ) - 3840 * Q / 32000 ≤ t j)
    (ht2 : ∀ j, t j ≤ 3840 * (Q : ℝ) + 3840 * Q / 32000) {tE : ℝ}
    (htE1 : 5120 * (Q : ℝ) - 5120 * Q / 20000 ≤ tE)
    (htE2 : tE ≤ 5120 * (Q : ℝ) + 5120 * Q / 20000)
    (s : Fin 4 → ℝ) (hs1 : ∀ j, fastT Q - fastT Q / 46000 ≤ s j)
    (hs2 : ∀ j, s j ≤ fastT Q + fastT Q / 46000) {sF : ℝ}
    (hsF1 : 5120 * (Q : ℝ) - 6144 * Q / 46000 ≤ sF)
    (hsF2 : sF ≤ 5120 * (Q : ℝ) + 6144 * Q / 46000)
    (t' : Fin 4 → ℝ) (ht1' : ∀ j, 4800 * (Q : ℝ) - 4800 * Q / 48000 ≤ t' j)
    (ht2' : ∀ j, t' j ≤ 4800 * (Q : ℝ) + 4800 * Q / 48000) {tE' : ℝ}
    (htE1' : 6080 * (Q : ℝ) - 6080 * Q / 24000 ≤ tE')
    (htE2' : tE' ≤ 6080 * (Q : ℝ) + 6080 * Q / 24000)
    (s' : Fin 4 → ℝ) (hs1' : ∀ j, fastT Q - fastT Q / 46000 ≤ s' j)
    (hs2' : ∀ j, s' j ≤ fastT Q + fastT Q / 46000) {sF' : ℝ}
    (hsF1' : 5120 * (Q : ℝ) - 6144 * Q / 46000 ≤ sF')
    (hsF2' : sF' ≤ 5120 * (Q : ℝ) + 6144 * Q / 46000) :
    ∃ (N : Fin 4 → ℕ) (NE : ℕ) (M : Fin 4 → ℕ) (MF : ℕ) (N' : Fin 4 → ℕ) (NE' : ℕ)
      (M' : Fin 4 → ℕ) (MF' : ℕ),
      ((∀ j, IsTickCount
          {x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) |
            pentaPtr j.castSucc x.1.1 ∈ readyArc 2}
          {x | pentaPtr j.castSucc x.1.1 ∈ displayArc} (twoEventsRun hQ hL en em) (t j) (N j))
        ∧ IsTickCount
          {x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) |
            pentaPtr (Fin.last 4) x.1.1 ∈ readyArc 2}
          {x | pentaPtr (Fin.last 4) x.1.1 ∈ displayArc} (twoEventsRun hQ hL en em) tE NE
        ∧ (∀ j, IsTickCount
          {x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) |
            pentaPtr j.castSucc x.1.2 ∈ readyArc 2}
          {x | pentaPtr j.castSucc x.1.2 ∈ displayArc} (twoEventsRun hQ hL en em) (s j) (M j))
        ∧ IsTickCount
          {x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) |
            pentaPtr (Fin.last 4) x.1.2 ∈ readyArc 2}
          {x | pentaPtr (Fin.last 4) x.1.2 ∈ displayArc} (twoEventsRun hQ hL en em) sF MF
        ∧ (∀ j, IsTickCount
          {x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) |
            pentaPtr j.castSucc x.2.1 ∈ readyArc 2}
          {x | pentaPtr j.castSucc x.2.1 ∈ displayArc} (twoEventsRun hQ hL en em) (t' j)
            (N' j))
        ∧ IsTickCount
          {x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) |
            pentaPtr (Fin.last 4) x.2.1 ∈ readyArc 2}
          {x | pentaPtr (Fin.last 4) x.2.1 ∈ displayArc} (twoEventsRun hQ hL en em) tE' NE'
        ∧ (∀ j, IsTickCount
          {x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) |
            pentaPtr j.castSucc x.2.2 ∈ readyArc 2}
          {x | pentaPtr j.castSucc x.2.2 ∈ displayArc} (twoEventsRun hQ hL en em) (s' j)
            (M' j))
        ∧ IsTickCount
          {x : (PentaSigma n × PentaSigma m) × (PentaSigma n × PentaSigma m) |
            pentaPtr (Fin.last 4) x.2.2 ∈ readyArc 2}
          {x | pentaPtr (Fin.last 4) x.2.2 ∈ displayArc} (twoEventsRun hQ hL en em) sF' MF')
      ∧ (MovFit Q N NE (52 * Q) (68 * Q) 0 0
        ∧ (∀ T y, MovFit Q N NE (52 * Q) (68 * Q) T y → ‖y‖ ≤ 537 * Q ∧ |T| ≤ 264 * Q)
        ∧ RestFitFirst Q M MF 0 0
        ∧ (∀ T y, RestFitFirst Q M MF T y → ‖y‖ ≤ 286 * Q ∧ |T| ≤ 197 * Q)
        ∧ ∀ T y T' y', RestFitFirst Q M MF T y → MovFit Q N NE (52 * Q) (68 * Q) T' y' →
          |(boostD fiveDir (3 / 5) (T, y)).1 - T'| ≤ 725 * Q
            ∧ ‖(boostD fiveDir (3 / 5) (T, y)).2 - y'‖ ≤ 1043 * Q)
      ∧ (boostD fiveDir (3 / 5) (3840 * (Q : ℝ), fivePlace (Q : ℝ) (9 / 4) 0 0)
            = (3072 * (Q : ℝ), 0)
        ∧ galileoD fiveDir (3 / 5) (3840 * (Q : ℝ), fivePlace (Q : ℝ) (9 / 4) 0 0)
            = (3840 * (Q : ℝ), 0)
        ∧ MovFit Q N' NE' (64 * Q) (76 * Q) (3072 * Q) 0
        ∧ ¬ MovFit Q N' NE' (64 * Q) (76 * Q) (3840 * Q) 0
        ∧ (∀ T y, MovFit Q N' NE' (64 * Q) (76 * Q) T y →
            ‖y‖ ≤ 715 * Q ∧ |T - 3072 * Q| ≤ 362 * Q)
        ∧ RestFitSecond Q M' MF' (3840 * Q) (fivePlace Q (9 / 4) 0 0)
        ∧ (∀ T y, RestFitSecond Q M' MF' T y →
            ‖y - fivePlace Q (9 / 4) 0 0‖ ≤ 289 * Q ∧ |T - 3840 * Q| ≤ 200 * Q)
        ∧ ∀ T y T' y', RestFitSecond Q M' MF' T y →
          MovFit Q N' NE' (64 * Q) (76 * Q) T' y' →
          |(boostD fiveDir (3 / 5) (T, y)).1 - T'| ≤ 829 * Q
            ∧ ‖(boostD fiveDir (3 / 5) (T, y)).2 - y'‖ ≤ 1227 * Q
            ∧ T' + 206 * Q ≤ (galileoD fiveDir (3 / 5) (T, y)).1)
      ∧ ∀ T₁ y₁ T₂ y₂, RestFitFirst Q M MF T₁ y₁ → RestFitSecond Q M' MF' T₂ y₂ →
        3443 * Q ≤ T₂ - T₁ ∧ ‖(T₂ - T₁)⁻¹ • (y₂ - y₁) - (3 / 5 : ℝ) • fiveDir‖ ≤ 1 / 4 := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := (Fin 3 → ZMod L) × (Fin 2 × Fin 2)))
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2))
  -- the four groups of five counts, each of its own flow
  obtain ⟨N, NE, hN, hNE, hmfit, hmchart⟩ := torus_moving_group_chart (a := a) (b := b) hL hQ
    (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) t ht1 ht2 htE1 htE2
  obtain ⟨M, MF, hM, hMF, hrfit, hrchart⟩ := torus_rest_first_event_chart (a := a) hL hQ
    (Fintype.equivFinOfCardEq ha) s hs1 hs2 hsF1 hsF2
  obtain ⟨hb2, hg2, N', NE', M', MF', hN', hNE', hmfit', hmchart', hgal', hM', hMF', hrfit',
    hrchart', hcmp'⟩ := torus_two_groups_second_event (a := a) (b := b) hL hQ
    (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) t' ht1' ht2' htE1' htE2' s'
    hs1' hs2' hsF1' hsF2'
  -- hermiticity
  have hD := latticeDiracHam_isHermitian (L := L) cliffordThree 2 fastMu
  have hDev := deviceHamD_isHermitian (L := L) cliffordThree 2 movMu (movMu + 16 / (Q : ℝ))
  have hC := tickClockH_isHermitian (50 / (Q : ℝ))
  have hG1 : ∀ i, (movGatesFirst L Q i).IsHermitian := fun i => by
    unfold movGatesFirst
    exact gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
      have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
      simp [levelSwap, h1])
  have hG2 : ∀ i, (movGatesSecond L Q i).IsHermitian := fun i => by
    unfold movGatesSecond
    exact gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
      have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
      simp [levelSwap, h1])
  have hR1 : ∀ i, (restGatesFirst L Q i).IsHermitian := fun i => by
    unfold restGatesFirst
    exact gateOp_isHermitian _ _ _ tickClockY_isHermitian (fun i j hij => absurd rfl hij)
  have hR2 : ∀ i, (restGatesSecond L Q i).IsHermitian := fun i => by
    unfold restGatesSecond
    exact gateOp_isHermitian _ _ _ tickClockY_isHermitian (fun i j hij => absurd rfl hij)
  -- the twenty counts
  have c11 := fun j : Fin 4 => twoEventsRun_tick_movFirst hQ hL en em j.castSucc
    (pairFiveRun_tickCount (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) en hD hDev
      hG1 (msgRays hQ hL) (fun _ => Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))
      (16 / (10 * (Q : ℝ))) j.castSucc (by
        simp only [movGatesFirst, msgRays, Fin.snoc_castSucc]
        exact hN j))
  have c11' := twoEventsRun_tick_movFirst hQ hL en em (Fin.last 4)
    (pairFiveRun_tickCount (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) en hD hDev
      hG1 (msgRays hQ hL) (fun _ => Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))
      (16 / (10 * (Q : ℝ))) (Fin.last 4) (by
        simp only [movGatesFirst, msgRays, Fin.snoc_last]
        exact hNE))
  have c12 := fun j : Fin 4 => twoEventsRun_tick_restFirst hQ hL en em j.castSucc
    (pairFiveRun_tickCount (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2)) em hD hC
      hR1 (msgRays hQ hL) (fun _ => Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
      (50 / (8 * (Q : ℝ))) j.castSucc (by
        simp only [restGatesFirst, msgRays, Fin.snoc_castSucc]
        exact hM j))
  have c12' := twoEventsRun_tick_restFirst hQ hL en em (Fin.last 4)
    (pairFiveRun_tickCount (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2)) em hD hC
      hR1 (msgRays hQ hL) (fun _ => Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
      (50 / (8 * (Q : ℝ))) (Fin.last 4) (by
        simp only [restGatesFirst, msgRays, Fin.snoc_last]
        exact hMF))
  have c21 := fun j : Fin 4 => twoEventsRun_tick_movSecond hQ hL en em j.castSucc
    (pairFiveRun_tickCount (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) en hD hDev
      hG2 (msgRays hQ hL) (fun _ => Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))
      (16 / (10 * (Q : ℝ))) j.castSucc (by
        simp only [movGatesSecond, msgRays, Fin.snoc_castSucc]
        exact hN' j))
  have c21' := twoEventsRun_tick_movSecond hQ hL en em (Fin.last 4)
    (pairFiveRun_tickCount (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) en hD hDev
      hG2 (msgRays hQ hL) (fun _ => Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))
      (16 / (10 * (Q : ℝ))) (Fin.last 4) (by
        simp only [movGatesSecond, msgRays, Fin.snoc_last]
        exact hNE'))
  have c22 := fun j : Fin 4 => twoEventsRun_tick_restSecond hQ hL en em j.castSucc
    (pairFiveRun_tickCount (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2)) em hD hC
      hR2 (msgRays hQ hL) (fun _ => Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
      (50 / (8 * (Q : ℝ))) j.castSucc (by
        simp only [restGatesSecond, msgRays, Fin.snoc_castSucc]
        exact hM' j))
  have c22' := twoEventsRun_tick_restSecond hQ hL en em (Fin.last 4)
    (pairFiveRun_tickCount (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2)) em hD hC
      hR2 (msgRays hQ hL) (fun _ => Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
      (50 / (8 * (Q : ℝ))) (Fin.last 4) (by
        simp only [restGatesSecond, msgRays, Fin.snoc_last]
        exact hMF'))
  refine ⟨N, NE, M, MF, N', NE', M', MF', ⟨c11, c11', c12, c12', c21, c21', c22, c22'⟩,
    ⟨hmfit, fun T y h => hmchart T y h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2, hrfit,
      fun T y h => hrchart T y h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2, ?_⟩,
    ⟨hb2, hg2, hmfit', hgal', fun T y h => hmchart' T y h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2,
      hrfit', fun T y h => hrchart' T y h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2,
      fun T y T' y' fr fm => hcmp' T y T' y' fr.1 fr.2.1 fr.2.2.1 fr.2.2.2.1 fr.2.2.2.2 fm.1
        fm.2.1 fm.2.2.1 fm.2.2.2.1 fm.2.2.2.2⟩, ?_⟩
  rotate_left
  -- the velocity read by the resting group
  · intro T₁ y₁ T₂ y₂ f1 f2
    obtain ⟨hy₁, hT₁⟩ := hrchart T₁ y₁ f1.1 f1.2.1 f1.2.2.1 f1.2.2.2.1 f1.2.2.2.2
    obtain ⟨hy₂, hT₂⟩ := hrchart' T₂ y₂ f2.1 f2.2.1 f2.2.2.1 f2.2.2.2.1 f2.2.2.2.2
    have hy₁' : ‖y₁ - 0‖ ≤ 286 * (Q : ℝ) := by rw [sub_zero]; exact hy₁
    have hT₁' : |T₁ - 0| ≤ 197 * (Q : ℝ) := by rw [sub_zero]; exact hT₁
    obtain ⟨v1, v2⟩ := velocity_read_of_charts norm_fiveDir (fivePlace_second_event (Q : ℝ))
      hy₁' hT₁' hy₂ hT₂ (by linarith)
    refine ⟨by linarith, v2.trans ?_⟩
    rw [div_le_iff₀ (by linarith), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
    linarith
  -- the first event's comparison
  intro T y T' y' fr fm
  obtain ⟨hy, hT⟩ := hrchart T y fr.1 fr.2.1 fr.2.2.1 fr.2.2.2.1 fr.2.2.2.2
  obtain ⟨hy', hT'⟩ := hmchart T' y' fm.1 fm.2.1 fm.2.2.1 fm.2.2.2.1 fm.2.2.2.2
  have hy0 : ‖y - 0‖ ≤ 286 * (Q : ℝ) := by rw [sub_zero]; exact hy
  have hT0 : |T - 0| ≤ 197 * (Q : ℝ) := by rw [sub_zero]; exact hT
  have hy0' : ‖y' - 0‖ ≤ 537 * (Q : ℝ) := by rw [sub_zero]; exact hy'
  have hT0' : |T' - 0| ≤ 264 * (Q : ℝ) := by rw [sub_zero]; exact hT'
  obtain ⟨c1, c2⟩ := boostD_fiveDir_chart_near boostD_fiveDir_zero hy0 hT0 hy0' hT0'
  exact ⟨c1.trans (by linarith), c2.trans (by linarith)⟩

end Runs

end CSD.RecordLayer

end
