/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TowerRecordDynamics
public import CsdLean4.RecordLayer.UnifiedTorusOneArena
public import CsdLean4.RecordLayer.MeetingOperationalEvent

/-!
# One carrier with satellites of any kinds, in one flow

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (one arena for the limiting speed), towards #298 and #446. No new assumption.

`RecordLayer/CopiesCarrier.lean` puts `n` copies of one system in one carrier. Here the
systems need not be alike: a first system with index `M` and a tail `X₁ × (X₂ × ⋯)` of systems
of any index types, each with its own matrix, with no term between them. An observable of the
first system and one member of the tail is read on the whole as `pairObs σ G`, and along the
uncoupled orbit of a product ray its pointer's displacement is that for the two systems alone.
With `RecordLayer/TowerRun.lean` this puts the pointers of many two-system flows in one flow
and carries their tick counts over without change.

* `starHead`, `starSkip`, `starHead_ray`, `starSkip_ray` — the relabelling that brings the
  first system and one member of the tail to the front;
* `IsSat`, `isSat_head`, `IsSat.skip` — "this member of the tail is a satellite": along the
  tail's uncoupled orbit the relabelled product is the product;
* ★★ `IsSat.freeShift_pairObs` — **the displacement of a pointer on an observable of the first
  system and a satellite is the displacement for those two alone**;
* `freeShift_kronecker_one` — the same for an observable of the first system alone;
* `freeShift_congr_matrix`, ★ `towerGatedRun_pointer_of_lift_eq_zero` — on the fibre where
  every profile vanishes the pointers of the tower's flow move by `freeShift` of the uncoupled
  matrix;
* `coincFlow_snd_scaled` — the gated pointer of a two-system flow on that fibre;
* ★ `isTickCount_congr_proj` — two histories whose pointers agree at every time have the same
  tick counts;
* `pointer_count_zero_of_le`, `pointer_count_one_of_mem` — a pointer started at `1/12` that
  only advances has counted `0` while its displacement is at most `1/4`, and `1` while it is
  in `(1/4, 5/4]`.

## Exact scope

* **A product start and the uncoupled orbit only**, as in `RecordLayer/CopiesCarrier.lean`:
  nothing about a ray that is not a product, nothing off the fibre where the profiles vanish.
* **No term between the systems.** The whole's matrix is the sum of the systems' matrices.
* **No carrier, gate or clock is chosen here.**

References: `specs/BACKLOG.md` #447; `RecordLayer/CopiesCarrier.lean` (`swapFront`,
`prodRay_swapFront`, `prodRay_prodAssoc`, `idxArenaEquiv_trans`);
`RecordLayer/UnifiedTripleCarrier.lean` (`pairObs`, `arenaObs_pairObs_of_eq`);
`RecordLayer/TowerRun.lean` (`towerGatedRun_pointer`, `fibreHn`);
`RecordLayer/UnifiedTorusOneArena.lean` (`coincFlow_snd`); `RecordLayer/TickCountLaw.lean`
(`isTickCount_pointer`, `mem_tickIndices`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The relabellings -/

section Relabel

variable (M X Y μ R : Type*)

/-- The first system and the head of the tail, brought to the front. -/
def starHead : (M × X) × R ≃ M × (X × R) := Equiv.prodAssoc M X R

variable {M X μ R}

/-- The first system and a member of the tail behind `Y`, brought to the front. -/
def starSkip (σ : (M × X) × μ ≃ M × R) : (M × X) × (Y × μ) ≃ M × (Y × R) :=
  (swapFront (M × X) Y μ).trans ((Equiv.prodCongr (Equiv.refl Y) σ).trans (swapFront Y M R))

variable [Fintype M] [Fintype X] [Fintype Y] [Fintype μ] [Fintype R]

theorem starHead_ray (m : GenArena M) (x : GenArena X) (r : GenArena R) :
    idxArenaEquiv (starHead M X R) (prodRay (prodRay m x) r) = prodRay m (prodRay x r) :=
  prodRay_prodAssoc m x r

variable {Y}

theorem starSkip_ray {σ : (M × X) × μ ≃ M × R} {m : GenArena M} {x : GenArena X}
    {s : GenArena μ} {r : GenArena R}
    (h : idxArenaEquiv σ (prodRay (prodRay m x) s) = prodRay m r) (y : GenArena Y) :
    idxArenaEquiv (starSkip Y σ) (prodRay (prodRay m x) (prodRay y s))
      = prodRay m (prodRay y r) := by
  rw [starSkip, idxArenaEquiv_trans, prodRay_swapFront, idxArenaEquiv_trans,
    idxArenaEquiv_prodCongr_prodRay, idxArenaEquiv_refl, h, prodRay_swapFront]

end Relabel

/-! ### Satellites -/

section Sat

variable {M X Y μ R : Type*} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype μ] [DecidableEq μ] [Fintype R] [DecidableEq R]
  {HM : Matrix M M ℂ} {C : Matrix X X ℂ} {HY : Matrix Y Y ℂ} {HR : Matrix R R ℂ}

/-- **A satellite of the tail.** The system with matrix `C` and ray `q` sits in the tail with
matrix `HR` and ray `ρ`, by the relabelling `σ`: at every time, the first system's ray, the
satellite's ray on its own orbit and some ray of the others, relabelled, is the product of the
first system's ray and the tail's ray on its orbit. -/
def IsSat (hC : C.IsHermitian) (hR : HR.IsHermitian) (σ : (M × X) × μ ≃ M × R)
    (q : GenArena X) (ρ : GenArena R) : Prop :=
  ∃ s : ℝ → GenArena μ, ∀ (u : ℝ) (m : GenArena M),
    idxArenaEquiv σ (prodRay (prodRay m (arenaKick (idxFreeU hC u) q)) (s u))
      = prodRay m (arenaKick (idxFreeU hR u) ρ)

omit [DecidableEq M] in
/-- The head of the tail is a satellite. -/
theorem isSat_head (hC : C.IsHermitian) (hR : HR.IsHermitian) (q : GenArena X)
    (ρ : GenArena R) :
    IsSat (M := M) hC (compositeH_isHermitian hC hR) (starHead M X R) q (prodRay q ρ) :=
  ⟨fun u => arenaKick (idxFreeU hR u) ρ, fun u m => by
    rw [arenaKick_idxFreeU_composite hC hR]
    exact starHead_ray m _ _⟩

omit [DecidableEq M] [DecidableEq μ] in
/-- A satellite of the tail is a satellite of the tail with one more system in front. -/
theorem IsSat.skip {hC : C.IsHermitian} {hR : HR.IsHermitian} {σ : (M × X) × μ ≃ M × R}
    {q : GenArena X} {ρ : GenArena R} (h : IsSat hC hR σ q ρ) (hY : HY.IsHermitian)
    (y : GenArena Y) :
    IsSat hC (compositeH_isHermitian hY hR) (starSkip Y σ) q (prodRay y ρ) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun u => prodRay (arenaKick (idxFreeU hY u) y) (s u), fun u m => ?_⟩
  rw [arenaKick_idxFreeU_composite hY hR]
  exact starSkip_ray (hs u m) _

/-- ★★ **An observable of the first system and a satellite, read on the whole.** Along the
uncoupled orbit from the product ray its pointer's displacement is that for those two systems
alone. -/
theorem IsSat.freeShift_pairObs {hC : C.IsHermitian} {hR : HR.IsHermitian}
    {σ : (M × X) × μ ≃ M × R} {q : GenArena X} {ρ : GenArena R} (h : IsSat hC hR σ q ρ)
    (hM : HM.IsHermitian) (G : Matrix (M × X) (M × X) ℂ) (z : ℝ) (m : GenArena M) (t : ℝ) :
    freeShift (compositeH_isHermitian hM hR) (pairObs σ G) z (prodRay m ρ) t
      = freeShift (compositeH_isHermitian hM hC) G z (prodRay m q) t := by
  obtain ⟨s, hs⟩ := h
  simp only [freeShift, arenaKick_idxFreeU_composite hM hR, arenaKick_idxFreeU_composite hM hC]
  exact congrArg (fun x => -2 * z * x) (intervalIntegral.integral_congr fun u _ =>
    arenaObs_pairObs_of_eq σ G (hs u _))

/-- An observable of the first system alone, read on the whole: its pointer's displacement is
that for the first system alone. -/
theorem freeShift_kronecker_one (hM : HM.IsHermitian) (hR : HR.IsHermitian)
    (G : Matrix M M ℂ) (z : ℝ) (m : GenArena M) (ρ : GenArena R) (t : ℝ) :
    freeShift (compositeH_isHermitian hM hR) (G ⊗ₖ (1 : Matrix R R ℂ)) z (prodRay m ρ) t
      = freeShift hM G z m t := by
  simp only [freeShift, arenaKick_idxFreeU_composite hM hR, arenaObs_kronecker_one]

end Sat

/-! ### The tower's flow on the fibre where every profile vanishes -/

section Fibre

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- The displacement depends on the matrix, not on the proof that it is Hermitian. -/
theorem freeShift_congr_matrix {H H' : Matrix ν ν ℂ} (h : H = H') (hH : H.IsHermitian)
    (hH' : H'.IsHermitian) (G : Matrix ν ν ℂ) (z : ℝ) (p : GenArena ν) (t : ℝ) :
    freeShift hH G z p t = freeShift hH' G z p t := by
  subst h
  rfl

variable {N : ℕ} (e : ν ≃ Fin (N + 1)) {H : Matrix ν ν ℂ} {G : ℕ → Matrix ν ν ℂ}
  {f : ℕ → ℝ → ℝ}

/-- ★ **The pointers of the tower's flow on the fibre where every profile vanishes.** Pointer
`j` is at `pshift (freeShift G_j z_j p t)` of its start along the orbit of the uncoupled
matrix. -/
theorem towerGatedRun_pointer_of_lift_eq_zero (hH : H.IsHermitian)
    (hG : ∀ j, (G j).IsHermitian) (hf : ∀ j, Function.Periodic (f j) 1)
    (hc : ∀ j, ContDiff ℝ ∞ (f j)) (n : ℕ) (p : GenArena ν) (θ : ℕ → KTorus)
    (h0 : ∀ j, (hf j).lift (θ j).2 = 0) (t : ℝ) (j : Fin (n + 1)) :
    towerPointers N n (towerGatedRun e H G hf hc n p θ t) j
      = pshift (freeShift hH (G j) ((hf j).deriv_periodic.lift (θ j).2) p t) (θ j) := by
  have eH : fibreHn H G (fun j => (hf j).lift (θ j).2) n = H := by
    rw [funext h0]
    simp [fibreHn]
  have hF : (fibreHn H G (fun j => (hf j).lift (θ j).2) n).IsHermitian := by
    rw [eH]
    exact hH
  rw [towerGatedRun_pointer e hH hG hf hc n p θ hF t j, freeShift_congr_matrix eH hF hH]

end Fibre

/-! ### The gated pointer of a two-system flow -/

section Pair

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {a b : ℕ}
  (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1))
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {G₂ : Matrix (ι × κ) (ι × κ) ℂ}

/-- **The gated pointer of a two-system flow** from a product ray, the first pointer on the
arrival fibre and the gated one at `(1/12, 0)` with the profile `scaledTrainF c`: it is at
`pshift (freeShift G₂ (−c))` of its start. -/
theorem coincFlow_snd_scaled (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₂ : G₂.IsHermitian) (c : ℝ) (t : ℝ) (p : GenArena ι) (q : GenArena κ) :
    (coincFlow e₁ e₂ A₀ C₀ 0 G₂ trainF_periodic (scaledTrainF_periodic c) contDiff_trainF
        (contDiff_scaledTrainF c) t
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), arrivalFibre),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))).2
      = pshift (freeShift (compositeH_isHermitian hA hC) G₂ (-c) (prodRay p q) t)
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) := by
  rw [coincFlow_snd e₁ e₂ hA hC Matrix.isHermitian_zero hG₂ trainF_periodic
    (scaledTrainF_periodic c) contDiff_trainF (contDiff_scaledTrainF c) t p q
    (θ := arrivalFibre) (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero c)]
  show pshift (freeShift _ G₂
    ((scaledTrainF_periodic c).deriv_periodic.lift (0 : AddCircle (1 : ℝ))) _ t) _ = _
  rw [scaledTrainF_deriv_lift_zero]

end Pair

/-! ### Tick counts -/

section Counts

variable {X Y K : Type*} {π₁ : X → K} {π₂ : Y → K} {Rs Ds : Set K} {γ₁ : ℝ → X}
  {γ₂ : ℝ → Y}

/-- ★ **Two histories whose pointers agree at every time have the same tick counts.** -/
theorem isTickCount_congr_proj (h : ∀ s, π₁ (γ₁ s) = π₂ (γ₂ s)) (T : ℝ) (n : ℕ) :
    IsTickCount {x : X | π₁ x ∈ Rs} {x : X | π₁ x ∈ Ds} γ₁ T n
      ↔ IsTickCount {y : Y | π₂ y ∈ Rs} {y : Y | π₂ y ∈ Ds} γ₂ T n := by
  unfold IsTickCount HasTicks
  simp only [Set.mem_ofPred_eq, h]

end Counts

section PointerCount

variable {X : Type*} {π : X → KTorus} {γ : ℝ → X} {D : ℝ → ℝ} {T : ℝ}
  {φ : AddCircle (1 : ℝ)}

/-- **No tick while the displacement is at most `1/4`.** A pointer started at `1/12` whose
angle only advances on `[0, T]`, by `D`: if `D T ≤ 1/4` its count at `T` is `0`. -/
theorem pointer_count_zero_of_le (hT : 0 ≤ T) (hD : ContinuousOn D (Icc 0 T))
    (hm : MonotoneOn D (Icc 0 T)) (hD0 : D 0 = 0)
    (hγ : ∀ t, 0 ≤ t → t ≤ T →
      π (γ t) = pshift (D t) ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), φ))
    (h : D T ≤ 1 / 4) :
    IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ T 0 := by
  have hrep : rep ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), φ).1 = 1 / 12 :=
    rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  have hc := isTickCount_pointer (π := π) (γ := γ)
    (q := ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), φ)) hT hD hm hD0 hγ
  rw [hrep] at hc
  have hz : (tickIndices (1 / 6) (1 / 3) (1 / 12) (D T)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro m hm'
    obtain ⟨h2, h3⟩ := mem_tickIndices.1 hm'
    have h4 : (m : ℝ) < 0 := by linarith
    have h5 : (-1 : ℝ) < m := by linarith
    have h6 : m < 0 := by exact_mod_cast h4
    have h7 : (-1 : ℤ) < m := by exact_mod_cast h5
    omega
  rwa [hz] at hc

/-- **One tick while the displacement is in `(1/4, 5/4]`.** A pointer started at `1/12` whose
angle only advances on `[0, T]`, by `D`: if `1/4 < D T ≤ 5/4` its count at `T` is `1`. -/
theorem pointer_count_one_of_mem (hT : 0 ≤ T) (hD : ContinuousOn D (Icc 0 T))
    (hm : MonotoneOn D (Icc 0 T)) (hD0 : D 0 = 0)
    (hγ : ∀ t, 0 ≤ t → t ≤ T →
      π (γ t) = pshift (D t) ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), φ))
    (h1 : 1 / 4 < D T) (h2 : D T ≤ 5 / 4) :
    IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ T 1 := by
  have hrep : rep ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), φ).1 = 1 / 12 :=
    rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  have hc := isTickCount_pointer (π := π) (γ := γ)
    (q := ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), φ)) hT hD hm hD0 hγ
  rw [hrep] at hc
  have hz : tickIndices (1 / 6) (1 / 3) (1 / 12) (D T) = {0} := by
    ext m
    rw [mem_tickIndices, Finset.mem_singleton]
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : (m : ℝ) < 1 := by linarith
      have h6 : (-1 : ℝ) < m := by linarith
      have h7 : m < 1 := by exact_mod_cast h5
      have h8 : (-1 : ℤ) < m := by exact_mod_cast h6
      omega
    · rintro rfl
      constructor <;> push_cast <;> linarith
  rwa [hz, Finset.card_singleton] at hc

end PointerCount

end CSD.RecordLayer

end
