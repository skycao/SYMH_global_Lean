/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Heat.LocalizedRayTransport
public import YangMillsGlobal.YMFlow.Defs
public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantGradientEnergy
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import YangMillsGlobal.Heat.CurvatureGradientLocalization
import YangMillsGlobal.Heat.Monotonicity
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.Abel

/-! # Covariant Laplacian and heat equation for transported operator columns

The operator has a covariant terminal index and a fixed source index. The forward product
rule applied to `q = P v` gives the Cartesian conjugated equation used in L5579–5590 of
`Yang-Mills_Global.tex`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal

section Column

variable {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The infinitesimal action on the terminal index of an operator. -/
@[expose] noncomputable def leftOperatorAct (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) :
    𝔤 →ₗ[ℝ] (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) :=
  let toContinuous : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E) := LinearMap.toContinuousLinearMap
  (ContinuousLinearMap.coeLM ℝ).comp
    ((ContinuousLinearMap.compL ℝ E E E).toLinearMap.comp (toContinuous.toLinearMap.comp act))

/-- The left action is composition with the action on the column value. -/
theorem leftOperatorAct_apply (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (X : 𝔤)
    (G : E →L[ℝ] E) (u : E) : leftOperatorAct act X G u = act X (G u) := by
  simp [leftOperatorAct]

private theorem leftOperatorAct_equivariant (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (X : 𝔤) (G : E →L[ℝ] E) (u : E) :
    act X (ContinuousLinearMap.id ℝ (E →L[ℝ] E) G u) =
      ContinuousLinearMap.id ℝ (E →L[ℝ] E) (leftOperatorAct act X G) u +
        ContinuousLinearMap.id ℝ (E →L[ℝ] E) G ((0 : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) X u) := by
  simp [leftOperatorAct_apply]

end FiniteDimensional

private theorem covD_zero_act (A : Torus2 → OneFormVal 𝔤) (l : Fin 2) (u : Torus2 → E) :
    covD (0 : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) A l u = torusPartial l u := by
  funext y
  simp [covD]

private theorem covLap_zero_act (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (x : Torus2) :
    covLap (0 : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) A u x = flatLap u x := by
  simp only [covLap, flatLap, covD_zero_act]

variable [FiniteDimensional ℝ E]

/-- Evaluating the operator covariant derivative on a fixed vector gives the derivative of
that transported column. -/
theorem covD_leftOperatorAct_apply (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) {P : Torus2 → E →L[ℝ] E}
    (hP : Differentiable ℝ (P ∘ torusProj)) (l : Fin 2) (x : Torus2) (w : E) :
    covD (leftOperatorAct act) A l P x w = covD act A l (fun y => P y w) x := by
  have h := covD_bilin_apply (leftOperatorAct act) (0 : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) act
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (leftOperatorAct_equivariant act) A
    (v := fun _ : Torus2 => w) hP (differentiable_const w) l x
  have hzero : torusPartial l (fun _ : Torus2 => w) x = 0 := by
    simp [torusPartial]
  simpa only [ContinuousLinearMap.id_apply, covD_zero_act, hzero, map_zero, add_zero] using h.symm

variable [FiniteDimensional ℝ 𝔤]

/-- The covariant Laplacian of an operator field applied to a variable column. -/
theorem covLap_operator_apply (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj))
    {P : Torus2 → E →L[ℝ] E} {v : Torus2 → E}
    (hP : ContDiff ℝ 2 (P ∘ torusProj)) (hv : ContDiff ℝ 2 (v ∘ torusProj)) (x : Torus2) :
    covLap act A (fun y => P y (v y)) x =
      covLap (leftOperatorAct act) A P x (v x)
        + (2 : ℝ) • (∑ l : Fin 2, covD (leftOperatorAct act) A l P x (torusPartial l v x))
        + P x (flatLap v x) := by
  simpa only [ContinuousLinearMap.id_apply, covD_zero_act, covLap_zero_act] using
    covLap_bilin_apply (leftOperatorAct act) (0 : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) act
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (leftOperatorAct_equivariant act) hA hP hv x

/-- Pointwise conjugation of the heat equation for `q = P v` by a left inverse of `P`.
The curvature potential in L5590 is supplied as the source term `R` in applications. -/
theorem sub_flatLap_eq_conj_of_hasDerivAt (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj))
    {P : ℝ → Torus2 → E →L[ℝ] E} {v : ℝ → Torus2 → E} {t : ℝ} {x : Torus2}
    (hP : ContDiff ℝ 2 (P t ∘ torusProj)) (hv : ContDiff ℝ 2 (v t ∘ torusProj))
    {g : E →L[ℝ] E} {p R : E} (hPt : HasDerivAt (fun s => P s x) g t)
    (hvt : HasDerivAt (fun s => v s x) p t)
    (hq : HasDerivAt (fun s => P s x (v s x))
      (covLap act A (fun y => P t y (v t y)) x + R) t)
    {Pinv : E →L[ℝ] E} (hLeft : ∀ w, Pinv (P t x w) = w) :
    p - flatLap (v t) x =
      -Pinv ((g - covLap (leftOperatorAct act) A (P t) x) (v t x))
        + (2 : ℝ) • (∑ l : Fin 2,
            Pinv (covD (leftOperatorAct act) A l (P t) x (torusPartial l (v t) x)))
        + Pinv R := by
  have h := hasDerivAt_bilin_heat (leftOperatorAct act) (0 : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) act
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (leftOperatorAct_equivariant act) hA hP hv hPt hvt
  simp only [ContinuousLinearMap.id_apply, covD_zero_act, covLap_zero_act] at h
  have heq := add_left_cancel (h.unique hq)
  have hcol : P t x (p - flatLap (v t) x) =
      R - (g - covLap (leftOperatorAct act) A (P t) x) (v t x)
        + (2 : ℝ) • (∑ l : Fin 2,
            covD (leftOperatorAct act) A l (P t) x (torusPartial l (v t) x)) := by
    rw [← heq]
    abel
  calc
    _ = Pinv (P t x (p - flatLap (v t) x)) := (hLeft _).symm
    _ = _ := by
      rw [hcol]
      simp only [map_add, map_sub, map_smul, map_sum]
      abel

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem covLap_eq_of_eventuallyEq (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) {u v : Torus2 → E} {x : Torus2} (h : u =ᶠ[𝓝 x] v) :
    covLap act A u x = covLap act A v x := by
  have hD (j : Fin 2) : covD act A j u =ᶠ[𝓝 x] covD act A j v := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    simp only [covD, torusPartial_congr_of_eventuallyEq hy j, hy.eq_of_nhds]
  unfold covLap
  refine Finset.sum_congr rfl fun j _ => ?_
  change torusPartial j (covD act A j u) x + act (A x j) (covD act A j u x) =
    torusPartial j (covD act A j v) x + act (A x j) (covD act A j v x)
  rw [torusPartial_congr_of_eventuallyEq (hD j) j, (hD j).eq_of_nhds]

end Column

section LocalizedTransport

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Actual localized ray transport viewed as an operator on the source fiber. -/
@[expose] noncomputable def localizedRayTransportOperator
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ)) (ψ : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) (lag : ℝ)
    (z : Torus2) : E →L[ℝ] E :=
  ψ (centredCellLift y z - y) •
    transportAlongRay act hSkew hB y lag (centredCellLift y z - y) 1

/-- Smoothness of the localized operator on the lifted positive-lag slab. -/
theorem contDiffOn_localizedRayTransportOperator
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ}) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) =>
      localizedRayTransportOperator act hSkew hB.continuousOn ψ y q.1 (torusProj q.2))
      (Ioo 0 (T - s) ×ˢ univ) := by
  apply contDiffOn_clm_apply.mpr
  intro e
  exact contDiffOn_localizedRayTransportField_torusProj act hSkew hB y e hψ hρ hψρ

/-- Reusable classical-column version of the transport-conjugated equation (L5569–5590).
For any `Q` that is a classical solution of the real `covLapCurv` heat equation on `Icc a T`
with `a < t < T` and `s < t`, the ray-transport conjugate `u = Pᵀ Q`, with
`P r = localizedRayTransportOperator … (r - s)`, satisfies the Cartesian conjugated equation
at `(t, x)` on the cutoff plateau. No positivity of `s` and no relation `s < a` is needed. -/
theorem deriv_transportConjugated_of_isClassicalSolOn_column
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s a t T : ℝ} (ht : t ∈ Ioo s T) (hat : a < t)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    (Q : ℝ → Torus2 → OneFormVal E)
    (hKcl : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a T) Q)
    (y : Fin 2 → ℝ)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    {x : Torus2} (hplateau : ∀ᶠ z in 𝓝 x, ψ (centredCellLift y z - y) = 1) :
    let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
    let D := oneFormDiagonalAction act
    let P (r : ℝ) (z : Torus2) := localizedRayTransportOperator D
      (oneFormDiagonalAction_inner_skew act hSkew) hB.continuousOn ψ y (r - s) z
    let u (r : ℝ) (z : Torus2) := (P r z).adjoint (Q r z)
    deriv (fun r => u r x) t - flatLap (u t) x =
      -(P t x).adjoint ((deriv (fun r => P r x) t - covLap (leftOperatorAct D) (B t) (P t) x)
        (u t x)) + (2 : ℝ) • (∑ j : Fin 2,
          (P t x).adjoint (covD (leftOperatorAct D) (B t) j (P t) x (torusPartial j (u t) x)))
        + (2 : ℝ) • (P t x).adjoint (curvAct S act (B t) x (Q t x)) := by
  intro _ D P u
  have hBs : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (hB.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨Ioo_subset_Icc_self ht, mem_univ _⟩)).of_le (by simp)
  have hQs : ContDiff ℝ 2 (Q t ∘ torusProj) :=
    (hKcl.1.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨⟨hat.le, ht.2.le⟩, mem_univ _⟩)).of_le (by simp)
  have hQt := hKcl.2 t (by rw [interior_Icc]; exact ⟨hat, ht.2⟩) x
  have hLag : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) =>
      P q.1 (torusProj q.2)) (Ioo s T ×ˢ univ) := by
    have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => (q.1 - s, q.2)) :=
      (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    exact (contDiffOn_localizedRayTransportOperator D (oneFormDiagonalAction_inner_skew act hSkew)
      hB y hψ hρ hψρ).comp hshift.contDiffOn
      (fun q hq => ⟨⟨sub_pos.mpr hq.1.1, sub_lt_sub_right hq.1.2 s⟩, hq.2⟩)
  have hPs : ContDiff ℝ 2 (P t ∘ torusProj) :=
    (hLag.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨ht, mem_univ _⟩)).of_le (by simp)
  have hPt : DifferentiableAt ℝ (fun r => P r x) t := by
    obtain ⟨z, hz⟩ := torusProj_surjective x
    rw [← hz]
    have hline : ContDiffOn ℝ (⊤ : ℕ∞) (fun r => P r (torusProj z)) (Ioo s T) :=
      hLag.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun r hr => ⟨hr, mem_univ z⟩)
    exact (hline.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
  let adj : (OneFormVal E →L[ℝ] OneFormVal E) →L[ℝ] OneFormVal E →L[ℝ] OneFormVal E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hus : ContDiff ℝ 2 (u t ∘ torusProj) :=
    (adj.contDiff.comp hPs).clm_apply hQs
  have hut : DifferentiableAt ℝ (fun r => u r x) t :=
    (adj.differentiableAt.comp t hPt).clm_apply hQt.differentiableAt
  have hInv (r : ℝ) (hr : r ∈ Ioo s T) (z : Torus2) (hz : ψ (centredCellLift y z - y) = 1) :
      (P r z).adjoint.comp (P r z) = ContinuousLinearMap.id ℝ (OneFormVal E) ∧
        (P r z).comp (P r z).adjoint = ContinuousLinearMap.id ℝ (OneFormVal E) := by
    simpa only [P, localizedRayTransportOperator, hz, one_smul] using
      transportAlongRay_adjoint_inverse D (oneFormDiagonalAction_inner_skew act hSkew)
        hB.continuousOn y (centredCellLift y z - y)
        (lag := r - s) ⟨(sub_pos.mpr hr.1).le, (sub_lt_sub_right hr.2 s).le⟩
        (r := 1) ⟨zero_le_one, le_rfl⟩
  have hRecon (r : ℝ) (hr : r ∈ Ioo s T) (z : Torus2) (hz : ψ (centredCellLift y z - y) = 1) :
      P r z (u r z) = Q r z := congrArg (fun L : OneFormVal E →L[ℝ] OneFormVal E =>
        L (Q r z)) (hInv r hr z hz).2
  have hNearX : (fun z => P t z (u t z)) =ᶠ[𝓝 x] Q t :=
    hplateau.mono fun z hz => hRecon t ht z hz
  have hNearT : (fun r => P r x (u r x)) =ᶠ[𝓝 t] fun r => Q r x := by
    have hmem : ∀ᶠ r in 𝓝 t, r ∈ Ioo s T := Ioo_mem_nhds ht.1 ht.2
    exact hmem.mono fun r hr => hRecon r hr x hplateau.self_of_nhds
  have hL : covLap D (B t) (Q t) x = covLapOneForm act (B t) (Q t) x := by
    apply PiLp.ext
    intro j
    exact covLap_oneFormDiagonalAction_apply act hBs hQs j x
  change HasDerivAt (fun r => Q r x)
    (covLapOneForm act (B t) (Q t) x + (2 : ℝ) • curvAct S act (B t) x (Q t x)) t at hQt
  rw [← hL, ← covLap_eq_of_eventuallyEq D (B t) hNearX] at hQt
  have hLeft (w : OneFormVal E) : (P t x).adjoint (P t x w) = w :=
    congrArg (fun L : OneFormVal E →L[ℝ] OneFormVal E => L w)
      (hInv t ht x hplateau.self_of_nhds).1
  simpa only [map_smul] using sub_flatLap_eq_conj_of_hasDerivAt D hBs hPs hus
    hPt.hasDerivAt hut.hasDerivAt (hQt.congr_of_eventuallyEq hNearT) hLeft

/-- The actual curvature kernel in the ray-transport frame satisfies the Cartesian
conjugated equation on the cutoff plateau (L5590). -/
theorem deriv_transportConjugated_isCovHeatKernelCurv_column
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s t T : ℝ} (hs : 0 < s) (ht : t ∈ Ioo s T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {K : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hK : IsCovHeatKernelCurv S act T B K) (y : Fin 2 → ℝ) (e : OneFormVal E)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    {x : Torus2} (hplateau : ∀ᶠ z in 𝓝 x, ψ (centredCellLift y z - y) = 1) :
    let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
    let D := oneFormDiagonalAction act
    let P (r : ℝ) (z : Torus2) := localizedRayTransportOperator D
      (oneFormDiagonalAction_inner_skew act hSkew) hB.continuousOn ψ y (r - s) z
    let Q (r : ℝ) (z : Torus2) := K s (torusProj y) r z e
    let u (r : ℝ) (z : Torus2) := (P r z).adjoint (Q r z)
    deriv (fun r => u r x) t - flatLap (u t) x =
      -(P t x).adjoint ((deriv (fun r => P r x) t - covLap (leftOperatorAct D) (B t) (P t) x)
        (u t x)) + (2 : ℝ) • (∑ j : Fin 2,
          (P t x).adjoint (covD (leftOperatorAct D) (B t) j (P t) x (torusPartial j (u t) x)))
        + (2 : ℝ) • (P t x).adjoint (curvAct S act (B t) x (Q t x)) := by
  intro _ D P Q u
  let a := (s + t) / 2
  have hsa : s < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have hKcl : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a T) Q :=
    Proofs.isClassicalSolOn_isCovHeatKernelCurv_column S act hSkew hs hsa
      (hat.trans ht.2) le_rfl (hB.mono (Set.prod_mono (Icc_subset_Icc_left hsa.le) subset_rfl))
      hK (torusProj y) e
  exact deriv_transportConjugated_of_isClassicalSolOn_column S act hSkew ht hat hB Q hKcl y hψ
    hρ hψρ hplateau

end LocalizedTransport

end YangMillsGlobal

end
