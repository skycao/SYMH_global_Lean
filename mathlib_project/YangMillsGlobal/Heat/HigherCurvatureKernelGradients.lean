/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.HigherCovariantCommutation
public import YangMillsGlobal.Heat.HigherCovariantKernelGradients

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeParametrix
import YangMillsGlobal.YMFlow.ContinuationComparison
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Second terminal covariant derivative of the curved heat kernel -/

public section

namespace YangMillsGlobal

open Set
open Filter MeasureTheory
open scoped ContDiff NNReal Topology

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The original form index is outermost, followed by the two ordered
covariant derivative indices. -/
@[expose] noncomputable def covariantHessianOneForm (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → OneFormVal E) (x : Torus2) :
    OneFormVal (OneFormVal (OneFormVal E)) :=
  WithLp.toLp 2 (fun i => covariantHessian act A (fun z => u z i) x)

/-- Weighted time integral of the second covariant derivative of the
independent curvature component. The time weight is the lag from the source. -/
@[expose] noncomputable def weightedCurvatureHessian01L1 (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨) (s t : ℝ) : ℝ :=
  ∫ r in s..t, (r - s) * (2 * ‖act.toContinuousBilinearMap‖ *
    (⨆ z : Torus2, ‖covariantHessian S.bracket (B r)
      (fun y => curvature S (B r) y 0 1) z‖))

/-- Rate in the localized second-gradient comparison. The zeroth,
first, and second curvature derivatives carry elapsed-time weights
one, square root, and linear, respectively. -/
@[expose] noncomputable def curvatureHessianWindowRate (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨) (a r : ℝ) : ℝ :=
  100 * (2 * ‖act.toContinuousBilinearMap‖) *
    ((⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) +
      Real.sqrt (r - a) * (⨆ z : Torus2, ‖covariantGradient S.bracket (B r)
        (fun y => curvature S (B r) y 0 1) z‖) +
      (r - a) * (⨆ z : Torus2, ‖covariantHessian S.bracket (B r)
        (fun y => curvature S (B r) y 0 1) z‖))

/-- Zeroth-order curvature action control on the source-to-terminal interval. -/
@[expose] noncomputable def curvature01ActionL1 (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨) (s t : ℝ) : ℝ :=
  ∫ r in s..t, 2 * ‖act.toContinuousBilinearMap‖ *
    (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)

/-- Polynomial curvature control for second derivatives of the curved kernel.
The first derivative has a squared weighted integral and the second has
a linear weighted integral. -/
@[expose] noncomputable def curvatureHessianWindowControl (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨) (s t : ℝ) : ℝ :=
  (weightedCurvatureGradient01L1 S act B s t) ^ 2 + weightedCurvatureHessian01L1 S act B s t

namespace Proofs

private noncomputable abbrev higherCurvedLift {W : Type*} (u : ℝ → Torus2 → W)
    (p : ℝ × (Fin 2 → ℝ)) : W := u p.1 (torusProj p.2)

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
/-- The third index differentiates the first covariant derivative. -/
theorem covariantHessianOneForm_apply (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → OneFormVal E)
    (x : Torus2) (i j k : Fin 2) :
    covariantHessianOneForm act A u x i j k =
      covD act A k (fun z => covariantGradientOneForm act A u z i j) x :=
  rfl

/-- Exact second differentiated curved heat equation. The potential acts
on the original form index and on each derivative index. The forcing has
three first-curvature derivative contractions and one ordered second
curvature derivative contraction. -/
theorem covariantHessianOneForm_evolution_of_isYMFlowOn
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b) u) :
    let G := fun r => covariantGradientOneForm act (B r) (u r)
    let H := fun r => covariantHessianOneForm act (B r) (u r)
    let F := fun r (i l : Fin 2) z => curvature S (B r) z i l
    let D := fun r (i l j : Fin 2) => covD S.bracket (B r) j (F r i l)
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => H p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) ∧
    ∀ r ∈ Ioo a b, ∀ (x : Torus2) (i j k : Fin 2),
      HasDerivAt (fun v => H v x i j k)
        (covLap act (B r) (fun z => H r z i j k) x +
          curvatureContraction act (fun l => F r k l x) (fun l => H r x i j l) +
          curvatureContraction act (fun l => F r j l x) (fun l => H r x i l k) +
          curvatureContraction act (fun l => F r i l x) (fun l => H r x l j k) +
          curvatureContraction act (fun l => D r j l k x) (fun l => G r x i l) +
          curvatureContraction act (fun l => D r i l k x) (fun l => G r x l j) +
          curvatureContraction act (fun l => D r i l j x) (fun l => G r x l k) +
          curvatureContraction act (fun l => covD S.bracket (B r) k (D r i l j) x)
            (fun l => u r x l)) r := by
  let G (r : ℝ) := covariantGradientOneForm act (B r) (u r)
  let H (r : ℝ) := covariantHessianOneForm act (B r) (u r)
  let F (r : ℝ) (i l : Fin 2) (z : Torus2) := curvature S (B r) z i l
  let D (r : ℝ) (i l j : Fin 2) := covD S.bracket (B r) j (F r i l)
  let Gij (i j : Fin 2) (r : ℝ) (z : Torus2) := G r z i j
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (higherCurvedLift B) (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans hb⟩, hp.2⟩)
  have hG := covariantGradientOneForm_evolution_of_isYMFlowOn S act hact ha hab hb hB hu
  have hGi (i j : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (higherCurvedLift (Gij i j)) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j).contDiff.comp_contDiffOn
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal E) i).contDiff.comp_contDiffOn hG.1)
  have hFi (i l : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (higherCurvedLift (fun r => F r i l)) (Icc a b ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (by simpa using hB') i l
  change ContDiffOn ℝ (⊤ : ℕ∞) (higherCurvedLift H) (Icc a b ×ˢ univ) ∧ _
  refine ⟨?_, ?_⟩
  · apply contDiffOn_piLp'
    intro i
    apply contDiffOn_piLp'
    intro j
    apply contDiffOn_piLp'
    intro k
    exact contDiffOn_covD_torusLift act hab (m := (⊤ : ℕ∞)) hB'
      (by simpa using hGi i j) k
  · intro r hr x i j k
    have hrI := Ioo_subset_Icc_self hr
    have hF₀ (i l : Fin 2) : ContDiff ℝ 1 (F r i l ∘ torusProj) :=
      contDiff_torusLift_slice (f := fun r => F r i l) ((hFi i l).of_le (by simp)) hrI
    have hD₀ (i l j : Fin 2) : ContDiff ℝ 1 (D r i l j ∘ torusProj) :=
      contDiff_torusLift_slice (f := fun r => D r i l j)
        (contDiffOn_covD_torusLift S.bracket hab (m := 1) (u := fun r => F r i l)
          (hB'.of_le (by simp)) ((hFi i l).of_le (by simp)) j) hrI
    have hG₀ (i j : Fin 2) : ContDiff ℝ 1 (Gij i j r ∘ torusProj) :=
      contDiff_torusLift_slice (f := Gij i j) ((hGi i j).of_le (by simp)) hrI
    have hU₀ (l : Fin 2) : ContDiff ℝ 1 ((fun z => u r z l) ∘ torusProj) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) l).contDiff.comp
        (contDiff_torusLift_slice (f := u) (hu.1.of_le (by simp)) hrI)
    let P (z : Torus2) := curvatureContraction act (fun l => F r j l z) (fun l => G r z i l)
    let Q (z : Torus2) := curvatureContraction act (fun l => F r i l z) (fun l => G r z l j)
    let R (z : Torus2) := curvatureContraction act (fun l => D r i l j z) (fun l => u r z l)
    have hP : ContDiff ℝ 1 (P ∘ torusProj) :=
      contDiff_curvatureContraction act (hF₀ j) (hG₀ i)
    have hQ : ContDiff ℝ 1 (Q ∘ torusProj) :=
      contDiff_curvatureContraction act (hF₀ i) (fun l => hG₀ l j)
    have hR : ContDiff ℝ 1 (R ∘ torusProj) :=
      contDiff_curvatureContraction act (fun l => hD₀ i l j) hU₀
    have huv (z : Torus2) : HasDerivAt (fun v => Gij i j v z)
        (covLap act (B r) (Gij i j r) z + (P z + Q z + R z)) r := by
      have h := hG.2 r hr z i j
      change HasDerivAt (fun v => Gij i j v z)
        ((covLap act (B r) (Gij i j r) z + P z) + Q z + R z) r at h
      exact h.congr_deriv (by abel)
    have hPQ : Differentiable ℝ ((fun z => P z + Q z) ∘ torusProj) :=
      (hP.add hQ).differentiable (by simp)
    have hPQR : Differentiable ℝ ((fun z => P z + Q z + R z) ∘ torusProj) :=
      ((hP.add hQ).add hR).differentiable (by simp)
    have h := hasDerivAt_covD_forced_heat_of_isYMFlowOn S act hact ha hb hr hB (u := Gij i j)
      ((hGi i j).of_le (by simp))
      (contDiff_torusLift_slice (f := Gij i j) ((hGi i j).of_le (by simp)) hrI)
      hPQR huv k x
    rw [covD_add_of_differentiable act (B r) hPQ (hR.differentiable (by simp)),
      covD_add_of_differentiable act (B r)
        (hP.differentiable (by simp)) (hQ.differentiable (by simp))] at h
    dsimp only [P, Q, R] at h
    rw [covD_curvatureContraction S act hact (B r)
        (fun l => (hF₀ j l).differentiable (by simp))
        (fun l => (hG₀ i l).differentiable (by simp)),
      covD_curvatureContraction S act hact (B r)
        (fun l => (hF₀ i l).differentiable (by simp))
        (fun l => (hG₀ l j).differentiable (by simp)),
      covD_curvatureContraction S act hact (B r)
        (fun l => (hD₀ i l j).differentiable (by simp))
        (fun l => (hU₀ l).differentiable (by simp))] at h
    refine h.congr_deriv ?_
    simp only [covariantHessianOneForm_apply]
    change _ = covLap act (B r) (covD act (B r) k (Gij i j r)) x +
      curvatureContraction act (fun l => F r k l x) (fun l => covD act (B r) l (Gij i j r) x) +
      curvatureContraction act (fun l => F r j l x) (fun l => covD act (B r) k (Gij i l r) x) +
      curvatureContraction act (fun l => F r i l x) (fun l => covD act (B r) k (Gij l j r) x) +
      curvatureContraction act (fun l => D r j l k x) (fun l => G r x i l) +
      curvatureContraction act (fun l => D r i l k x) (fun l => G r x l j) +
      curvatureContraction act (fun l => D r i l j x) (fun l => G r x l k) +
      curvatureContraction act (fun l => covD S.bracket (B r) k (D r i l j) x)
        (fun l => u r x l)
    dsimp only [F, D, G, Gij, covariantGradientOneForm, covariantGradient]
    abel

/-- The differentiated evolution for an actual positive-gap curved kernel
column, on any smooth closed slab strictly beyond the source. -/
theorem covariantHessianOneForm_isCovHeatKernelCurv_evolution
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s a b T : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y : Torus2) (w : OneFormVal E) :
    let u := fun r z => q s y r z w
    let G := fun r => covariantGradientOneForm act (B r) (u r)
    let H := fun r => covariantHessianOneForm act (B r) (u r)
    let F := fun r (i l : Fin 2) z => curvature S (B r) z i l
    let D := fun r (i l j : Fin 2) => covD S.bracket (B r) j (F r i l)
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => H p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) ∧
    ∀ r ∈ Ioo a b, ∀ (x : Torus2) (i j k : Fin 2),
      HasDerivAt (fun v => H v x i j k)
        (covLap act (B r) (fun z => H r z i j k) x +
          curvatureContraction act (fun l => F r k l x) (fun l => H r x i j l) +
          curvatureContraction act (fun l => F r j l x) (fun l => H r x i l k) +
          curvatureContraction act (fun l => F r i l x) (fun l => H r x l j k) +
          curvatureContraction act (fun l => D r j l k x) (fun l => G r x i l) +
          curvatureContraction act (fun l => D r i l k x) (fun l => G r x l j) +
          curvatureContraction act (fun l => D r i l j x) (fun l => G r x l k) +
          curvatureContraction act (fun l => covD S.bracket (B r) k (D r i l j) x)
            (fun l => u r x l)) r := by
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (higherCurvedLift B) (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨(hs.trans hsa).trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  have hu := isClassicalSolOn_isCovHeatKernelCurv_column S act hskew hs hsa hab hb hBa hq y w
  exact covariantHessianOneForm_evolution_of_isYMFlowOn S act hact
    (hs.trans hsa) hab hb hB hu

private theorem contDiff_torusPartial_scalar_one {f : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j f ∘ torusProj) := by
  have h := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))
  rw [show (torusPartial j f ∘ torusProj) =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ (f ∘ torusProj) from
    funext (fun y => torusPartial_torusProj (hf.differentiable (by simp) y) j)]
  exact h

private theorem flatLap_scalar_add {f g : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hg : ContDiff ℝ 2 (g ∘ torusProj)) (y : Torus2) :
    flatLap (fun z => f z + g z) y = flatLap f y + flatLap g y := by
  unfold flatLap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := torusPartial_add_lift (hf.differentiable (by simp)) (hg.differentiable (by simp)) j
  have hh := torusPartial_add_lift (differentiable_torusPartial_lift hf j)
    (differentiable_torusPartial_lift hg j) j y
  change torusPartial j (torusPartial j (f + g)) y = _
  rw [funext h]
  exact hh

private theorem flatLap_scalar_mul (c : ℝ) (f : Torus2 → ℝ) (x : Torus2) :
    flatLap (fun y => c * f y) x = c * flatLap f x := by
  have h (j : Fin 2) (f : Torus2 → ℝ) :
      torusPartial j (fun y => c * f y) = fun y => c * torusPartial j f y := by
    funext y
    exact deriv_const_mul_field c
  unfold flatLap
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [h j f, h j (torusPartial j f)])

private theorem hasDerivAt_form_norm_sq_of_components
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {u : ℝ → Torus2 → OneFormVal W} {r : ℝ}
    (hu : ContDiff ℝ 2 (u r ∘ torusProj)) (y : Torus2) (d : Fin 2 → ℝ)
    (h : ∀ i : Fin 2, HasDerivAt (fun t => ‖u t y i‖ ^ 2)
      (flatLap (fun z => ‖u r z i‖ ^ 2) y + d i) r) :
    HasDerivAt (fun t => ‖u t y‖ ^ 2)
      (flatLap (fun z => ‖u r z‖ ^ 2) y + ∑ i : Fin 2, d i) r := by
  have hsmooth (i : Fin 2) : ContDiff ℝ 2 ((fun z => ‖u r z i‖ ^ 2) ∘ torusProj) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => W) i).contDiff.comp hu).norm_sq (𝕜 := ℝ)
  have hnorm (z : Torus2) (t : ℝ) : ‖u t z‖ ^ 2 = ‖u t z 0‖ ^ 2 + ‖u t z 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  rw [show (fun t => ‖u t y‖ ^ 2) = fun t => ‖u t y 0‖ ^ 2 + ‖u t y 1‖ ^ 2 from
      funext (hnorm y),
    show (fun z => ‖u r z‖ ^ 2) = fun z => ‖u r z 0‖ ^ 2 + ‖u r z 1‖ ^ 2 from
      funext (fun z => hnorm z r), flatLap_scalar_add (hsmooth 0) (hsmooth 1), Fin.sum_univ_two]
  exact ((h 0).add (h 1)).congr_deriv (by ring)

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
private theorem covD_neg (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    (j : Fin 2) (u : Torus2 → E) (x : Torus2) :
    covD act A j (fun z => -u z) x = -covD act A j u x := by
  simp [covD, torusPartial, deriv.fun_neg, add_comm]

/-- The independent curvature component bounds every component through order two. -/
theorem curvature_component_jet_norm_le
    (S : YMHSetting n 𝔨 V) (A : Torus2 → OneFormVal 𝔨) (x : Torus2)
    (i l j k : Fin 2) :
    let F := fun i l z => curvature S A z i l
    ‖F i l x‖ ≤ ‖F 0 1 x‖ ∧
    ‖covD S.bracket A j (F i l) x‖ ≤ ‖covariantGradient S.bracket A (F 0 1) x‖ ∧
    ‖covD S.bracket A k (covD S.bracket A j (F i l)) x‖ ≤
      ‖covariantHessian S.bracket A (F 0 1) x‖ := by
  let F := fun (i l : Fin 2) z => curvature S A z i l
  have hf := PiLp.norm_apply_le (covariantGradient S.bracket A (F 0 1) x) j
  have hh := (PiLp.norm_apply_le (covariantHessian S.bracket A (F 0 1) x j) k).trans
    (PiLp.norm_apply_le (covariantHessian S.bracket A (F 0 1) x) j)
  have hzero (n : Fin 2) : F n n = (fun _ => 0) := funext (fun z => curvature_self S A z n)
  have hneg : F 1 0 = fun z => -F 0 1 z := funext (fun z => curvature_swap S A z 0 1)
  let J (f : Torus2 → 𝔨) := ‖f x‖ ≤ ‖F 0 1 x‖ ∧
    ‖covD S.bracket A j f x‖ ≤ ‖covariantGradient S.bracket A (F 0 1) x‖ ∧
    ‖covD S.bracket A k (covD S.bracket A j f) x‖ ≤ ‖covariantHessian S.bracket A (F 0 1) x‖
  have hz : J (fun _ => 0) := by
    dsimp only [J]
    simp [covD, torusPartial]
  have hp : J (F 0 1) := ⟨le_rfl, hf, hh⟩
  have hn : J (fun z => -F 0 1 z) := by
    have hDj : covD S.bracket A j (fun z => -F 0 1 z) =
        (fun z => -covD S.bracket A j (F 0 1) z) :=
      funext (fun z => covD_neg S.bracket A j (F 0 1) z)
    dsimp only [J]
    simp only [hDj, covD_neg, norm_neg]
    exact hp
  change J (F i l)
  fin_cases i <;> fin_cases l
  · change J (F 0 0)
    rw [hzero 0]
    exact hz
  · exact hp
  · change J (F 1 0)
    rw [hneg]
    exact hn
  · change J (F 1 1)
    rw [hzero 1]
    exact hz

private theorem norm_curvatureContraction_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (F : Fin 2 → 𝔨) (u : Fin 2 → E)
    {f v : ℝ} (hf : ∀ l, ‖F l‖ ≤ f) (hv : ∀ l, ‖u l‖ ≤ v) :
    ‖curvatureContraction act F u‖ ≤ 2 * (2 * ‖act.toContinuousBilinearMap‖ * f) * v := by
  have hfn : 0 ≤ f := (norm_nonneg (F 0)).trans (hf 0)
  have h (i : Fin 2) : ‖act (F i) (u i)‖ ≤ ‖act.toContinuousBilinearMap‖ * f * v :=
    (act.toContinuousBilinearMap.le_opNorm₂ (F i) (u i)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)) (hv i)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) hfn))
  rw [curvatureContraction, Fin.sum_univ_two, norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc
    _ ≤ 2 * (‖act (F 0) (u 0)‖ + ‖act (F 1) (u 1)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ 2 * (‖act.toContinuousBilinearMap‖ * f * v + ‖act.toContinuousBilinearMap‖ * f * v) :=
      mul_le_mul_of_nonneg_left (add_le_add (h 0) (h 1)) (by norm_num)
    _ = _ := by ring

private theorem hessian_quadratic_bound {η c₀ c₁ c₂ U G H : ℝ}
    (hη : 0 ≤ η) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) :
    8 * c₀ * U ^ 2 + η * (32 * c₀ * G ^ 2 + 16 * c₁ * G * U) +
        η ^ 2 * (96 * c₀ * H ^ 2 + 96 * c₁ * H * G + 32 * c₂ * H * U) ≤
      100 * (c₀ + Real.sqrt η * c₁ + η * c₂) * (U ^ 2 + η * G ^ 2 + η ^ 2 * H ^ 2) := by
  let d := Real.sqrt η
  let A := d * G
  let B := η * H
  let v := d * c₁
  let w := η * c₂
  have hd : d ^ 2 = η := Real.sq_sqrt hη
  have hA : A ^ 2 = η * G ^ 2 := by dsimp [A]; rw [mul_pow, hd]
  have hB : B ^ 2 = η ^ 2 * H ^ 2 := mul_pow _ _ _
  have h₁x : η * (c₁ * G * U) = v * A * U := by
    dsimp only [v, A]; rw [← hd]; ring
  have h₁y : η ^ 2 * (c₁ * H * G) = v * A * B := by
    calc
      _ = d ^ 2 * c₁ * H * G * η := by rw [hd]; ring
      _ = _ := by dsimp only [v, A, B]; ring
  have h₂x : η ^ 2 * (c₂ * H * U) = w * B * U := by dsimp only [w, B]; ring
  have hv : 0 ≤ v := mul_nonneg (Real.sqrt_nonneg _) h₁
  have hw : 0 ≤ w := mul_nonneg hη h₂
  have hEst : 8 * c₀ * U ^ 2 + 32 * c₀ * A ^ 2 + 96 * c₀ * B ^ 2 +
      16 * v * A * U + 96 * v * A * B + 32 * w * B * U ≤
        100 * (c₀ + v + w) * (U ^ 2 + A ^ 2 + B ^ 2) := by
    nlinarith only [mul_nonneg hv (sq_nonneg (A - U)), mul_nonneg hv (sq_nonneg (A - B)),
      mul_nonneg hw (sq_nonneg (B - U)), mul_nonneg h₀ (sq_nonneg U),
      mul_nonneg h₀ (sq_nonneg A), mul_nonneg h₀ (sq_nonneg B),
      mul_nonneg hv (sq_nonneg U), mul_nonneg hv (sq_nonneg A), mul_nonneg hv (sq_nonneg B),
      mul_nonneg hw (sq_nonneg U), mul_nonneg hw (sq_nonneg A), mul_nonneg hw (sq_nonneg B)]
  calc
    _ = 8 * c₀ * U ^ 2 + 32 * c₀ * A ^ 2 + 96 * c₀ * B ^ 2 +
      16 * v * A * U + 96 * v * A * B + 32 * w * B * U := by
        calc
          _ = 8 * c₀ * U ^ 2 + 32 * c₀ * A ^ 2 + 96 * c₀ * B ^ 2 +
            16 * (v * A * U) + 96 * (v * A * B) + 32 * (w * B * U) := by
              rw [hA, hB, ← h₁x, ← h₁y, ← h₂x]
              ring
          _ = _ := by ring
    _ ≤ _ := hEst
    _ = _ := by rw [hA, hB]

private theorem hasDerivAt_curved_hessian_norms
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b) u)
    {r : ℝ} (hr : r ∈ Ioo a b) (x : Torus2) :
    let G := fun r => covariantGradientOneForm act (B r) (u r)
    let H := fun r => covariantHessianOneForm act (B r) (u r)
    let f := fun i l z => curvature S (B r) z i l
    let A := B r
    let C₀ := 2 * ‖act.toContinuousBilinearMap‖ * ‖f 0 1 x‖
    let C₁ := 2 * ‖act.toContinuousBilinearMap‖ *
      ‖covariantGradient S.bracket A (f 0 1) x‖
    let C₂ := 2 * ‖act.toContinuousBilinearMap‖ *
      ‖covariantHessian S.bracket A (f 0 1) x‖
    ∃ u' g' h' : ℝ,
      HasDerivAt (fun v => ‖u v x‖ ^ 2) (flatLap (fun z => ‖u r z‖ ^ 2) x + u') r ∧
      HasDerivAt (fun v => ‖G v x‖ ^ 2) (flatLap (fun z => ‖G r z‖ ^ 2) x + g') r ∧
      HasDerivAt (fun v => ‖H v x‖ ^ 2) (flatLap (fun z => ‖H r z‖ ^ 2) x + h') r ∧
      u' ≤ 8 * C₀ * ‖u r x‖ ^ 2 - 2 * ‖G r x‖ ^ 2 ∧
      g' ≤ 32 * C₀ * ‖G r x‖ ^ 2 + 16 * C₁ * ‖G r x‖ * ‖u r x‖ - 2 * ‖H r x‖ ^ 2 ∧
      h' ≤ 96 * C₀ * ‖H r x‖ ^ 2 + 96 * C₁ * ‖H r x‖ * ‖G r x‖ +
        32 * C₂ * ‖H r x‖ * ‖u r x‖ := by
  let G (r : ℝ) := covariantGradientOneForm act (B r) (u r)
  let H (r : ℝ) := covariantHessianOneForm act (B r) (u r)
  let A := B r
  let F (i l : Fin 2) := fun z => curvature S A z i l
  let D (i l j : Fin 2) := covD S.bracket A j (F i l)
  let c₀ := 2 * ‖act.toContinuousBilinearMap‖ * ‖F 0 1 x‖
  let c₁ := 2 * ‖act.toContinuousBilinearMap‖ * ‖covariantGradient S.bracket A (F 0 1) x‖
  let c₂ := 2 * ‖act.toContinuousBilinearMap‖ * ‖covariantHessian S.bracket A (F 0 1) x‖
  let U := ‖u r x‖
  let V := ‖G r x‖
  let W := ‖H r x‖
  let J₀ (i : Fin 2) := curvatureContraction act (fun l => F i l x) (fun l => u r x l)
  let J₁ (i j : Fin 2) :=
    curvatureContraction act (fun l => F j l x) (fun l => G r x i l) +
    curvatureContraction act (fun l => F i l x) (fun l => G r x l j) +
    curvatureContraction act (fun l => D i l j x) (fun l => u r x l)
  let J₂ (i j k : Fin 2) :=
    curvatureContraction act (fun l => F k l x) (fun l => H r x i j l) +
    curvatureContraction act (fun l => F j l x) (fun l => H r x i l k) +
    curvatureContraction act (fun l => F i l x) (fun l => H r x l j k) +
    curvatureContraction act (fun l => D j l k x) (fun l => G r x i l) +
    curvatureContraction act (fun l => D i l k x) (fun l => G r x l j) +
    curvatureContraction act (fun l => D i l j x) (fun l => G r x l k) +
    curvatureContraction act (fun l => covD S.bracket A k (D i l j) x) (fun l => u r x l)
  have hrI := Ioo_subset_Icc_self hr
  have hr' : r ∈ interior (Icc a b) := by rwa [interior_Icc]
  have hA : ContDiff ℝ 1 (A ∘ torusProj) :=
    contDiff_torusLift_slice (hB.1.of_le (by simp)) ⟨ha.trans hr.1, hr.2.le.trans hb⟩
  have hUs : ContDiff ℝ 2 (u r ∘ torusProj) :=
    contDiff_torusLift_slice (f := u) (hu.1.of_le (by simp)) hrI
  have hg := covariantGradientOneForm_evolution_of_isYMFlowOn S act hact ha hab hb hB hu
  have hh := covariantHessianOneForm_evolution_of_isYMFlowOn S act hact ha hab hb hB hu
  have hGs : ContDiff ℝ 2 (G r ∘ torusProj) :=
    contDiff_torusLift_slice (f := G) (hg.1.of_le (by simp)) hrI
  have hHs : ContDiff ℝ 2 (H r ∘ torusProj) :=
    contDiff_torusLift_slice (f := H) (hh.1.of_le (by simp)) hrI
  let p₀ (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  let p₁ (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal E) i
  let p₂ (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal (OneFormVal E)) i
  have hUs' (i : Fin 2) : ContDiff ℝ 2 ((fun z => u r z i) ∘ torusProj) :=
    (p₀ i).contDiff.comp hUs
  have hGs' (i : Fin 2) : ContDiff ℝ 2 ((fun z => G r z i) ∘ torusProj) :=
    (p₁ i).contDiff.comp hGs
  have hHs' (i : Fin 2) : ContDiff ℝ 2 ((fun z => H r z i) ∘ torusProj) :=
    (p₂ i).contDiff.comp hHs
  have hHs'' (i j : Fin 2) : ContDiff ℝ 2 ((fun z => H r z i j) ∘ torusProj) :=
    (p₁ j).contDiff.comp (hHs' i)
  let R₀ (i : Fin 2) := 2 * inner ℝ (u r x i) (J₀ i) - 2 * ‖G r x i‖ ^ 2
  let R₁ (i j : Fin 2) := 2 * inner ℝ (G r x i j) (J₁ i j) - 2 * ‖H r x i j‖ ^ 2
  let R₂ (i j k : Fin 2) := 2 * inner ℝ (H r x i j k) (J₂ i j k) -
    2 * ∑ l : Fin 2, ‖covD act A l (fun z => H r z i j k) x‖ ^ 2
  have hU (i : Fin 2) :
      HasDerivAt (fun v => ‖u v x i‖ ^ 2) (flatLap (fun z => ‖u r z i‖ ^ 2) x + R₀ i) r := by
    have h' := (p₀ i).hasFDerivAt.comp_hasDerivAt r (hu.2 r hr' x)
    change HasDerivAt (fun v => u v x i)
      (covLap act A (fun z => u r z i) x + J₀ i) r at h'
    have hs := hasDerivAt_norm_sq_covHeat_of_skew act hskew
      (u := fun v z => u v z i) hA (hUs' i) x h'
    apply hs.congr_deriv
    dsimp only [R₀]
    rw [add_sub_cancel_left, PiLp.norm_sq_eq_of_L2 _ (G r x i)]
    simp only [G, A, covariantGradientOneForm, covariantGradient, PiLp.toLp_apply]
    ring
  have hG (i j : Fin 2) :
      HasDerivAt (fun v => ‖G v x i j‖ ^ 2) (flatLap (fun z => ‖G r z i j‖ ^ 2) x + R₁ i j) r := by
    have h' := hg.2 r hr x i j
    change HasDerivAt (fun v => G v x i j)
      ((covLap act A (fun z => G r z i j) x +
        curvatureContraction act (fun l => F j l x) (fun l => G r x i l)) +
        curvatureContraction act (fun l => F i l x) (fun l => G r x l j) +
        curvatureContraction act (fun l => D i l j x) (fun l => u r x l)) r at h'
    have he : HasDerivAt (fun v => G v x i j) (covLap act A (fun z => G r z i j) x + J₁ i j) r :=
      h'.congr_deriv (by dsimp only [J₁]; abel)
    have hs := hasDerivAt_norm_sq_covHeat_of_skew act hskew
      (u := fun v z => G v z i j) hA ((p₀ j).contDiff.comp (hGs' i)) x he
    apply hs.congr_deriv
    dsimp only [R₁]
    rw [add_sub_cancel_left, PiLp.norm_sq_eq_of_L2 _ (H r x i j)]
    simp only [H, A, covariantHessianOneForm_apply]
    ring
  have hH (i j k : Fin 2) :
      HasDerivAt (fun v => ‖H v x i j k‖ ^ 2)
        (flatLap (fun z => ‖H r z i j k‖ ^ 2) x + R₂ i j k) r := by
    have h' := hh.2 r hr x i j k
    have he : HasDerivAt (fun v => H v x i j k)
        (covLap act A (fun z => H r z i j k) x + J₂ i j k) r :=
      h'.congr_deriv (by dsimp only [J₂]; abel)
    have hs := hasDerivAt_norm_sq_covHeat_of_skew act hskew
      (u := fun v z => H v z i j k) hA ((p₀ k).contDiff.comp (hHs'' i j)) x he
    exact hs.congr_deriv (by dsimp only [R₂]; rw [add_sub_cancel_left]; ring)
  refine ⟨∑ i, R₀ i, ∑ i, ∑ j, R₁ i j, ∑ i, ∑ j, ∑ k, R₂ i j k, ?_, ?_, ?_, ?_⟩
  · exact hasDerivAt_form_norm_sq_of_components hUs x R₀ hU
  · exact hasDerivAt_form_norm_sq_of_components (u := G) hGs x (fun i => ∑ j, R₁ i j)
      (fun i => hasDerivAt_form_norm_sq_of_components (u := fun v z => G v z i)
        (hGs' i) x (R₁ i) (hG i))
  · exact hasDerivAt_form_norm_sq_of_components (u := H) hHs x (fun i => ∑ j, ∑ k, R₂ i j k)
      (fun i => hasDerivAt_form_norm_sq_of_components (u := fun v z => H v z i)
        (hHs' i) x (fun j => ∑ k, R₂ i j k)
        (fun j => hasDerivAt_form_norm_sq_of_components (u := fun v z => H v z i j)
          (hHs'' i j) x (R₂ i j) (hH i j)))
  have hUle (i : Fin 2) : ‖u r x i‖ ≤ U := PiLp.norm_apply_le (u r x) i
  have hGle (i j : Fin 2) : ‖G r x i j‖ ≤ V :=
    (PiLp.norm_apply_le (G r x i) j).trans (PiLp.norm_apply_le (G r x) i)
  have hHle (i j k : Fin 2) : ‖H r x i j k‖ ≤ W :=
    (PiLp.norm_apply_le (H r x i j) k).trans
      ((PiLp.norm_apply_le (H r x i) j).trans (PiLp.norm_apply_le (H r x) i))
  have hF (i l : Fin 2) : ‖F i l x‖ ≤ ‖F 0 1 x‖ :=
    (curvature_component_jet_norm_le S A x i l 0 0).1
  have hD (i l j : Fin 2) : ‖D i l j x‖ ≤ ‖covariantGradient S.bracket A (F 0 1) x‖ :=
    (curvature_component_jet_norm_le S A x i l j 0).2.1
  have hDD (i l j k : Fin 2) :
      ‖covD S.bracket A k (D i l j) x‖ ≤ ‖covariantHessian S.bracket A (F 0 1) x‖ :=
    (curvature_component_jet_norm_le S A x i l j k).2.2
  have hJ₀ (i : Fin 2) : ‖J₀ i‖ ≤ 2 * c₀ * U :=
    norm_curvatureContraction_le act _ _ (hF i) hUle
  have hJ₁ (i j : Fin 2) : ‖J₁ i j‖ ≤ 4 * c₀ * V + 2 * c₁ * U := by
    apply (norm_add_le _ _).trans
    have h₁ := norm_curvatureContraction_le act _ _ (hF j) (hGle i)
    have h₂ := norm_curvatureContraction_le act _ _ (hF i) (fun l => hGle l j)
    have h₃ := norm_curvatureContraction_le act _ _ (fun l => hD i l j) hUle
    have h₄ := (norm_add_le
      (curvatureContraction act (fun l => F j l x) (fun l => G r x i l))
      (curvatureContraction act (fun l => F i l x) (fun l => G r x l j))).trans
        (add_le_add h₁ h₂)
    change ‖_ + _‖ + ‖curvatureContraction act (fun l => D i l j x) _‖ ≤ _
    linarith only [h₄, h₃]
  have hJ₂ (i j k : Fin 2) : ‖J₂ i j k‖ ≤ 6 * c₀ * W + 6 * c₁ * V + 2 * c₂ * U := by
    let Q₀ := curvatureContraction act (fun l => F k l x) (fun l => H r x i j l)
    let Q₁ := curvatureContraction act (fun l => F j l x) (fun l => H r x i l k)
    let Q₂ := curvatureContraction act (fun l => F i l x) (fun l => H r x l j k)
    let Q₃ := curvatureContraction act (fun l => D j l k x) (fun l => G r x i l)
    let Q₄ := curvatureContraction act (fun l => D i l k x) (fun l => G r x l j)
    let Q₅ := curvatureContraction act (fun l => D i l j x) (fun l => G r x l k)
    let Q₆ := curvatureContraction act (fun l => covD S.bracket A k (D i l j) x) (fun l => u r x l)
    have h₀ : ‖Q₀‖ ≤ 2 * c₀ * W := norm_curvatureContraction_le act _ _ (hF k) (hHle i j)
    have h₁ : ‖Q₁‖ ≤ 2 * c₀ * W := norm_curvatureContraction_le act _ _ (hF j) (fun l => hHle i l k)
    have h₂ : ‖Q₂‖ ≤ 2 * c₀ * W := norm_curvatureContraction_le act _ _ (hF i) (fun l => hHle l j k)
    have h₃ : ‖Q₃‖ ≤ 2 * c₁ * V := norm_curvatureContraction_le act _ _ (fun l => hD j l k) (hGle i)
    have h₄ : ‖Q₄‖ ≤ 2 * c₁ * V := norm_curvatureContraction_le act _ _
      (fun l => hD i l k) (fun l => hGle l j)
    have h₅ : ‖Q₅‖ ≤ 2 * c₁ * V := norm_curvatureContraction_le act _ _
      (fun l => hD i l j) (fun l => hGle l k)
    have h₆ : ‖Q₆‖ ≤ 2 * c₂ * U := norm_curvatureContraction_le act _ _ (fun l => hDD i l j k) hUle
    change ‖Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + Q₅ + Q₆‖ ≤ _
    have h10 := norm_add_le Q₀ Q₁
    have h20 := (norm_add_le (Q₀ + Q₁) Q₂).trans (add_le_add h10 le_rfl)
    have h30 := (norm_add_le (Q₀ + Q₁ + Q₂) Q₃).trans (add_le_add h20 le_rfl)
    have h40 := (norm_add_le (Q₀ + Q₁ + Q₂ + Q₃) Q₄).trans (add_le_add h30 le_rfl)
    have h50 := (norm_add_le (Q₀ + Q₁ + Q₂ + Q₃ + Q₄) Q₅).trans (add_le_add h40 le_rfl)
    have h60 := (norm_add_le (Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + Q₅) Q₆).trans (add_le_add h50 le_rfl)
    linarith only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h60]
  have hInner₀ (i : Fin 2) : inner ℝ (u r x i) (J₀ i) ≤ U * (2 * c₀ * U) :=
    (real_inner_le_norm _ _).trans (mul_le_mul (hUle i) (hJ₀ i) (norm_nonneg _) (norm_nonneg _))
  have hInner₁ (i j : Fin 2) : inner ℝ (G r x i j) (J₁ i j) ≤ V * (4 * c₀ * V + 2 * c₁ * U) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul (hGle i j) (hJ₁ i j) (norm_nonneg _) (norm_nonneg _))
  have hInner₂ (i j k : Fin 2) :
      inner ℝ (H r x i j k) (J₂ i j k) ≤ W * (6 * c₀ * W + 6 * c₁ * V + 2 * c₂ * U) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul (hHle i j k) (hJ₂ i j k) (norm_nonneg _) (norm_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · change (∑ i, R₀ i) ≤ 8 * c₀ * U ^ 2 - 2 * V ^ 2
    rw [show V ^ 2 = ∑ i : Fin 2, ‖G r x i‖ ^ 2 from PiLp.norm_sq_eq_of_L2 _ _]
    simp only [R₀, Fin.sum_univ_two]
    nlinarith only [hInner₀ 0, hInner₀ 1]
  · change (∑ i, ∑ j, R₁ i j) ≤ 32 * c₀ * V ^ 2 + 16 * c₁ * V * U - 2 * W ^ 2
    rw [show W ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, ‖H r x i j‖ ^ 2 by
      simp only [W, PiLp.norm_sq_eq_of_L2]]
    simp only [R₁, Fin.sum_univ_two]
    nlinarith only [hInner₁ 0 0, hInner₁ 0 1, hInner₁ 1 0, hInner₁ 1 1]
  · change (∑ i, ∑ j, ∑ k, R₂ i j k) ≤ 96 * c₀ * W ^ 2 + 96 * c₁ * W * V + 32 * c₂ * W * U
    have hm (i j k : Fin 2) : R₂ i j k ≤
        2 * (W * (6 * c₀ * W + 6 * c₁ * V + 2 * c₂ * U)) := by
      have hn : 0 ≤ ∑ l : Fin 2, ‖covD act A l (fun z => H r z i j k) x‖ ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      dsimp only [R₂]
      linarith only [hInner₂ i j k, hn]
    have hSum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) =>
      Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) =>
        Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 2))) => hm i j k)))
    simp only [Fin.sum_univ_two] at hSum ⊢
    nlinarith only [hSum]

private theorem curved_hessian_subsolution
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b) u)
    {r : ℝ} (hr : r ∈ Ioo a b) (x : Torus2) :
    let G := fun r => covariantGradientOneForm act (B r) (u r)
    let H := fun r => covariantHessianOneForm act (B r) (u r)
    let P := fun r x => ‖u r x‖ ^ 2 + (r - a) * ‖G r x‖ ^ 2 + (r - a) ^ 2 * ‖H r x‖ ^ 2
    let F := fun z => curvature S (B r) z 0 1
    (deriv (fun v => P v x) r - flatLap (P r) x) ≤
      (100 * (2 * ‖act.toContinuousBilinearMap‖) *
        (‖F x‖ + Real.sqrt (r - a) * ‖covariantGradient S.bracket (B r) F x‖ +
          (r - a) * ‖covariantHessian S.bracket (B r) F x‖)) * P r x := by
  let G (r : ℝ) := covariantGradientOneForm act (B r) (u r)
  let H (r : ℝ) := covariantHessianOneForm act (B r) (u r)
  let P (r : ℝ) (x : Torus2) := ‖u r x‖ ^ 2 + (r - a) * ‖G r x‖ ^ 2 +
    (r - a) ^ 2 * ‖H r x‖ ^ 2
  let F (z : Torus2) := curvature S (B r) z 0 1
  let c₀ := (2 * ‖act.toContinuousBilinearMap‖) * ‖F x‖
  let c₁ := (2 * ‖act.toContinuousBilinearMap‖) * ‖covariantGradient S.bracket (B r) F x‖
  let c₂ := (2 * ‖act.toContinuousBilinearMap‖) * ‖covariantHessian S.bracket (B r) F x‖
  let η := r - a
  have hη : 0 ≤ η := sub_nonneg.mpr hr.1.le
  obtain ⟨u', g', h', hUt, hGt, hHt, hU', hG', hH'⟩ :=
    hasDerivAt_curved_hessian_norms S act hact hskew ha hab hb hB hu hr x
  have hU : ContDiff ℝ 2 ((fun z => ‖u r z‖ ^ 2) ∘ torusProj) :=
    (contDiff_torusLift_slice (f := u) (hu.1.of_le (by simp)) (Ioo_subset_Icc_self hr)).norm_sq
      (𝕜 := ℝ)
  have hG : ContDiff ℝ 2 ((fun z => ‖G r z‖ ^ 2) ∘ torusProj) :=
    (contDiff_torusLift_slice (f := G)
      ((covariantGradientOneForm_evolution_of_isYMFlowOn S act hact ha hab hb hB hu).1.of_le
        (by simp)) (Ioo_subset_Icc_self hr)).norm_sq (𝕜 := ℝ)
  have hH : ContDiff ℝ 2 ((fun z => ‖H r z‖ ^ 2) ∘ torusProj) :=
    (contDiff_torusLift_slice (f := H)
      ((covariantHessianOneForm_evolution_of_isYMFlowOn S act hact ha hab hb hB hu).1.of_le
        (by simp)) (Ioo_subset_Icc_self hr)).norm_sq (𝕜 := ℝ)
  let L₀ := flatLap (fun z => ‖u r z‖ ^ 2) x
  let L₁ := flatLap (fun z => ‖G r z‖ ^ 2) x
  let L₂ := flatLap (fun z => ‖H r z‖ ^ 2) x
  have hLap : flatLap (P r) x = L₀ + η * L₁ + η ^ 2 * L₂ := by
    change flatLap (fun z => ‖u r z‖ ^ 2 + η * ‖G r z‖ ^ 2 + η ^ 2 * ‖H r z‖ ^ 2) x = _
    rw [flatLap_scalar_add (hU.add (contDiff_const.mul hG)) (contDiff_const.mul hH),
      flatLap_scalar_add hU (contDiff_const.mul hG), flatLap_scalar_mul, flatLap_scalar_mul]
  have hηt := (hasDerivAt_id r).sub_const a
  have hPt : HasDerivAt (fun v => P v x)
      (L₀ + u' + ‖G r x‖ ^ 2 + η * (L₁ + g') +
        2 * η * ‖H r x‖ ^ 2 + η ^ 2 * (L₂ + h')) r := by
    have h := (hUt.add (hηt.mul hGt)).add ((hηt.pow 2).mul hHt)
    apply h.congr_deriv
    change (L₀ + u') + (1 * ‖G r x‖ ^ 2 + η * (L₁ + g')) +
      ((2 : ℝ) * η ^ (2 - 1 : ℕ) * 1 * ‖H r x‖ ^ 2 + η ^ 2 * (L₂ + h')) = _
    ring
  have hScale := hessian_quadratic_bound (U := ‖u r x‖) (G := ‖G r x‖) (H := ‖H r x‖)
    hη (show 0 ≤ c₀ by dsimp only [c₀]; positivity)
    (show 0 ≤ c₁ by dsimp only [c₁]; positivity) (show 0 ≤ c₂ by dsimp only [c₂]; positivity)
  change deriv (fun v => P v x) r - flatLap (P r) x ≤ _
  rw [hPt.deriv, hLap]
  calc
    _ ≤ 8 * c₀ * ‖u r x‖ ^ 2 +
        η * (32 * c₀ * ‖G r x‖ ^ 2 + 16 * c₁ * ‖G r x‖ * ‖u r x‖) +
        η ^ 2 * (96 * c₀ * ‖H r x‖ ^ 2 + 96 * c₁ * ‖H r x‖ * ‖G r x‖ +
          32 * c₂ * ‖H r x‖ * ‖u r x‖) := by
      have h₁ := mul_le_mul_of_nonneg_left hG' hη
      have h₂ := mul_le_mul_of_nonneg_left hH' (sq_nonneg η)
      change u' ≤ 8 * c₀ * ‖u r x‖ ^ 2 - 2 * ‖G r x‖ ^ 2 at hU'
      change η * g' ≤ η * (32 * c₀ * ‖G r x‖ ^ 2 + 16 * c₁ * ‖G r x‖ * ‖u r x‖ -
        2 * ‖H r x‖ ^ 2) at h₁
      change η ^ 2 * h' ≤ η ^ 2 * (96 * c₀ * ‖H r x‖ ^ 2 + 96 * c₁ * ‖H r x‖ * ‖G r x‖ +
        32 * c₂ * ‖H r x‖ * ‖u r x‖) at h₂
      nlinarith only [hU', h₁, h₂, sq_nonneg ‖G r x‖]
    _ ≤ 100 * (c₀ + Real.sqrt η * c₁ + η * c₂) * P r x := hScale
    _ = _ := by dsimp only [c₀, c₁, c₂, η, F]; ring

private theorem hasDerivAt_flatHeat_scalar_eq_lap {d : ℝ} (hd : 0 < d)
    (f : C(Torus2, ℝ)) (hf : ContDiff ℝ 2 (f ∘ torusProj)) (x : Torus2) :
    HasDerivAt (fun r => flatHeatEvolution (Real.toNNReal r) f x)
      (flatLap (flatHeatEvolution (Real.toNNReal d) f) x) d := by
  let δ := Real.toNNReal d
  have hδ : (δ : ℝ) = d := Real.coe_toNNReal _ hd.le
  have hδ' : (0 : ℝ) < δ := by rwa [hδ]
  have h₁ (j : Fin 2) (g : C(Torus2, ℝ)) (hg : ContDiff ℝ 1 (g ∘ torusProj)) :
      torusPartial j (flatHeatEvolution δ g) =
        flatHeatEvolution δ ⟨torusPartial j g, continuous_torusPartial hg j⟩ := by
    funext y
    rw [flatHeatEvolution_torusPartial_eq j hδ' g hg,
      flatHeatEvolutionPartial_eq_torusPartial j hδ' g y]
  let g (j : Fin 2) : C(Torus2, ℝ) :=
    ⟨torusPartial j f, continuous_torusPartial (hf.of_le one_le_two) j⟩
  let h (j : Fin 2) : C(Torus2, ℝ) :=
    ⟨torusPartial j (torusPartial j f), continuous_torusPartial
      (contDiff_torusPartial_scalar_one hf j) j⟩
  have h₂ (j : Fin 2) : torusPartial j (torusPartial j (flatHeatEvolution δ f)) x =
      flatHeatEvolution δ (h j) x := by
    rw [h₁ j f (hf.of_le one_le_two)]
    exact congrFun (h₁ j (g j) (contDiff_torusPartial_scalar_one hf j)) x
  apply (hasDerivAt_flatHeatEvolution_time_eq_integral_laplacian hd f x hf).congr_deriv
  change _ = flatLap (flatHeatEvolution δ f) x
  simp only [flatLap, Finset.smul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [h₂ j, flatHeatEvolution_apply_pos_kernel_sub hδ', hδ]
    rfl
  · intro j _
    have hk : Continuous (fun z => torusHeatKernel d (x - z)) :=
      (continuous_torusHeatKernel hd).comp (continuous_const.sub continuous_id)
    exact (hk.smul (h j).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem scalar_flat_max_comparison {a b : ℝ} (hab : a < b)
    {P DP : ℝ → Torus2 → ℝ}
    (hP : ContDiffOn ℝ 2 (higherCurvedLift P) (Icc a b ×ˢ univ))
    (hder : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun t => P t y) (DP r y) r)
    {α : ℝ → ℝ} (hα : ContinuousOn α (Icc a b))
    (hsub : ∀ r ∈ Ioo a b, ∀ y, DP r y - flatLap (P r) y ≤ α r * P r y)
    (x : Torus2) :
    P b x ≤ Real.exp (∫ r in a..b, α r) *
      (∫ y, torusHeatKernel (b - a) (x - y) * P a y) := by
  let d := b - a
  have hd : 0 < d := sub_pos.mpr hab
  let B : C(Icc a b, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hα⟩
  let β := IccExtend hab.le B
  have hβ : Continuous β := B.continuous.Icc_extend'
  have hval {t : ℝ} (ht : t ∈ Icc a b) : β t = α t := by
    rw [show β = IccExtend hab.le B from rfl, IccExtend_of_mem _ _ ht]
    rfl
  let γ (r : ℝ) := β (a + r)
  have hγ : Continuous γ := hβ.comp (continuous_const.add continuous_id)
  let μ (r : ℝ) := Real.exp (-(∫ t in 0..r, γ t))
  have hμ : Continuous μ :=
    Real.continuous_exp.comp (intervalIntegral.continuous_primitive
      (μ := volume) (fun u v => hγ.intervalIntegrable u v) 0).neg
  have hμd (r : ℝ) : HasDerivAt μ (-γ r * μ r) r := by
    have h := (intervalIntegral.integral_hasDerivAt_right (hγ.intervalIntegrable 0 r)
      hγ.aestronglyMeasurable.stronglyMeasurableAtFilter hγ.continuousAt).neg.exp
    simpa only [μ, Pi.neg_apply, mul_comm] using h
  have hBase := contDiff_torusLift_slice (f := P) hP (left_mem_Icc.mpr hab.le)
  let f : C(Torus2, ℝ) := ⟨P a, continuous_of_continuous_comp_torusProj hBase.continuous⟩
  let H (r : ℝ) (y : Torus2) := flatHeatEvolution (Real.toNNReal r) f y
  let Q (r : ℝ) (y : Torus2) := μ r * P (a + r) y - H r y
  let Q' (r : ℝ) (y : Torus2) :=
    μ r * (DP (a + r) y - γ r * P (a + r) y) - flatLap (H r) y
  have hH : Continuous (higherCurvedLift H) :=
    continuous_eval.comp ((continuous_flatHeatEvolution f).comp
      (continuous_real_toNNReal.comp continuous_fst) |>.prodMk
      (torusProj_isOpenQuotientMap.continuous.comp continuous_snd))
  have hm (r : ℝ) (hr : r ∈ Icc 0 d) : a + r ∈ Icc a b := by
    constructor <;> dsimp [d] at hr <;> linarith [hr.1, hr.2]
  have hi (r : ℝ) (hr : r ∈ Ioo 0 d) : a + r ∈ Ioo a b := by
    constructor <;> dsimp [d] at hr <;> linarith [hr.1, hr.2]
  have hP' : ContinuousOn (higherCurvedLift (fun r => P (a + r))) (Icc 0 d ×ˢ univ) :=
    hP.continuousOn.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨hm p.1 hp.1, hp.2⟩)
  have hQ : ContinuousOn (higherCurvedLift Q) (Icc 0 d ×ˢ univ) :=
    (((hμ.comp continuous_fst).continuousOn).mul hP').sub hH.continuousOn
  have hHs (r : ℝ) (hr : r ∈ Ioo 0 d) : ContDiff ℝ 2 (H r ∘ torusProj) :=
    (contDiff_torusLift_slice (f := H) (contDiffOn_flatHeatEvolution_positive f) hr.1).of_le
      (by simp)
  have hPs (r : ℝ) (hr : r ∈ Ioo 0 d) : ContDiff ℝ 2 (P (a + r) ∘ torusProj) :=
    contDiff_torusLift_slice (f := P) hP (Ioo_subset_Icc_self (hi r hr))
  have hQsp (r : ℝ) (hr : r ∈ Ioo 0 d) : ContDiff ℝ 2 (Q r ∘ torusProj) :=
    (contDiff_const.mul (hPs r hr)).sub (hHs r hr)
  have hQder (r : ℝ) (hr : r ∈ Ioo 0 d) (y : Torus2) :
      HasDerivAt (fun v => Q v y) (Q' r y) r := by
    have h := (hder (a + r) (hi r hr) y).comp r ((hasDerivAt_id r).const_add a)
    have h' := ((hμd r).mul h).sub (hasDerivAt_flatHeat_scalar_eq_lap hr.1 f hBase y)
    simp only [Function.comp_def, mul_one] at h'
    change HasDerivAt (fun v => Q v y)
      (-γ r * μ r * P (a + r) y + μ r * DP (a + r) y - flatLap (H r) y) r at h'
    exact h'.congr_deriv (by dsimp only [Q']; ring)
  have hineq (r : ℝ) (hr : r ∈ Ioo 0 d) (y : Torus2) :
      Q' r y - flatLap (Q r) y ≤ 0 * Q r y + 0 := by
    have hLap : flatLap (Q r) y = μ r * flatLap (P (a + r)) y - flatLap (H r) y := by
      have hPm : ContDiff ℝ 2 ((fun z => μ r * P (a + r) z) ∘ torusProj) :=
        contDiff_const.mul (hPs r hr)
      have hHm : ContDiff ℝ 2 ((fun z => -H r z) ∘ torusProj) := (hHs r hr).neg
      dsimp only [Q]
      simp only [sub_eq_add_neg]
      rw [flatLap_scalar_add hPm hHm,
        flatLap_scalar_mul, show (fun z => -H r z) = (fun z => (-1 : ℝ) * H r z) from
          funext (fun z => by simp), flatLap_scalar_mul]
      ring
    have hsmall := hsub (a + r) (hi r hr) y
    have hres : DP (a + r) y - γ r * P (a + r) y - flatLap (P (a + r)) y ≤ 0 := by
      dsimp only [γ]
      rw [hval (hm r (Ioo_subset_Icc_self hr))]
      linarith only [hsmall]
    rw [hLap]
    dsimp only [Q']
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ μ r from Real.exp_nonneg _) hres
    nlinarith only [hh]
  have h0 (y : Torus2) : Q 0 y ≤ 0 := by
    simp [Q, H, μ, f]
  have h := heatSubsolution_le_exp (c := 0) (d := 0) (M := 0) (b := d)
    le_rfl le_rfl hQ hQsp hQder hineq h0
  have hlim : ContinuousWithinAt (fun r => Q r x) (Ico 0 d) d := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hcv : ContinuousOn (fun r => Q r (torusProj ξ)) (Icc 0 d) :=
      hQ.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hr => ⟨hr, mem_univ _⟩)
    exact (hcv.continuousWithinAt (right_mem_Icc.mpr hd.le)).mono Ico_subset_Icc_self
  have hdmem : d ∈ closure (Ico 0 d) := by
    rw [closure_Ico hd.ne]
    exact ⟨hd.le, le_rfl⟩
  let hn : NeBot (𝓝[Ico 0 d] d) := mem_closure_iff_nhdsWithin_neBot.mp hdmem
  have hmem : ∀ᶠ r in 𝓝[Ico 0 d] d, r ∈ Ico 0 d := self_mem_nhdsWithin
  have hEnd : Q d x ≤ 0 := le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    (hmem.mono fun r hr => by simpa only [zero_mul, mul_zero, add_zero] using h r hr x)
  have hend : a + d = b := by dsimp only [d]; ring
  have hInt : (∫ t in 0..d, γ t) = ∫ t in a..b, α t := by
    change (∫ t in 0..d, β (a + t)) = _
    rw [intervalIntegral.integral_comp_add_left, add_zero, hend]
    apply intervalIntegral.integral_congr
    intro t ht
    exact hval (by rwa [uIcc_of_le hab.le] at ht)
  have hmul : μ d * P b x ≤ H d x := by
    dsimp only [Q] at hEnd
    rw [hend] at hEnd
    exact sub_nonpos.mp hEnd
  change Real.exp (-(∫ t in 0..d, γ t)) * P b x ≤ H d x at hmul
  rw [hInt] at hmul
  change _ ≤ flatHeatEvolution (Real.toNNReal d) f x at hmul
  rw [flatHeatEvolution_apply_pos_kernel_sub (by rwa [Real.coe_toNNReal _ hd.le]),
    Real.coe_toNNReal _ hd.le] at hmul
  simp only [f, ContinuousMap.coe_mk, smul_eq_mul] at hmul
  have h := mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg (∫ r in a..b, α r))
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

private theorem curved_sup_norm_continuous {W : Type*} [NormedAddCommGroup W]
    {f : ℝ → Torus2 → W} {a b : ℝ}
    (hf : Continuous (fun p : Icc a b × Torus2 => f p.1 p.2)) :
    ContinuousOn (fun r => ⨆ y : Torus2, ‖f r y‖) (Icc a b) ∧
    ∀ r ∈ Icc a b, ∀ y, ‖f r y‖ ≤ ⨆ z : Torus2, ‖f r z‖ := by
  let C : C(Icc a b × Torus2, W) := ⟨_, hf⟩
  have hC (r : Icc a b) : ‖C.curry r‖ = ⨆ y : Torus2, ‖f r y‖ :=
    ContinuousMap.norm_eq_iSup_norm (C.curry r)
  refine ⟨?_, fun r hr y => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc a b => ⨆ y : Torus2, ‖f r y‖)
    rw [show (fun r : Icc a b => ⨆ y : Torus2, ‖f r y‖) =
      (fun r => ‖C.curry r‖) from funext (fun r => (hC r).symm)]
    exact C.curry.continuous.norm
  · rw [← hC ⟨r, hr⟩]
    exact ContinuousMap.norm_coe_le_norm (C.curry ⟨r, hr⟩) y

private theorem hasDerivAt_time_slice_of_contDiffOn {a b : ℝ}
    {P : ℝ → Torus2 → ℝ} (hP : ContDiffOn ℝ 2 (higherCurvedLift P) (Icc a b ×ˢ univ))
    (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) :
    HasDerivAt (fun v => P v y) (deriv (fun v => P v y) r) r := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective y
  have hp : ContDiffOn ℝ 2 (fun t => P t (torusProj ξ)) (Icc a b) :=
    hP.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht => ⟨ht, mem_univ _⟩)
  exact ((hp.differentiableOn (by simp) r (Ioo_subset_Icc_self hr)).differentiableAt
    (Icc_mem_nhds hr.1 hr.2)).hasDerivAt

private theorem curved_curvature_jet_continuous
    (S : YMHSetting n 𝔨 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (higherCurvedLift B) (Icc a b ×ˢ univ)) :
    let F := fun r z => curvature S (B r) z 0 1
    Continuous (fun p : Icc a b × Torus2 => F p.1 p.2) ∧
      Continuous (fun p : Icc a b × Torus2 => covariantGradient S.bracket (B p.1) (F p.1) p.2) ∧
      Continuous (fun p : Icc a b × Torus2 => covariantHessian S.bracket (B p.1) (F p.1) p.2) := by
  let F (r : ℝ) (z : Torus2) := curvature S (B r) z 0 1
  let G (r : ℝ) := covariantGradient S.bracket (B r) (F r)
  let H (r : ℝ) := covariantHessian S.bracket (B r) (F r)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (higherCurvedLift F) (Icc a b ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (by simpa using hB) 0 1
  have hGi (i : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (higherCurvedLift (fun r z => G r z i)) (Icc a b ×ˢ univ) :=
    contDiffOn_covD_torusLift S.bracket hab (m := (⊤ : ℕ∞)) hB (by simpa using hF) i
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (higherCurvedLift G) (Icc a b ×ˢ univ) := by
    apply contDiffOn_piLp'
    exact hGi
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) (higherCurvedLift H) (Icc a b ×ˢ univ) := by
    apply contDiffOn_piLp'
    intro i
    apply contDiffOn_piLp'
    intro j
    exact contDiffOn_covD_torusLift S.bracket hab (m := (⊤ : ℕ∞)) (u := fun r z => G r z i) hB
      (by simpa using hGi i) j
  exact ⟨continuous_torusLift_slab (f := F) hF.continuousOn,
    continuous_torusLift_slab (f := G) hG.continuousOn,
    continuous_torusLift_slab (f := H) hH.continuousOn⟩

/-- Localized Hessian smoothing for the actual curved heat equation.
The initial square is propagated by the flat kernel at the full window lag. -/
theorem lag_sq_mul_norm_covariantHessianOneForm_sq_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b) u) (x : Torus2) :
    (b - a) ^ 2 * ‖covariantHessianOneForm act (B b) (u b) x‖ ^ 2 ≤
      Real.exp (∫ r in a..b, curvatureHessianWindowRate S act B a r) *
        (∫ z, torusHeatKernel (b - a) (x - z) * ‖u a z‖ ^ 2) := by
  let G (r : ℝ) := covariantGradientOneForm act (B r) (u r)
  let H (r : ℝ) := covariantHessianOneForm act (B r) (u r)
  let P (r : ℝ) (z : Torus2) := ‖u r z‖ ^ 2 + (r - a) * ‖G r z‖ ^ 2 +
    (r - a) ^ 2 * ‖H r z‖ ^ 2
  let F₀ (r : ℝ) (z : Torus2) := curvature S (B r) z 0 1
  let F₁ (r : ℝ) := covariantGradient S.bracket (B r) (F₀ r)
  let F₂ (r : ℝ) := covariantHessian S.bracket (B r) (F₀ r)
  let α := curvatureHessianWindowRate S act B a
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (higherCurvedLift B) (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans hb⟩, hp.2⟩)
  obtain ⟨hF₀, hF₁, hF₂⟩ := curved_curvature_jet_continuous S hab hBs
  obtain ⟨hf₀, hf₀'⟩ := curved_sup_norm_continuous (f := F₀) hF₀
  obtain ⟨hf₁, hf₁'⟩ := curved_sup_norm_continuous (f := F₁) hF₁
  obtain ⟨hf₂, hf₂'⟩ := curved_sup_norm_continuous (f := F₂) hF₂
  have hα : ContinuousOn α (Icc a b) :=
    ((hf₀.add ((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul
      hf₁)).add ((continuousOn_id.sub continuousOn_const).mul hf₂)).const_mul _
  have hUs : ContDiffOn ℝ 2 (higherCurvedLift u) (Icc a b ×ˢ univ) := hu.1.of_le (by simp)
  have hGs : ContDiffOn ℝ 2 (higherCurvedLift G) (Icc a b ×ˢ univ) :=
    (covariantGradientOneForm_evolution_of_isYMFlowOn S act hact ha hab hb hB hu).1.of_le (by simp)
  have hHs : ContDiffOn ℝ 2 (higherCurvedLift H) (Icc a b ×ˢ univ) :=
    (covariantHessianOneForm_evolution_of_isYMFlowOn S act hact ha hab hb hB hu).1.of_le (by simp)
  have hTime : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => p.1 - a) (Icc a b ×ˢ univ) :=
    (contDiff_fst.sub contDiff_const).contDiffOn
  have hP : ContDiffOn ℝ 2 (higherCurvedLift P) (Icc a b ×ˢ univ) :=
    ((hUs.norm_sq (𝕜 := ℝ)).add (hTime.mul (hGs.norm_sq (𝕜 := ℝ)))).add
      ((hTime.pow 2).mul (hHs.norm_sq (𝕜 := ℝ)))
  have hsub (r : ℝ) (hr : r ∈ Ioo a b) (z : Torus2) :
      deriv (fun v => P v z) r - flatLap (P r) z ≤ α r * P r z := by
    have hrI := Ioo_subset_Icc_self hr
    have hη : 0 ≤ r - a := sub_nonneg.mpr hr.1.le
    have hp : 0 ≤ P r z := by dsimp only [P]; positivity
    have h := curved_hessian_subsolution S act hact hskew ha hab hb hB hu hr z
    apply h.trans
    dsimp only [α, curvatureHessianWindowRate]
    gcongr
    · exact hf₀' r hrI z
    · exact hf₁' r hrI z
    · exact hf₂' r hrI z
  have h := scalar_flat_max_comparison hab hP (hasDerivAt_time_slice_of_contDiffOn hP) hα hsub x
  have h0 : P a = fun z => ‖u a z‖ ^ 2 := funext (fun z => by simp [P])
  rw [h0] at h
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
  exact (le_add_of_nonneg_left
    (show 0 ≤ ‖u b x‖ ^ 2 + (b - a) * ‖G b x‖ ^ 2 by positivity)).trans h

private theorem integral_mono_subinterval {s a b t : ℝ} (hsa : s ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t)) (hn : ∀ r ∈ Icc s t, 0 ≤ f r) :
    (∫ r in a..b, f r) ≤ ∫ r in s..t, f r := by
  refine intervalIntegral.integral_mono_interval hsa hab hbt ?_
    (hf.intervalIntegrable_of_Icc (hsa.trans (hab.trans hbt)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hn r (Ioc_subset_Icc_self hr)

private theorem terminal_weighted_force_le_one {s a t N : ℝ}
    (hst : s < t) (hat : a < t) (hmid : (s + t) / 2 ≤ a)
    (hlen : t - a = (t - s) / (2 * (1 + N)))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t)) (hfn : ∀ r ∈ Icc s t, 0 ≤ f r)
    (hN : (∫ r in s..t, Real.sqrt (r - s) * f r) ^ 2 ≤ N) :
    (∫ r in a..t, Real.sqrt (r - a) * f r) ≤ 1 := by
  let d := t - s
  let δ := t - a
  let F (r : ℝ) := Real.sqrt (r - s) * f r
  let M := ∫ r in s..t, F r
  let k := Real.sqrt (2 * δ / d)
  have hd : 0 < d := sub_pos.mpr hst
  have hδ : 0 < δ := sub_pos.mpr hat
  have hsa : s ≤ a := by linarith
  have hN' : 0 ≤ N := (sq_nonneg M).trans hN
  have hden : 0 < 1 + N := by positivity
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg hst.le (fun r hr =>
    mul_nonneg (Real.sqrt_nonneg _) (hfn r hr))
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hksq : k ^ 2 = 2 * δ / d := Real.sq_sqrt (by positivity)
  have hkM : k * M ≤ 1 := by
    apply (sq_le_sq₀ (mul_nonneg hk hM) (show (0 : ℝ) ≤ 1 by norm_num)).mp
    rw [mul_pow, hksq, one_pow]
    have heq : 2 * δ / d = 1 / (1 + N) := by
      change δ = d / (2 * (1 + N)) at hlen
      rw [hlen]
      field_simp [ne_of_gt hd, ne_of_gt hden]
    rw [heq]
    exact (div_mul_eq_mul_div _ _ _).trans_le
      ((div_le_iff₀ hden).mpr (by nlinarith only [hN]))
  have hScale (r : ℝ) (hr : r ∈ Icc a t) :
      Real.sqrt (r - a) ≤ k * Real.sqrt (r - s) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hk (Real.sqrt_nonneg _))).mp
    rw [mul_pow, hksq, Real.sq_sqrt (sub_nonneg.mpr hr.1),
      Real.sq_sqrt (sub_nonneg.mpr (hsa.trans hr.1))]
    calc
      _ ≤ δ := by dsimp only [δ]; linarith [hr.2]
      _ = (2 * δ / d) * (d / 2) := by field_simp [ne_of_gt hd]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [d]; linarith [hr.1]) (by positivity)
  have hF : ContinuousOn F (Icc s t) :=
    (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul hf
  have hsub : Icc a t ⊆ Icc s t := Icc_subset_Icc_left hsa
  have hF' : ContinuousOn (fun r => Real.sqrt (r - a) * f r) (Icc a t) :=
    (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul (hf.mono hsub)
  calc
    _ ≤ ∫ r in a..t, k * F r := by
      refine intervalIntegral.integral_mono_on hat.le (hF'.intervalIntegrable_of_Icc hat.le)
        (((hF.mono hsub).const_mul k).intervalIntegrable_of_Icc hat.le) (fun r hr => ?_)
      change _ ≤ k * (Real.sqrt (r - s) * f r)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hScale r hr) (hfn r (hsub hr))
    _ = k * ∫ r in a..t, F r := intervalIntegral.integral_const_mul _ _
    _ ≤ k * M := mul_le_mul_of_nonneg_left (integral_mono_subinterval hsa hat.le le_rfl hF
      (fun r hr => mul_nonneg (Real.sqrt_nonneg _) (hfn r hr))) hk
    _ ≤ 1 := hkM

private theorem terminal_linear_weighted_force_le_one {s a t N : ℝ}
    (hst : s < t) (hat : a < t) (hmid : (s + t) / 2 ≤ a)
    (hlen : t - a = (t - s) / (2 * (1 + N)))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t)) (hfn : ∀ r ∈ Icc s t, 0 ≤ f r)
    (hN : (∫ r in s..t, (r - s) * f r) ≤ N) :
    (∫ r in a..t, (r - a) * f r) ≤ 1 := by
  let d := t - s
  let δ := t - a
  let F (r : ℝ) := (r - s) * f r
  let M := ∫ r in s..t, F r
  let ratio := 2 * δ / d
  have hd : 0 < d := sub_pos.mpr hst
  have hδ : 0 < δ := sub_pos.mpr hat
  have hsa : s ≤ a := by linarith
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg hst.le (fun r hr =>
    mul_nonneg (sub_nonneg.mpr hr.1) (hfn r hr))
  have hN' : 0 ≤ N := hM.trans hN
  have hden : 0 < 1 + N := by positivity
  have hRatio : 0 ≤ ratio := by dsimp only [ratio]; positivity
  have hRatioM : ratio * M ≤ 1 := by
    change δ = d / (2 * (1 + N)) at hlen
    dsimp only [ratio]
    rw [hlen]
    have hEq : 2 * (d / (2 * (1 + N))) / d = 1 / (1 + N) := by
      field_simp [ne_of_gt hd, ne_of_gt hden]
    rw [hEq, div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ hden).mpr (by linarith only [hN])
  have hScale (r : ℝ) (hr : r ∈ Icc a t) : r - a ≤ ratio * (r - s) := calc
    _ ≤ δ := by dsimp only [δ]; linarith [hr.2]
    _ = ratio * (d / 2) := by dsimp only [ratio]; field_simp [ne_of_gt hd]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp only [d]; linarith [hr.1]) hRatio
  have hF : ContinuousOn F (Icc s t) := (continuousOn_id.sub continuousOn_const).mul hf
  have hsub : Icc a t ⊆ Icc s t := Icc_subset_Icc_left hsa
  have hF' : ContinuousOn (fun r => (r - a) * f r) (Icc a t) :=
    (continuousOn_id.sub continuousOn_const).mul (hf.mono hsub)
  calc
    _ ≤ ∫ r in a..t, ratio * F r := by
      refine intervalIntegral.integral_mono_on hat.le (hF'.intervalIntegrable_of_Icc hat.le)
        (((hF.mono hsub).const_mul ratio).intervalIntegrable_of_Icc hat.le) (fun r hr => ?_)
      change _ ≤ ratio * ((r - s) * f r)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hScale r hr) (hfn r (hsub hr))
    _ = ratio * ∫ r in a..t, F r := intervalIntegral.integral_const_mul _ _
    _ ≤ ratio * M := mul_le_mul_of_nonneg_left (integral_mono_subinterval hsa hat.le le_rfl hF
      (fun r hr => mul_nonneg (sub_nonneg.mpr hr.1) (hfn r hr))) hRatio
    _ ≤ 1 := hRatioM

/-- On the terminal window, higher-curvature terms have bounded integrals.
The zeroth-order curvature term is retained on the full positive-gap slab. -/
theorem exists_terminal_window_curvatureHessian_rate_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    0 ≤ curvatureHessianWindowControl S act B s t ∧
    0 ≤ curvature01ActionL1 S act B s t ∧
    ∃ a : ℝ, (s + t) / 2 ≤ a ∧ a < t ∧
      t - a = (t - s) / (2 * (1 + curvatureHessianWindowControl S act B s t)) ∧
      (∫ r in a..t, curvatureHessianWindowRate S act B a r) ≤
        100 * (curvature01ActionL1 S act B s t + 2) := by
  let F₀ (r : ℝ) (z : Torus2) := curvature S (B r) z 0 1
  let F₁ (r : ℝ) := covariantGradient S.bracket (B r) (F₀ r)
  let F₂ (r : ℝ) := covariantHessian S.bracket (B r) (F₀ r)
  let L := 2 * ‖act.toContinuousBilinearMap‖
  let c₀ (r : ℝ) := L * ⨆ z : Torus2, ‖F₀ r z‖
  let c₁ (r : ℝ) := L * ⨆ z : Torus2, ‖F₁ r z‖
  let c₂ (r : ℝ) := L * ⨆ z : Torus2, ‖F₂ r z‖
  let M₁ := weightedCurvatureGradient01L1 S act B s t
  let M₂ := weightedCurvatureHessian01L1 S act B s t
  let N := curvatureHessianWindowControl S act B s t
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (higherCurvedLift B) (Icc s t ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨hs.trans_le hp.1.1, hp.1.2.trans ht⟩, hp.2⟩)
  obtain ⟨hF₀, hF₁, hF₂⟩ := curved_curvature_jet_continuous S hst hB'
  obtain ⟨hf₀, hf₀'⟩ := curved_sup_norm_continuous (f := F₀) hF₀
  obtain ⟨hf₁, hf₁'⟩ := curved_sup_norm_continuous (f := F₁) hF₁
  obtain ⟨hf₂, hf₂'⟩ := curved_sup_norm_continuous (f := F₂) hF₂
  have hc₀ (r : ℝ) (hr : r ∈ Icc s t) : 0 ≤ c₀ r :=
    mul_nonneg (by dsimp only [L]; positivity) ((norm_nonneg _).trans (hf₀' r hr 0))
  have hc₁ (r : ℝ) (hr : r ∈ Icc s t) : 0 ≤ c₁ r :=
    mul_nonneg (by dsimp only [L]; positivity) ((norm_nonneg _).trans (hf₁' r hr 0))
  have hc₂ (r : ℝ) (hr : r ∈ Icc s t) : 0 ≤ c₂ r :=
    mul_nonneg (by dsimp only [L]; positivity) ((norm_nonneg _).trans (hf₂' r hr 0))
  have hM₂ : 0 ≤ M₂ := intervalIntegral.integral_nonneg hst.le (fun r hr =>
    mul_nonneg (sub_nonneg.mpr hr.1) (hc₂ r hr))
  have hN : 0 ≤ N := add_nonneg (sq_nonneg _) hM₂
  have hZ : 0 ≤ curvature01ActionL1 S act B s t := intervalIntegral.integral_nonneg hst.le hc₀
  let d := t - s
  let δ := d / (2 * (1 + N))
  let a := t - δ
  have hd : 0 < d := sub_pos.mpr hst
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ' : δ ≤ d / 2 :=
    div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith only [hN])
  have hmid : (s + t) / 2 ≤ a := by dsimp only [d] at hδ'; dsimp only [a]; linarith
  have hat : a < t := by dsimp only [a]; linarith
  have hsa : s ≤ a := by linarith
  have hLen : t - a = δ := by dsimp only [a]; ring
  refine ⟨hN, hZ, a, hmid, hat, hLen, ?_⟩
  have h₁ := terminal_weighted_force_le_one hst hat hmid hLen (f := c₁)
    (hf₁.const_mul L) hc₁ (show M₁ ^ 2 ≤ N from le_add_of_nonneg_right hM₂)
  have h₂ := terminal_linear_weighted_force_le_one hst hat hmid hLen (f := c₂)
    (hf₂.const_mul L) hc₂ (show M₂ ≤ N from le_add_of_nonneg_left (sq_nonneg M₁))
  have h₀ := integral_mono_subinterval hsa hat.le le_rfl (hf₀.const_mul L) hc₀
  have hsub : Icc a t ⊆ Icc s t := Icc_subset_Icc_left hsa
  have hI₀ := ((hf₀.const_mul L).mono hsub).intervalIntegrable_of_Icc (μ := volume) hat.le
  have hI₁ : IntervalIntegrable (fun r => Real.sqrt (r - a) * c₁ r) volume a t :=
    (((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn).mul
      ((hf₁.const_mul L).mono hsub)).intervalIntegrable_of_Icc hat.le
  have hI₂ : IntervalIntegrable (fun r => (r - a) * c₂ r) volume a t :=
    ((continuousOn_id.sub continuousOn_const).mul
      ((hf₂.const_mul L).mono hsub)).intervalIntegrable_of_Icc hat.le
  have heq (r : ℝ) : curvatureHessianWindowRate S act B a r =
      100 * (c₀ r + Real.sqrt (r - a) * c₁ r + (r - a) * c₂ r) := by
    dsimp only [curvatureHessianWindowRate, c₀, c₁, c₂, L, F₀, F₁, F₂]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hI₀.add hI₁) hI₂,
    intervalIntegral.integral_add hI₀ hI₁]
  change _ ≤ 100 * ((∫ r in s..t, c₀ r) + 2)
  linarith only [h₀, h₁, h₂]

private theorem flat_hessian_column_convolution {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (x y : Torus2) :
    (∫ z, torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) =
      torusHeatKernel (d + e) (x - y) := by
  rw [← integral_add_right_eq_self
    (fun z : Torus2 => torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) y]
  calc
    _ = ∫ z, torusHeatKernel d z * torusHeatKernel e ((x - y) - z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [add_sub_cancel_right, mul_comm]
      congr 1
      abel_nf
    _ = _ := integral_torusHeatKernel_mul_sub hd he (x - y)

omit [FiniteDimensional ℝ E] in
private theorem integrate_hessian_column_sq {d e C J : ℝ} (hd : 0 < d) (he : 0 < e)
    (x y : Torus2) (w : OneFormVal E) {u : Torus2 → OneFormVal E} (hu : Continuous u)
    (h : ∀ z, ‖u z‖ ≤ (J * torusHeatKernel d (z - y)) * ‖w‖)
    (hC : ∀ z, torusHeatKernel d z ≤ C) :
    (∫ z, torusHeatKernel e (x - z) * ‖u z‖ ^ 2) ≤
      J ^ 2 * (C * ‖w‖ ^ 2 * torusHeatKernel (d + e) (x - y)) := by
  let F (z : Torus2) := torusHeatKernel e (x - z)
  let G (z : Torus2) := torusHeatKernel d (z - y)
  have hF : Continuous F := (continuous_torusHeatKernel he).comp
    (continuous_const.sub continuous_id)
  have hG : Continuous G := (continuous_torusHeatKernel hd).comp
    (continuous_id.sub continuous_const)
  calc
    _ ≤ ∫ z, (J ^ 2 * (C * ‖w‖ ^ 2)) * (F z * G z) := by
      refine integral_mono
        ((hF.mul (hu.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((hF.mul hG).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
      intro z
      have hFn : 0 ≤ F z := (torusHeatKernel_pos he _).le
      have hGn : 0 ≤ G z := (torusHeatKernel_pos hd _).le
      have hsq : ‖u z‖ ^ 2 ≤ J ^ 2 * G z ^ 2 * ‖w‖ ^ 2 := by
        simpa only [← mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h z) 2
      have hGsq : G z ^ 2 ≤ C * G z := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hC (z - y)) hGn
      calc
        _ ≤ F z * (J ^ 2 * G z ^ 2 * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hFn
        _ ≤ F z * (J ^ 2 * (C * G z) * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hGsq (sq_nonneg _)) (sq_nonneg _)) hFn
        _ = _ := by ring
    _ = _ := by
      rw [integral_const_mul,
        show (∫ z, F z * G z) = _ from flat_hessian_column_convolution hd he x y]
      ring

private theorem curvatureHeatPotential_norm_le_zeroth
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (x : Torus2) :
    ‖curvatureHeatPotential S act A x‖ ≤
      4 * (2 * ‖act.toContinuousBilinearMap‖ * ‖curvature S A x 0 1‖) := by
  let c := 2 * ‖act.toContinuousBilinearMap‖ * ‖curvature S A x 0 1‖
  let R := curvatureHeatPotential S act A x
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  refine ContinuousLinearMap.opNorm_le_bound R (by positivity) (fun v => ?_)
  have h (i : Fin 2) : ‖R v i‖ ≤ 2 * c * ‖v‖ :=
    norm_curvatureContraction_le act _ _
      (fun l => (curvature_component_jet_norm_le S A x i l 0 0).1)
      (fun l => PiLp.norm_apply_le v l)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2 _ (R v), Fin.sum_univ_two]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (h 0) 2,
    pow_le_pow_left₀ (norm_nonneg _) (h 1) 2, sq_nonneg (c * ‖v‖)]

private theorem integral_curvatureHeatPotential_prefix_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s a t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hs : 0 < s) (hsa : s < a) (hat : a ≤ t) (ht : t ≤ T) :
    (∫ r in s..a, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) ≤
      4 * curvature01ActionL1 S act B s t := by
  have hst := hsa.trans_le hat
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (higherCurvedLift B) (Icc s t ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨hs.trans_le hp.1.1, hp.1.2.trans ht⟩, hp.2⟩)
  let F (r : ℝ) (z : Torus2) := curvature S (B r) z 0 1
  let R (r : ℝ) (z : Torus2) := curvatureHeatPotential S act (B r) z
  let c (r : ℝ) := 2 * ‖act.toContinuousBilinearMap‖ * ⨆ z : Torus2, ‖F r z‖
  obtain ⟨hF, hF'⟩ := curved_sup_norm_continuous (f := F)
    (curved_curvature_jet_continuous S hst hB').1
  have hJ (i j : Fin 2) :
      Continuous (fun p : Icc s t × Torus2 => curvature S (B p.1) p.2 i j) :=
    continuous_torusLift_slab (f := fun r z => curvature S (B r) z i j)
      (contDiffOn_curvature_torusLift S hst (m := 0) (hB'.of_le (by simp)) i j).continuousOn
  have hR : Continuous (fun p : Icc s t × Torus2 => R p.1 p.2) :=
    ((curvatureHeatAction act).continuous.comp
      (continuous_pi fun i => continuous_pi (hJ i))).const_smul (2 : ℝ)
  have hκ := (curved_sup_norm_continuous (f := R) hR).1
  have hc : ContinuousOn c (Icc s t) := hF.const_mul _
  have hcn (r : ℝ) (hr : r ∈ Icc s t) : 0 ≤ c r :=
    mul_nonneg (by positivity) ((norm_nonneg _).trans (hF' r hr 0))
  have hsub : Icc s a ⊆ Icc s t := Icc_subset_Icc_right hat
  calc
    _ ≤ ∫ r in s..a, 4 * c r := by
      refine intervalIntegral.integral_mono_on hsa.le
        ((hκ.mono hsub).intervalIntegrable_of_Icc hsa.le)
        (((hc.mono hsub).const_mul 4).intervalIntegrable_of_Icc hsa.le) (fun r hr => ?_)
      apply ciSup_le
      intro z
      exact (curvatureHeatPotential_norm_le_zeroth S act (B r) z).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hF' r (hsub hr) z) (by positivity)) (by norm_num))
    _ = 4 * ∫ r in s..a, c r := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_mono_subinterval le_rfl hsa.le hat hc hcn) (by norm_num)

/-- Squared positive-gap bound for the second terminal derivative of an
actual curved kernel column, at the full flat heat lag. -/
theorem exists_norm_covariantHessianOneForm_isCovHeatKernelCurv_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : OneFormVal E),
      ‖covariantHessianOneForm act (B t) (fun z => q s y t z w) x‖ ^ 2 ≤
        Real.exp (108 * curvature01ActionL1 S act B s t) *
          (C * (1 + curvatureHessianWindowControl S act B s t) ^ 2 * ‖w‖ ^ 2 *
            torusHeatKernel (t - s) (x - y) / (t - s) ^ 3) := by
  obtain ⟨C, hC, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨8 * C * Real.exp 200, by positivity, ?_⟩
  intro S act hact hskew s t T B hB q hq hs hst ht hone y x w
  let d := t - s
  let N := curvatureHessianWindowControl S act B s t
  let A := 1 + N
  let Z := curvature01ActionL1 S act B s t
  let K := torusHeatKernel d (x - y)
  let G := ‖covariantHessianOneForm act (B t) (fun z => q s y t z w) x‖ ^ 2
  have hd : 0 < d := sub_pos.mpr hst
  obtain ⟨hN, hZ, a, hmid, hat, hLen, hSmall⟩ :=
    exists_terminal_window_curvatureHessian_rate_le S act hB hs hst ht
  have hA : 0 < A := by dsimp only [A, N]; positivity
  have hsa : s < a := by linarith
  let e := a - s
  let δ := t - a
  let L := ∫ r in a..t, curvatureHessianWindowRate S act B a r
  let J := ∫ r in s..a, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖
  let u (r : ℝ) (z : Torus2) := q s y r z w
  have he : 0 < e := sub_pos.mpr hsa
  have hδ : 0 < δ := sub_pos.mpr hat
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (higherCurvedLift B) (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨(hs.trans hsa).trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  have hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a t) u :=
    isClassicalSolOn_isCovHeatKernelCurv_column S act hskew hs hsa hat ht hBa hq y w
  have hLoc : δ ^ 2 * G ≤ Real.exp L *
      (∫ z, torusHeatKernel δ (x - z) * ‖u a z‖ ^ 2) :=
    lag_sq_mul_norm_covariantHessianOneForm_sq_le S act hact hskew (hs.trans hsa) hat ht hB hu x
  have hU (z : Torus2) : ‖u a z‖ ≤ (Real.exp J * torusHeatKernel e (z - y)) * ‖w‖ :=
    ((q s y a z).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      (norm_isCovHeatKernelCurv_le_torusHeatKernel S act hskew (hB.1.of_le (by simp))
        hq hs hsa (hat.le.trans ht) y z) (norm_nonneg _))
  have hUc : Continuous (u a) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (f := u) hu.1 (left_mem_Icc.mpr hat.le)).continuous
  have hSup (z : Torus2) : torusHeatKernel e z ≤ 2 * C / d := calc
    _ ≤ C * Real.exp (-‖z‖ ^ 2 / (8 * e)) / e := hFlat he (by dsimp [e]; linarith) z
    _ ≤ C / e := by
      refine div_le_div_of_nonneg_right ?_ he.le
      exact mul_le_of_le_one_right hC.le
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
    _ ≤ C / (d / 2) :=
      div_le_div_of_nonneg_left hC.le (by positivity) (by dsimp [d, e]; linarith)
    _ = _ := by field_simp [ne_of_gt hd]
  have hI := integrate_hessian_column_sq he hδ x y w hUc hU hSup
  rw [show e + δ = d by dsimp only [e, δ, d]; ring] at hI
  have hJ : J ≤ 4 * Z := integral_curvatureHeatPotential_prefix_le S act hB hs hsa hat.le ht
  change L ≤ 100 * (Z + 2) at hSmall
  have hExp : Real.exp L * (Real.exp J) ^ 2 ≤ Real.exp (108 * Z + 200) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hJ, hSmall])
  have h := hLoc.trans (mul_le_mul_of_nonneg_left hI (Real.exp_nonneg L))
  rw [← mul_assoc] at h
  have hK : 0 ≤ K := (torusHeatKernel_pos hd _).le
  have hBound : (d / (2 * A)) ^ 2 * G ≤
      Real.exp (108 * Z + 200) * ((2 * C / d) * ‖w‖ ^ 2 * K) := by
    change δ = d / (2 * A) at hLen
    rw [hLen] at h
    exact h.trans (mul_le_mul_of_nonneg_right hExp (by positivity))
  change G ≤ Real.exp (108 * Z) * (8 * C * Real.exp 200 * A ^ 2 * ‖w‖ ^ 2 * K / d ^ 3)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hd 3)).mpr
  calc
    G * d ^ 3 = 4 * A ^ 2 * d * ((d / (2 * A)) ^ 2 * G) := by
      field_simp [ne_of_gt hA]
      norm_num
    _ ≤ 4 * A ^ 2 * d * (Real.exp (108 * Z + 200) * ((2 * C / d) * ‖w‖ ^ 2 * K)) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = _ := by
      rw [Real.exp_add]
      field_simp [ne_of_gt hd]
      ring

/-- The second terminal covariant derivative of the actual curved kernel
has the two-dimensional order-two Gaussian scaling. -/
theorem exists_norm_covariantHessianOneForm_isCovHeatKernelCurv_le_gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : OneFormVal E),
      ‖covariantHessianOneForm act (B t) (fun z => q s y t z w) x‖ ≤
        Real.exp (54 * curvature01ActionL1 S act B s t) *
          (C * (1 + curvatureHessianWindowControl S act B s t) * ‖w‖ *
            Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) / (t - s) ^ 2) := by
  obtain ⟨C, hC, hHess⟩ := exists_norm_covariantHessianOneForm_isCovHeatKernelCurv_sq_le
    (𝔨 := 𝔨) (V := V) (E := E) (n := n)
  obtain ⟨D, hD, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨Real.sqrt (C * D), Real.sqrt_pos.2 (mul_pos hC hD), ?_⟩
  intro S act hact hskew s t T B hB q hq hs hst ht hone y x w
  let d := t - s
  let N := curvatureHessianWindowControl S act B s t
  let Z := curvature01ActionL1 S act B s t
  let Q := Real.exp (-(dist x y) ^ 2 / (16 * d))
  have hd : 0 < d := sub_pos.mpr hst
  have hN : 0 ≤ N := (exists_terminal_window_curvatureHessian_rate_le S act hB hs hst ht).1
  have hQ : Q ^ 2 = Real.exp (-‖x - y‖ ^ 2 / (8 * d)) := by
    dsimp only [Q]
    rw [pow_two, ← Real.exp_add, dist_eq_norm]
    congr 1
    field_simp [ne_of_gt hd]
    ring
  have hZ : (Real.exp (54 * Z)) ^ 2 = Real.exp (108 * Z) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hK : torusHeatKernel d (x - y) ≤ D * Q ^ 2 / d := by
    rw [hQ]
    exact hFlat hd hone (x - y)
  change _ ≤ Real.exp (54 * Z) *
    (Real.sqrt (C * D) * (1 + N) * ‖w‖ * Q / d ^ 2)
  apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [Q]; positivity)).mp
  calc
    _ ≤ Real.exp (108 * Z) * (C * (1 + N) ^ 2 * ‖w‖ ^ 2 *
        torusHeatKernel d (x - y) / d ^ 3) := hHess S act hact hskew hB hq hs hst ht hone y x w
    _ ≤ Real.exp (108 * Z) * (C * (1 + N) ^ 2 * ‖w‖ ^ 2 * (D * Q ^ 2 / d) / d ^ 3) := by
      gcongr
    _ = _ := by
      simp only [mul_pow, div_pow, hZ, Real.sq_sqrt (mul_nonneg hC.le hD.le)]
      field_simp [ne_of_gt hd]

end Proofs
end YangMillsGlobal
