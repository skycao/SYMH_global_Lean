module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Heat.StationaryComparison
public import YangMillsGlobal.YMFlow.RoughBackgroundRepresentationComparison

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Lemmas
import YangMillsGlobal.Frozen.Gauge.ExistsUniqueGaugeActionHiggs
import YangMillsGlobal.InvNorm.HolderGaugeOperations
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothHeatComparison

/-!
# Componentwise representations for rough gauge action

Internal representation lift for the curved clause of `le:B-YMHFsmooth-heat-comparison`.
The lift makes the rough Higgs action and its trace theorem available for `W`-valued one-forms
while keeping the original connection and curved heat generators.
-/

public section

open Filter Set
open scoped Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 W : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Internal. Keep the connection data of `R` and give `W`-valued one-forms the componentwise
orthogonal representation, the diagonal infinitesimal action, and zero mass. -/
@[expose] noncomputable def componentSetting (R : YMHSetting n 𝔤 W) :
    YMHSetting n 𝔤 (OneFormVal W) := by
  let diagonal : (W →L[ℝ] W) →ₐ[ℝ] (OneFormVal W →L[ℝ] OneFormVal W) :=
    { toFun := fun A => (diagBlockLin A.toLinearMap).toContinuousLinearMap
      map_one' := by
        ext u i
        rfl
      map_mul' A B := by
        ext u i
        rfl
      map_zero' := by
        ext u i
        rfl
      map_add' A B := by
        ext u i
        rfl
      commutes' r := by
        ext u i
        rfl }
  let componentRep : R.G →* (OneFormVal W ≃ₗᵢ[ℝ] OneFormVal W) :=
    { toFun := fun k => LinearIsometryEquiv.piLpCongrRight 2 (fun _ => R.ρ k)
      map_one' := by
        rw [map_one]
        ext u i
        rfl
      map_mul' := by
        intro k l
        ext u i
        change R.ρ (k * l) (u i) = _
        rw [map_mul]
        rfl }
  have hDiagonal : Continuous diagonal := diagonal.toLinearMap.continuous_of_finiteDimensional
  refine R.withRepresentation componentRep (hDiagonal.comp R.continuous_ρ)
    (diagonal.toLinearMap.comp R.ρStar) ?_
  intro X t k hk
  let completeW : CompleteSpace W := FiniteDimensional.complete ℝ W
  let completeOneForm : CompleteSpace (OneFormVal W) :=
    FiniteDimensional.complete ℝ (OneFormVal W)
  let rationalOperatorAlgebra : NormedAlgebra ℚ (W →L[ℝ] W) :=
    NormedAlgebra.restrictScalars ℚ ℝ (W →L[ℝ] W)
  let rationalOneFormAlgebra : Algebra ℚ (OneFormVal W →L[ℝ] OneFormVal W) :=
    (NormedAlgebra.restrictScalars ℚ ℝ (OneFormVal W →L[ℝ] OneFormVal W)).toAlgebra
  have hExp := NormedSpace.map_exp diagonal hDiagonal (t • R.ρStar X)
  rw [map_smul] at hExp
  exact (congrArg diagonal (R.ρ_exp X t k hk)).trans hExp

/-- Internal. The lifted gauge representation acts on each component of a one-form. -/
theorem componentSetting_ρ_apply (R : YMHSetting n 𝔤 W) (k : R.G) (u : OneFormVal W)
    (i : Fin 2) : (componentSetting R).ρ k u i = R.ρ k (u i) := rfl

/-- Internal. The lifted gauge representation is an isometry in the one-form norm. -/
theorem componentSetting_ρ_isometry (R : YMHSetting n 𝔤 W) (k : R.G) :
    Isometry ((componentSetting R).ρ k) := ((componentSetting R).ρ k).isometry

/-- Internal. The infinitesimal action of the lifted representation is the one-form action. -/
theorem higgsAct_componentSetting (R : YMHSetting n 𝔤 W) :
    higgsAct (componentSetting R) = oneFormAct (higgsAct R) := by
  ext X u i
  rfl

/-- Internal. Curvature uses the original Lie bracket. -/
theorem curvature_componentSetting (R : YMHSetting n 𝔤 W) (A : Torus2 → OneFormVal 𝔤) :
    curvature (componentSetting R) A = curvature R A := rfl

/-- Internal. The two-form curvature norm uses the original connection data. -/
theorem curvNorm_componentSetting (R : YMHSetting n 𝔤 W) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (F : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (s₀ t₀ : ℝ) (k : ℕ) :
    curvNorm (componentSetting R) B F s₀ t₀ k = curvNorm R B F s₀ t₀ k := rfl

/-- Internal. The Gronwall perturbation loss uses the original connection data. -/
theorem gronwallPertLoss_componentSetting (R : YMHSetting n 𝔤 W) (C₀ T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (k : ℕ) :
    gronwallPertLoss (componentSetting R) C₀ T B k = gronwallPertLoss R C₀ T B k := rfl

/-- Internal. The connection datum norm uses the curved propagation for the original bracket. -/
theorem covariantHeatJetOrderTwoNormCurv_componentSetting (R : YMHSetting n 𝔤 W) (κ α T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (u₀ : TestDual (OneFormVal 𝔤)) :
    covariantHeatJetOrderTwoNormCurv (componentSetting R) κ α T B u₀ =
      covariantHeatJetOrderTwoNormCurv R κ α T B u₀ := rfl

/-- Internal. The lifted setting gives the same Yang–Mills flow predicate. -/
theorem isYMFlowOn_componentSetting (R : YMHSetting n 𝔤 W) (I : Set ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) :
    IsYMFlowOn (componentSetting R) I B ↔ IsYMFlowOn R I B := Iff.rfl

/-- Internal. The lifted setting gives the same rough admissibility predicate. -/
theorem roughAdmissibleWitness_componentSetting (R : YMHSetting n 𝔤 W) (κ C₀ T K C : ℝ)
    (Bs : ℝ → Torus2 → OneFormVal 𝔤) (u₀ : TestDual (OneFormVal 𝔤))
    (B U L : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → R.G) (g₀ : Torus2 → R.G) :
    RoughAdmissibleWitness (componentSetting R) κ C₀ T K C Bs u₀ B U L g g₀ ↔
      RoughAdmissibleWitness R κ C₀ T K C Bs u₀ B U L g g₀ := Iff.rfl

/-- Internal. Little Hölder gauges act uniquely on negative Hölder `W`-valued one-forms. -/
theorem existsUnique_isGaugeActionHiggs_componentSetting (R : YMHSetting n 𝔤 W)
    {κ : ℝ} {g : Torus2 → R.G} {u : TestDual (OneFormVal W)}
    (hg : IsHolderGauge R (1 - κ) g) (hu : u ∈ negHolderSpace (-κ)) :
    ∃! v, IsGaugeActionHiggs (componentSetting R) κ g u v :=
  YangMillsGlobal.existsUnique_isGaugeActionHiggs (componentSetting R) hg hu

/-- Internal. The difference of the two curved propagations has zero negative Hölder trace
after pulling the propagation on `B` back by the moving gauge. -/
theorem exists_gaugeInv_componentCurved_difference_zeroTrace (R : YMHSetting n 𝔤 W)
    {κ T : ℝ} (hT : 0 < T) {g : ℝ → Torus2 → R.G} {v₀ w₀ : TestDual (OneFormVal W)}
    (hAct : IsGaugeActionHiggs (componentSetting R) κ (g 0) v₀ w₀)
    (hg : ∀ t ∈ Icc 0 T, IsHolderGauge R (1 - κ) (g t))
    (hG : Tendsto (fun t => holderNormLtOne (1 - κ)
      (gaugeMatrix R (g 0) - gaugeMatrix R (g t))) (𝓝[Icc 0 T] 0) (𝓝 0))
    {B Bs : ℝ → Torus2 → OneFormVal 𝔤} {w v : ℝ → Torus2 → OneFormVal W}
    (hw : IsCovHeatPropagationCurv R (higgsAct R) κ T B w₀ w)
    (hv : IsCovHeatPropagationCurv R (higgsAct R) κ T Bs v₀ v) :
    ∃ f : ℝ → C(Torus2, OneFormVal W), ∃ F : ℝ → TestDual (OneFormVal W),
      (∀ t ∈ Ioc 0 T, ∀ x, f t x = (componentSetting R).ρ (g t x)⁻¹ (w t x) - v t x) ∧
      (∀ t ∈ Ioc 0 T, IsRepresentedBy (F t) (f t)) ∧
      Tendsto (fun t => negHolderNorm (-κ) (F t)) (𝓝[>] 0) (𝓝 0) :=
  (componentSetting R).exists_gaugeInv_higgs_difference_zeroTrace hT hAct hg hG
    (L₁ := fun t => covLapCurv R (higgsAct R) (B t))
    (L₂ := fun t => covLapCurv R (higgsAct R) (Bs t)) hw hv

/-- Internal. A rough admissibility witness supplies the gauge for the zero-trace difference
of the curved propagations on each positive prefix. -/
theorem RoughAdmissibleWitness.exists_gaugeInv_componentCurved_difference_zeroTrace
    {R : YMHSetting n 𝔤 W} {κ C₀ T K C : ℝ} {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤}
    {u₀ : TestDual (OneFormVal 𝔤)} {g : ℝ → Torus2 → R.G} {g₀ : Torus2 → R.G}
    (hA : RoughAdmissibleWitness R κ C₀ T K C Bs u₀ B U L g g₀)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 T) {v₀ w₀ : TestDual (OneFormVal W)}
    {v w : ℝ → Torus2 → OneFormVal W}
    (hAct : IsGaugeActionHiggs (componentSetting R) κ g₀ v₀ w₀)
    (hv : IsCovHeatPropagationCurv R (higgsAct R) κ t₀ Bs v₀ v)
    (hw : IsCovHeatPropagationCurv R (higgsAct R) κ t₀ B w₀ w) :
    ∃ f : ℝ → C(Torus2, OneFormVal W), ∃ F : ℝ → TestDual (OneFormVal W),
      (∀ t ∈ Ioc 0 t₀, ∀ x, f t x = (componentSetting R).ρ (g t x)⁻¹ (w t x) - v t x) ∧
      (∀ t ∈ Ioc 0 t₀, IsRepresentedBy (F t) (f t)) ∧
      Tendsto (fun t => negHolderNorm (-κ) (F t)) (𝓝[>] 0) (𝓝 0) := by
  have hSub : Icc 0 t₀ ⊆ Icc 0 T := Icc_subset_Icc_right ht₀.2
  have hRegular : 0 < 1 - κ ∧ 1 - κ < 1 :=
    ⟨(half_pos zero_lt_one).trans hAct.1.1, hAct.1.2.1⟩
  refine YangMillsGlobal.Proofs.exists_gaugeInv_componentCurved_difference_zeroTrace
    R ht₀.1 (hA.1.symm ▸ hAct) (fun t ht => hA.2.1 t (hSub ht)) ?_ hw hv
  have hLim := hA.2.2.1 0 ⟨le_rfl, ht₀.1.le.trans ht₀.2⟩
  refine (hLim.mono_left (nhdsWithin_mono _ hSub)).congr fun t => ?_
  rw [← holderNormLtOne_neg hRegular (gaugeMatrix R (g t) - gaugeMatrix R (g 0)), neg_sub]

end YangMillsGlobal.Proofs

end
