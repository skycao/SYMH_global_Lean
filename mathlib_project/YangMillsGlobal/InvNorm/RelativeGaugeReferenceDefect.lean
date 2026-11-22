module

public import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import YangMillsGlobal.Gauge.MatrixGaugeAction
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.MetricSpace.Bounded

/-! # The reference defect of the actual relative gauge

For a smooth reference gauge `h` and a connection `A`, the defect
`div(h·A) − Ad_h div A` contains no derivative of `A`: it equals
`Σⱼ ([Xⱼ, Ad_h Aⱼ] − ∂ⱼXⱼ)` with `X = gaugeRightMaurerCartan h`, and so it is
bounded by `C (1 + ‖A‖)` pointwise, with `C` depending only on `h`. -/

public section

open Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance {n : ℕ} : TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

namespace YMHSetting

variable (S : YMHSetting n 𝔤 V)

/-- The reference defect `div(h·A) − Ad_h div A` of the actual matrix gauge action. -/
@[expose] noncomputable def relativeReferenceDefect (h : Torus2 → S.G)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) : 𝔤 :=
  divFlat (S.matrixGaugeActionConn h A) x - S.matrixAdjointOperator (h x) (divFlat A x)

/-- Sign-correct cancellation: the reference defect has no derivative of `A`. -/
theorem relativeReferenceDefect_eq (h : Torus2 → S.G) (hh : IsSmoothGauge S h)
    (A : Torus2 → OneFormVal 𝔤) (hA : Differentiable ℝ (A ∘ torusProj)) (x : Torus2) :
    S.relativeReferenceDefect h A x =
      ∑ j : Fin 2, (S.bracket (S.gaugeRightMaurerCartan h j x)
          (S.matrixAdjointOperator (h x) (A x j)) -
        torusPartial j (S.gaugeRightMaurerCartan h j) x) := by
  have e := S.matrixAdjointOperator_divFlat_sub_divFlat_matrixGaugeActionConn h hh A hA x
  rw [relativeReferenceDefect,
    ← neg_sub (S.matrixAdjointOperator (h x) (divFlat A x)), e, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => neg_sub _ _

/-- The right Maurer–Cartan coefficient of a smooth gauge has a `C¹` lift. -/
theorem contDiff_one_gaugeRightMaurerCartan_comp (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (j : Fin 2) : ContDiff ℝ 1 (S.gaugeRightMaurerCartan g j ∘ torusProj) := by
  have hM : ContDiff ℝ (⊤ : ℕ∞) (gaugeMatrix S g ∘ torusProj) := hg
  have hInv : ContDiff ℝ (⊤ : ℕ∞) (gaugeMatrix S g⁻¹ ∘ torusProj) := S.isSmoothGauge_inv hg
  have h2 : ContDiff ℝ 2 (gaugeMatrix S g ∘ torusProj) := hM.of_le (by simp)
  have hN : ContDiff ℝ 1 (fun y => gaugeMatrix S g⁻¹ (torusProj y)) := hInv.of_le (by simp)
  have hD : ContDiff ℝ 1
      (fun y => fderiv ℝ (gaugeMatrix S g ∘ torusProj) y (Pi.single j (1 : ℝ))) :=
    (h2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hEq : S.gaugeRightMaurerCartan g j ∘ torusProj = fun y =>
      S.matrixRightLieOperatorCLM (gaugeMatrix S g⁻¹ (torusProj y))
        (fderiv ℝ (gaugeMatrix S g ∘ torusProj) y (Pi.single j (1 : ℝ))) := by
    funext y
    rw [Function.comp_apply, gaugeRightMaurerCartan, matrixRightLieOperatorCLM_apply,
      torusPartial_torusProj (h2.differentiable (by simp) y) j]
  rw [hEq]
  exact (S.matrixRightLieOperatorCLM.contDiff.comp hN).clm_apply hD

private theorem norm_bracket_le_referenceDefect (X Y : 𝔤) :
    ‖S.bracket X Y‖ ≤ ‖S.bracket.toContinuousBilinearMap‖ * ‖X‖ * ‖Y‖ := by
  let C := S.bracket.toContinuousBilinearMap
  change ‖C X Y‖ ≤ ‖C‖ * ‖X‖ * ‖Y‖
  exact ((C X).le_opNorm Y).trans (mul_le_mul_of_nonneg_right (C.le_opNorm X) (norm_nonneg _))

/-- The reference defect is bounded by `C (1 + ‖A‖)`, with `C` depending only on `h`. -/
theorem exists_norm_relativeReferenceDefect_le (h : Torus2 → S.G) (hh : IsSmoothGauge S h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Torus2 → OneFormVal 𝔤, Differentiable ℝ (A ∘ torusProj) →
      ∀ x, ‖S.relativeReferenceDefect h A x‖ ≤ C * (1 + ‖A x‖) := by
  have hC1 (j : Fin 2) := S.contDiff_one_gaugeRightMaurerCartan_comp h hh j
  have hX (j : Fin 2) : Continuous (S.gaugeRightMaurerCartan h j) :=
    continuous_of_continuous_comp_torusProj (hC1 j).continuous
  have hdX (j : Fin 2) : Continuous (torusPartial j (S.gaugeRightMaurerCartan h j)) :=
    continuous_torusPartial (hC1 j) j
  have hBound (j : Fin 2) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖S.gaugeRightMaurerCartan h j x‖ ≤ M ∧
      ‖torusPartial j (S.gaugeRightMaurerCartan h j) x‖ ≤ M := by
    obtain ⟨M₁, hM₁⟩ := (isCompact_univ : IsCompact (univ : Set Torus2)).exists_bound_of_continuousOn
      (hX j).continuousOn
    obtain ⟨M₂, hM₂⟩ := (isCompact_univ : IsCompact (univ : Set Torus2)).exists_bound_of_continuousOn
      (hdX j).continuousOn
    refine ⟨max (max M₁ M₂) 0, le_max_right _ _, fun x => ⟨?_, ?_⟩⟩
    · exact (hM₁ x (mem_univ x)).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hM₂ x (mem_univ x)).trans ((le_max_right _ _).trans (le_max_left _ _))
  choose M hM₀ hM using hBound
  obtain ⟨β, hβ, hβb⟩ : ∃ β : ℝ, 0 ≤ β ∧ ∀ X Y : 𝔤, ‖S.bracket X Y‖ ≤ β * ‖X‖ * ‖Y‖ :=
    ⟨‖S.bracket.toContinuousBilinearMap‖,
      ContinuousLinearMap.opNorm_nonneg S.bracket.toContinuousBilinearMap,
      norm_bracket_le_referenceDefect S⟩
  refine ⟨∑ j : Fin 2, (β * M j + M j),
    Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg hβ (hM₀ j)) (hM₀ j), ?_⟩
  intro A hA x
  rw [S.relativeReferenceDefect_eq h hh A hA x]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hAx : 0 ≤ ‖A x‖ := norm_nonneg _
  have hAd : ‖S.matrixAdjointOperator (h x) (A x j)‖ ≤ ‖A x‖ := by
    rw [S.norm_matrixAdjointOperator_apply]
    exact PiLp.norm_apply_le (A x) j
  have hbr : ‖S.bracket (S.gaugeRightMaurerCartan h j x)
      (S.matrixAdjointOperator (h x) (A x j))‖ ≤ β * M j * ‖A x‖ :=
    (hβb _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hM j x).1 hβ) hAd
      (norm_nonneg _) (mul_nonneg hβ (hM₀ j)))
  have h₁ : 0 ≤ β * M j := mul_nonneg hβ (hM₀ j)
  have h₂ : 0 ≤ M j * ‖A x‖ := mul_nonneg (hM₀ j) hAx
  calc
    _ ≤ ‖S.bracket (S.gaugeRightMaurerCartan h j x) (S.matrixAdjointOperator (h x) (A x j))‖ +
          ‖torusPartial j (S.gaugeRightMaurerCartan h j) x‖ := norm_sub_le _ _
    _ ≤ β * M j * ‖A x‖ + M j := add_le_add hbr (hM j x).2
    _ = (β * M j + M j) * (1 + ‖A x‖) - (β * M j + M j * ‖A x‖) := by ring
    _ ≤ (β * M j + M j) * (1 + ‖A x‖) := sub_le_self _ (add_nonneg h₁ h₂)

/-- Internal time-weighted form: a `t^(κ/2)` bound on the connection gives one on
the reference defect, with the same constant, on `(0, T]` with `T ≤ 1`. -/
theorem exists_timeWeighted_relativeReferenceDefect_le (h : Torus2 → S.G)
    (hh : IsSmoothGauge S h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ T K : ℝ} {U : ℝ → Torus2 → OneFormVal 𝔤}, 0 ≤ κ → T ≤ 1 →
      (∀ t ∈ Ioc 0 T, Differentiable ℝ (U t ∘ torusProj)) →
      (∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖U t x‖ ≤ K) →
      ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖S.relativeReferenceDefect h (U t) x‖ ≤ C * (1 + K) := by
  obtain ⟨C, hC, hδ⟩ := S.exists_norm_relativeReferenceDefect_le h hh
  refine ⟨C, hC, ?_⟩
  intro κ T K U hκ hT₁ hU hUb t ht x
  have hp0 : 0 ≤ t ^ (κ / 2) := Real.rpow_nonneg ht.1.le _
  have hp1 : t ^ (κ / 2) ≤ 1 := Real.rpow_le_one ht.1.le (ht.2.trans hT₁) (by linarith)
  calc
    t ^ (κ / 2) * ‖S.relativeReferenceDefect h (U t) x‖
        ≤ t ^ (κ / 2) * (C * (1 + ‖U t x‖)) :=
      mul_le_mul_of_nonneg_left (hδ (U t) (hU t ht) x) hp0
    _ = C * (t ^ (κ / 2) + t ^ (κ / 2) * ‖U t x‖) := by ring
    _ ≤ C * (1 + K) := mul_le_mul_of_nonneg_left (add_le_add hp1 (hUb t ht x)) hC

end YMHSetting

end YangMillsGlobal



end
