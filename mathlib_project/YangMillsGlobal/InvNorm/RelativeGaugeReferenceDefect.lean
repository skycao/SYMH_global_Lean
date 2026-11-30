/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import YangMillsGlobal.Gauge.MatrixGaugeAction
import YangMillsGlobal.Gauge.MatrixRepresentation
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Abel

/-! # The reference defect of the actual relative gauge

For a smooth reference gauge `h` and a connection `A`, the defect
`div(h·A) − Ad_h div A` contains no derivative of `A`: it equals
`Σⱼ ([Xⱼ, Ad_h Aⱼ] − ∂ⱼXⱼ)` with `X = gaugeRightMaurerCartan h`, and so it is
bounded by `C (1 + ‖A‖)` pointwise, with `C` depending only on `h`. -/

public section

open Filter Set
open scoped ContDiff ENNReal NNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance relativeReferenceDefectMatrixTopology {n : ℕ} :
    TopologicalSpace (GaugeMatrixSpace n) :=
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
    obtain ⟨M₁, hM₁⟩ := (isCompact_univ : IsCompact (univ : Set
      Torus2)).exists_bound_of_continuousOn
      (hX j).continuousOn
    obtain ⟨M₂, hM₂⟩ := (isCompact_univ : IsCompact (univ : Set
      Torus2)).exists_bound_of_continuousOn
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

theorem norm_adjointOneForm (k : S.G) (A : OneFormVal 𝔤) :
    ‖(WithLp.toLp 2 fun j => S.matrixAdjointOperator k (A j) : OneFormVal 𝔤)‖ = ‖A‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [S.norm_matrixAdjointOperator_apply]

/-- The Maurer–Cartan one-form of `h`. -/
@[expose] noncomputable def maurerCartanOneForm (h : Torus2 → S.G) (x : Torus2) : OneFormVal 𝔤 :=
  WithLp.toLp 2 fun j => S.gaugeRightMaurerCartan h j x

theorem matrixGaugeActionConn_eq_sub (h : Torus2 → S.G) (A : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    S.matrixGaugeActionConn h A x =
      (WithLp.toLp 2 fun j => S.matrixAdjointOperator (h x) (A x j) : OneFormVal 𝔤)
        - S.maurerCartanOneForm h x := by
  apply PiLp.ext; intro j; rfl

theorem exists_norm_maurerCartanOneForm_le (h : Torus2 → S.G) (hh : IsSmoothGauge S h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖S.maurerCartanOneForm h x‖ ≤ C := by
  have hc : Continuous (S.maurerCartanOneForm h) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp (continuous_pi fun j => ?_)
    exact continuous_of_continuous_comp_torusProj
      (S.contDiff_one_gaugeRightMaurerCartan_comp h hh j).continuous
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ : Set
    Torus2)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun x => (hM x (Set.mem_univ x)).trans (le_max_left _ _)⟩

/-- Complementary profile, pointwise: `‖β x‖ ≤ C + ‖A x‖`, `C` depending only on `h`. -/
theorem exists_norm_matrixGaugeActionConn_le (h : Torus2 → S.G) (hh : IsSmoothGauge S h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Torus2 → OneFormVal 𝔤) x,
      ‖S.matrixGaugeActionConn h A x‖ ≤ C + ‖A x‖ := by
  obtain ⟨C, hC, hX⟩ := S.exists_norm_maurerCartanOneForm_le h hh
  refine ⟨C, hC, fun A x => ?_⟩
  rw [S.matrixGaugeActionConn_eq_sub]
  calc _ ≤ ‖(WithLp.toLp 2 fun j => S.matrixAdjointOperator (h x) (A x j) : OneFormVal 𝔤)‖
          + ‖S.maurerCartanOneForm h x‖ := norm_sub_le _ _
    _ ≤ ‖A x‖ + C := by rw [S.norm_adjointOneForm]; exact add_le_add le_rfl (hX x)
    _ = C + ‖A x‖ := add_comm _ _

/-- Time-weighted form, same shape as `exists_timeWeighted_relativeReferenceDefect_le`. -/
theorem exists_timeWeighted_matrixGaugeActionConn_le (h : Torus2 → S.G) (hh : IsSmoothGauge S h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ T K : ℝ} {U : ℝ → Torus2 → OneFormVal 𝔤}, 0 ≤ κ → T ≤ 1 →
      (∀ t ∈ Set.Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖U t x‖ ≤ K) →
      ∀ t ∈ Set.Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖S.matrixGaugeActionConn h (U t) x‖ ≤ C + K := by
  obtain ⟨C, hC, hβ⟩ := S.exists_norm_matrixGaugeActionConn_le h hh
  refine ⟨C, hC, fun {κ T K U} hκ hT hUb t ht x => ?_⟩
  have hp0 : 0 ≤ t ^ (κ / 2) := Real.rpow_nonneg ht.1.le _
  have hp1 : t ^ (κ / 2) ≤ 1 := Real.rpow_le_one ht.1.le (ht.2.trans hT) (by linarith)
  calc _ ≤ t ^ (κ / 2) * (C + ‖U t x‖) := mul_le_mul_of_nonneg_left (hβ _ x) hp0
    _ = C * t ^ (κ / 2) + t ^ (κ / 2) * ‖U t x‖ := by ring
    _ ≤ C + K := add_le_add (by nlinarith) (hUb t ht x)

theorem continuous_matrixAdjointOperator_of_isSmoothGauge (h : Torus2 → S.G)
    (hh : IsSmoothGauge S h) : Continuous fun x => S.matrixAdjointOperator (h x) := by
  have hM : Continuous (gaugeMatrix S h) :=
    continuous_of_continuous_comp_torusProj hh.continuous
  obtain ⟨C, -, hC⟩ := S.exists_lipschitz_matrixAdjointOperator
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun y => hC (h y) (h x)) ?_)
  have hcont : Continuous fun y => C * ‖gaugeMatrix S h y - gaugeMatrix S h x‖ :=
    continuous_const.mul ((hM.sub continuous_const).norm)
  simpa [gaugeMatrix, YMHSetting.matrixOf] using hcont.tendsto x

/-- The affine action of a smooth reference gauge on a continuous connection. -/
noncomputable def matrixGaugeActionConnCM (h : Torus2 → S.G) (hh : IsSmoothGauge S h)
    (A : C(Torus2, OneFormVal 𝔤)) : C(Torus2, OneFormVal 𝔤) := by
  refine ⟨S.matrixGaugeActionConn h A, ?_⟩
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp
  refine continuous_pi fun j => ?_
  have hj : Continuous fun x => A x j :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp A.continuous
  exact ((S.continuous_matrixAdjointOperator_of_isSmoothGauge h hh).clm_apply hj).sub
    (continuous_of_continuous_comp_torusProj
      (S.contDiff_one_gaugeRightMaurerCartan_comp h hh j).continuous)

/-- Pointwise difference: `β(A) − β(B) = Ad_h (A − B)` (the Maurer–Cartan term cancels). -/
theorem matrixGaugeActionConn_sub (h : Torus2 → S.G) (A B : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    S.matrixGaugeActionConn h A x - S.matrixGaugeActionConn h B x =
      (WithLp.toLp 2 fun j => S.matrixAdjointOperator (h x) ((A x - B x) j) : OneFormVal 𝔤) := by
  apply PiLp.ext; intro j
  simp [matrixGaugeActionConn, map_sub]   -- expect to adjust

theorem lipschitzWith_matrixGaugeActionConnCM (h : Torus2 → S.G) (hh : IsSmoothGauge S h) :
    LipschitzWith 1 (S.matrixGaugeActionConnCM h hh) := by
  refine LipschitzWith.of_dist_le_mul fun A B => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => ?_
  change ‖S.matrixGaugeActionConn h A x - S.matrixGaugeActionConn h B x‖ ≤ _
  rw [S.matrixGaugeActionConn_sub, S.norm_adjointOneForm]
  exact (A - B).norm_coe_le_norm x

theorem continuousOn_matrixGaugeActionConnCM (h : Torus2 → S.G) (hh : IsSmoothGauge S h)
    {U : ℝ → C(Torus2, OneFormVal 𝔤)} {s : Set ℝ} (hU : ContinuousOn U s) :
    ContinuousOn (fun t => S.matrixGaugeActionConnCM h hh (U t)) s :=
  (S.lipschitzWith_matrixGaugeActionConnCM h hh).continuous.comp_continuousOn hU

private noncomputable abbrev referenceDefectValue (h : Torus2 → S.G)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) : 𝔤 :=
  ∑ j : Fin 2, (S.bracket (S.gaugeRightMaurerCartan h j x)
      (S.matrixAdjointOperator (h x) (A x j)) -
    torusPartial j (S.gaugeRightMaurerCartan h j) x)

/-- The continuous affine expression for the smooth reference divergence defect. -/
noncomputable def relativeReferenceDefectCM (h : Torus2 → S.G) (hh : IsSmoothGauge S h)
    (A : C(Torus2, OneFormVal 𝔤)) : C(Torus2, 𝔤) := by
  refine ⟨S.referenceDefectValue h A, ?_⟩
  apply continuous_finsetSum _
  intro j _
  have hX := S.contDiff_one_gaugeRightMaurerCartan_comp h hh j
  have hXc := continuous_of_continuous_comp_torusProj hX.continuous
  have hA : Continuous fun x => A x j :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp A.continuous
  exact ((S.bracket.toContinuousBilinearMap.continuous.comp hXc).clm_apply
    ((S.continuous_matrixAdjointOperator_of_isSmoothGauge h hh).clm_apply hA)).sub
      (continuous_torusPartial hX j)

theorem relativeReferenceDefectCM_apply (h : Torus2 → S.G) (hh : IsSmoothGauge S h)
    (A : C(Torus2, OneFormVal 𝔤)) (hA : Differentiable ℝ (⇑A ∘ torusProj)) (x : Torus2) :
    S.relativeReferenceDefectCM h hh A x = S.relativeReferenceDefect h A x :=
  (S.relativeReferenceDefect_eq h hh A hA x).symm

theorem exists_lipschitzWith_relativeReferenceDefectCM
    (h : Torus2 → S.G) (hh : IsSmoothGauge S h) :
    ∃ L : ℝ≥0, LipschitzWith L (S.relativeReferenceDefectCM h hh) := by
  have hBound (j : Fin 2) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖S.gaugeRightMaurerCartan h j x‖ ≤ M := by
    have hX := continuous_of_continuous_comp_torusProj
      (S.contDiff_one_gaugeRightMaurerCartan_comp h hh j).continuous
    obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (univ : Set Torus2)).exists_bound_of_continuousOn
      hX.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x => (hM x (mem_univ x)).trans (le_max_left _ _)⟩
  choose M hM₀ hM using hBound
  let L : ℝ≥0 := ⟨‖S.bracket.toContinuousBilinearMap‖ * ∑ j : Fin 2, M j,
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
      (Finset.sum_nonneg fun j _ => hM₀ j)⟩
  refine ⟨L, LipschitzWith.of_dist_le_mul fun A A' => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (ContinuousMap.norm_le _ (mul_nonneg L.coe_nonneg (norm_nonneg _))).2 fun x => ?_
  change ‖S.referenceDefectValue h A x - S.referenceDefectValue h A' x‖ ≤ (L : ℝ) * ‖A - A'‖
  have hterm (j : Fin 2) :
      (S.bracket (S.gaugeRightMaurerCartan h j x) (S.matrixAdjointOperator (h x) (A x j)) -
          torusPartial j (S.gaugeRightMaurerCartan h j) x) -
        (S.bracket (S.gaugeRightMaurerCartan h j x) (S.matrixAdjointOperator (h x) (A' x j)) -
          torusPartial j (S.gaugeRightMaurerCartan h j) x) =
      S.bracket (S.gaugeRightMaurerCartan h j x)
        (S.matrixAdjointOperator (h x) ((A x - A' x) j)) := by
    simp only [PiLp.sub_apply, map_sub]
    abel
  dsimp only [referenceDefectValue]
  rw [← Finset.sum_sub_distrib]
  simp_rw [hterm]
  refine (norm_sum_le _ _).trans ?_
  change _ ≤ (‖S.bracket.toContinuousBilinearMap‖ * ∑ j : Fin 2, M j) * ‖A - A'‖
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hAd : ‖S.matrixAdjointOperator (h x) ((A x - A' x) j)‖ ≤ ‖A - A'‖ := by
    rw [S.norm_matrixAdjointOperator_apply]
    exact (PiLp.norm_apply_le (A x - A' x) j).trans ((A - A').norm_coe_le_norm x)
  have hBracket := ContinuousLinearMap.opNorm_nonneg S.bracket.toContinuousBilinearMap
  exact (norm_bracket_le_referenceDefect S _ _).trans <|
    mul_le_mul (mul_le_mul_of_nonneg_left (hM j x) hBracket) hAd (norm_nonneg _)
      (mul_nonneg hBracket (hM₀ j))

theorem continuousOn_relativeReferenceDefectCM (h : Torus2 → S.G) (hh : IsSmoothGauge S h)
    {U : ℝ → C(Torus2, OneFormVal 𝔤)} {s : Set ℝ} (hU : ContinuousOn U s) :
    ContinuousOn (fun t => S.relativeReferenceDefectCM h hh (U t)) s := by
  obtain ⟨_, hLip⟩ := S.exists_lipschitzWith_relativeReferenceDefectCM h hh
  exact hLip.continuous.comp_continuousOn hU

theorem matrixGaugeActionConnCM_apply (h : Torus2 → S.G) (hh : IsSmoothGauge S h)
    (A : C(Torus2, OneFormVal 𝔤)) (x : Torus2) :
    S.matrixGaugeActionConnCM h hh A x = S.matrixGaugeActionConn h A x := by
  unfold matrixGaugeActionConnCM
  rfl

end YMHSetting

end YangMillsGlobal



end
