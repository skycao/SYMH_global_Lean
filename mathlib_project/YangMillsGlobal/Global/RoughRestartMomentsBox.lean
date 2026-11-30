/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.RoughRestartMoments

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Distributions.Gaussian.Real
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Noise.StoppedWiener
import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
import YangMillsGlobal.Stochastic.CylindricalLollipopJointMoments
import YangMillsGlobal.Stochastic.CylindricalLollipopWeightedSup
import YangMillsGlobal.Stochastic.CylindricalLollipopPairingContinuity
import YangMillsGlobal.Stochastic.CylindricalKernelDyadicSmoothing
import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopBoxMoments
import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.MixedDerivativeBounds
import YangMillsGlobal.Heat.MixedFirstKernelGradients
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.RayTransport
import YangMillsGlobal.Heat.RayTransportSpatialIncrement
import YangMillsGlobal.Heat.TransportInverse
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Stochastic.CylindricalHiggsCutoffLimitIdentification
import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopPairingContinuity
import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopRows
import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopSpatialGradient
import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopSpatialIncrements
import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopTerminalVariation
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.CylindricalKernelGaussianBounds
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopRows
import YangMillsGlobal.Stochastic.CylindricalKernelRectangleChaining
import YangMillsGlobal.Stochastic.CylindricalLollipopSpatialIncrements
import YangMillsGlobal.Stochastic.CylindricalLollipopTerminalVariation
import YangMillsGlobal.Stochastic.CylindricalTestedKernelRows
import YangMillsGlobal.Stochastic.RefinedExpectations

/-! # Uniform box moments for the ordinary rough restart -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

section RowLaw

variable {E Ω Ω' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {𝓕 : Filtration ℝ≥0 mΩ} {𝓕' : Filtration ℝ≥0 mΩ'}
  {W : Ω → ℝ → TestDual E} {W' : Ω' → ℝ → TestDual E}

/-- Internal (#100; H6). Finite collections of tested integrals have the same joint
law for every cylindrical Wiener process, including degenerate covariance. -/
private theorem roughRestart_map_finiteRows_internal (hW : IsCylindricalWiener 𝓕 P W)
    (hW' : IsCylindricalWiener 𝓕' P' W') {ι : Type*} [Finite ι]
    (f : ι → cylindricalIntervalClosure E) :
    P.map (fun ω i => hW.cylindricalIntegration (f i) ω) =
      P'.map (fun ω i => hW'.cylindricalIntegration (f i) ω) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let X (ω : Ω) (i : ι) := hW.cylindricalIntegration (f i) ω
  let X' (ω : Ω') (i : ι) := hW'.cylindricalIntegration (f i) ω
  let e := MeasurableEquiv.toLp 2 (ι → ℝ)
  have hm : Measurable X := Measurable.of_eval fun i => (Lp.stronglyMeasurable _).measurable
  have hm' : Measurable X' := Measurable.of_eval fun i => (Lp.stronglyMeasurable _).measurable
  change P.map X = P'.map X'
  apply e.measurableEmbedding.map_injective
  rw [Measure.map_map e.measurable hm, Measure.map_map e.measurable hm']
  let Z := e ∘ X
  let Z' := e ∘ X'
  have hz : Measurable Z := e.measurable.comp hm
  have hz' : Measurable Z' := e.measurable.comp hm'
  let : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (P'.map Z') :=
    (Measure.isProbabilityMeasure_map_iff hz'.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFun
  funext t
  let f₀ := ∑ i, t i • f i
  have hLin : (fun a => inner ℝ (Z a) t) =ᵐ[P] hW.cylindricalIntegration f₀ := by
    dsimp only [f₀]
    rw [map_sum]
    simp only [map_smul]
    filter_upwards
      [Lp.coeFn_fun_finsetSum Finset.univ (fun i => t i • hW.cylindricalIntegration (f i)),
      ae_all_iff.2 (fun i => Lp.coeFn_smul (t i) (hW.cylindricalIntegration (f i)))] with a hs ht
    rw [hs, PiLp.inner_apply]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [ht i, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      simp only [Z, X, e, Function.comp_apply, MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp])
  have hLin' : (fun a => inner ℝ (Z' a) t) =ᵐ[P'] hW'.cylindricalIntegration f₀ := by
    dsimp only [f₀]
    rw [map_sum]
    simp only [map_smul]
    filter_upwards
      [Lp.coeFn_fun_finsetSum Finset.univ (fun i => t i • hW'.cylindricalIntegration (f i)),
      ae_all_iff.2 (fun i => Lp.coeFn_smul (t i) (hW'.cylindricalIntegration (f i)))] with a hs ht
    rw [hs, PiLp.inner_apply]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [ht i, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      simp only [Z', X', e, Function.comp_apply, MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp])
  change charFun (P.map Z) t = charFun (P'.map Z') t
  rw [charFun_map_eq_charFun_map_inner_one hz.aemeasurable,
    charFun_map_eq_charFun_map_inner_one hz'.aemeasurable,
    Measure.map_congr hLin, Measure.map_congr hLin',
    (hW.hasLaw_cylindricalIntegration f₀).map_eq, (hW'.hasLaw_cylindricalIntegration f₀).map_eq]

/-- Internal (#100; H6). The entire family of scalar integrals has a law fixed
by its deterministic rows, by equality of all finite restrictions. -/
theorem IsCylindricalWiener.map_rough_restart_rows_eq_internal
    (hW : IsCylindricalWiener 𝓕 P W) (hW' : IsCylindricalWiener 𝓕' P' W')
    {ι : Type*} (f : ι → cylindricalIntervalClosure E) :
    P.map (fun ω i => hW.cylindricalIntegration (f i) ω) =
      P'.map (fun ω i => hW'.cylindricalIntegration (f i) ω) := by
  have hm : Measurable (fun ω i => hW.cylindricalIntegration (f i) ω) :=
    Measurable.of_eval fun i => (Lp.stronglyMeasurable _).measurable
  have hm' : Measurable (fun ω i => hW'.cylindricalIntegration (f i) ω) :=
    Measurable.of_eval fun i => (Lp.stronglyMeasurable _).measurable
  let : IsProbabilityMeasure (P.map (fun ω i => hW.cylindricalIntegration (f i) ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  apply measure_eq_of_map_finset_restrict
  intro T
  rw [Measure.map_map (Finset.measurable_restrict T) hm,
    Measure.map_map (Finset.measurable_restrict T) hm']
  exact roughRestart_map_finiteRows_internal hW hW' (fun i : T => f i)

/-- Internal (#100; H6). The supremum moment of the norm on a box is a function
of the law of the deterministic integrals at its countable dense set. -/
private theorem roughRestart_eLpNorm_sup_eq_of_rows_internal
    (hW : IsCylindricalWiener 𝓕 P W) (hW' : IsCylindricalWiener 𝓕' P' W')
    {Q : Type*} [TopologicalSpace Q] [SecondCountableTopology Q]
    (F : Q → Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E)
    {X : Q → Ω → ℝ≥0∞} {X' : Q → Ω' → ℝ≥0∞}
    (hc : ∀ᵐ ω ∂P, Continuous (fun a => X a ω))
    (hc' : ∀ᵐ ω ∂P', Continuous (fun a => X' a ω))
    (hx : ∀ a, X a =ᵐ[P] fun ω => ‖hW.cylindricalVectorIntegral (F a) ω‖ₑ)
    (hx' : ∀ a, X' a =ᵐ[P'] fun ω => ‖hW'.cylindricalVectorIntegral (F a) ω‖ₑ)
    (p : ℝ≥0∞) : AEMeasurable (fun ω => ⨆ a, X a ω) P ∧
      AEMeasurable (fun ω => ⨆ a, X' a ω) P' ∧
      eLpNorm (fun ω => ⨆ a, X a ω) p P = eLpNorm (fun ω => ⨆ a, X' a ω) p P' := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Q
  have : Countable D := hDc.to_subtype
  let ι := D × Fin (Module.finrank ℝ E)
  let f (i : ι) := F i.1 i.2
  let g (v : ι → ℝ) : ℝ≥0∞ :=
    ⨆ a : D, ‖∑ j, v (a, j) • stdOrthonormalBasis ℝ E j‖ₑ
  have hg : Measurable g := Measurable.iSup fun a =>
    (Finset.measurable_fun_sum _ fun j _ =>
      (measurable_pi_apply (a, j)).smul_const (stdOrthonormalBasis ℝ E j)).enorm
  have hSup (V : Q → ℝ≥0∞) (hV : Continuous V) : (⨆ a, V a) = ⨆ a : D, V a := by
    apply le_antisymm _ (iSup_le fun a : D => le_iSup V a.1)
    have hClosed : IsClosed {a | V a ≤ ⨆ d : D, V d} := isClosed_le hV continuous_const
    have hsub : D ⊆ {a | V a ≤ ⨆ d : D, V d} := fun a ha =>
      le_iSup (fun d : D => V d) ⟨a, ha⟩
    have hAll := closure_minimal hsub hClosed
    rw [hDd.closure_eq] at hAll
    exact iSup_le fun a => hAll (mem_univ a)
  let I (ω : Ω) (i : ι) := hW.cylindricalIntegration (f i) ω
  let I' (ω : Ω') (i : ι) := hW'.cylindricalIntegration (f i) ω
  have hI : Measurable I := Measurable.of_eval fun i => (Lp.stronglyMeasurable _).measurable
  have hI' : Measurable I' := Measurable.of_eval fun i => (Lp.stronglyMeasurable _).measurable
  have hLeft : (fun ω => ⨆ a, X a ω) =ᵐ[P] g ∘ I := by
    filter_upwards [hc, ae_all_iff.2 (fun a : D => hx a)] with ω hω hPts
    rw [hSup _ hω]
    exact iSup_congr fun a => hPts a
  have hRight : (fun ω => ⨆ a, X' a ω) =ᵐ[P'] g ∘ I' := by
    filter_upwards [hc', ae_all_iff.2 (fun a : D => hx' a)] with ω hω hPts
    rw [hSup _ hω]
    exact iSup_congr fun a => hPts a
  refine ⟨(hg.comp hI).aemeasurable.congr hLeft.symm,
    (hg.comp hI').aemeasurable.congr hRight.symm, ?_⟩
  rw [eLpNorm_congr_ae hLeft, eLpNorm_congr_ae hRight,
    ← eLpNorm_map_measure hg.aestronglyMeasurable hI.aemeasurable,
    ← eLpNorm_map_measure hg.aestronglyMeasurable hI'.aemeasurable]
  exact congrArg (fun μ : Measure (ι → ℝ) => eLpNorm g p μ)
    (hW.map_rough_restart_rows_eq_internal hW' f)

end RowLaw

section Higgs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#100; H6). The outgoing Higgs row has logarithmic mass on its source window. -/
private theorem roughRestart_norm_sq_higgsRow_le_log_internal
    {C : ℝ} (hC : 0 ≤ C)
    (hDiag : ∀ r : ℝ, 0 < r → r ≤ 2 → torusHeatKernel (2 * r) 0 ≤ C / r)
    (S : YMHSetting n 𝔤 V) {T a b τ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbτ : b < τ) (hτT : τ ≤ T) (hτ₂ : τ ≤ 2)
    (x : Torus2) (j : Fin (Module.finrank ℝ V)) {F : cylindricalIntervalClosure V}
    (hF : (F : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (fun s y => K s y τ x) j a b) :
    ‖F‖ ^ 2 ≤ C * Real.log ((τ - a) / (τ - b)) := by
  have hInt (s : ℝ) (hs : s ∈ Ioc a b) :
      Integrable (fun y : Torus2 => ‖K s y τ x‖ ^ 2) := by
    have hm := Proofs.memLp_fundamentalSol_row (show IsFundamentalSolOn _ T K from hK)
      (ha.trans_lt hs.1) (hs.2.trans_lt hbτ) hτT x
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hBslice (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) T) : ContDiff ℝ 1 (B r ∘ torusProj) := by
    have hh : ContDiff ℝ 1 (fun x : Fin 2 → ℝ => (r, x)) := contDiff_const.prodMk contDiff_id
    exact contDiffOn_univ.mp ((hB.1.of_le (by simp)).comp hh.contDiffOn
      (fun _ _ => ⟨hr, mem_univ _⟩))
  have hMass (s : ℝ) (hs : s ∈ Ioc a b) :
      (∫ y : Torus2, ‖K s y τ x‖ ^ 2) ≤ C * (τ - s)⁻¹ := by
    have hs₀ : 0 < s := ha.trans_lt hs.1
    have hsτ : s < τ := hs.2.trans_lt hbτ
    have hδ : 0 < τ - s := sub_pos.2 hsτ
    have hHeat : Continuous (fun y : Torus2 => torusHeatKernel (τ - s) (x - y) ^ 2) :=
      ((continuous_torusHeatKernel hδ).comp (continuous_const.sub continuous_id)).pow 2
    calc
      _ ≤ ∫ y, torusHeatKernel (τ - s) (x - y) ^ 2 := by
        refine integral_mono (hInt s hs)
          (hHeat.integrable_of_hasCompactSupport (.of_compactSpace _)) fun y => ?_
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        exact Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew
          _ S.inner_rhoStar_left hK hs₀ hsτ hτT
          (fun r hr => hBslice r ⟨hs₀.trans hr.1, hr.2.le.trans hτT⟩) y x
      _ = _ := Proofs.integral_torusHeatKernel_sub_sq hδ x
      _ ≤ C / (τ - s) := hDiag _ hδ ((sub_le_self _ hs₀.le).trans hτ₂)
      _ = _ := div_eq_mul_inv _ _
  have hLog : 0 ≤ Real.log ((τ - a) / (τ - b)) :=
    Real.log_nonneg ((one_le_div (sub_pos.2 hbτ)).2 (sub_le_sub_left hab τ))
  exact norm_sq_lagBandClosure_le_of_lintegral hF (mul_nonneg hC hLog)
    (lintegral_enorm_sq_cylindricalKernelRowOn_le_log
      (fun s y => K s y τ x) j hab hbτ hC hInt hMass)

/-- Internal (#100; H6). Bound the sum of finitely many coordinate estimates by the rank. -/
private theorem roughRestart_sum_fin_le_card_mul_internal {d : ℕ} {f : Fin d → ℝ} {M : ℝ}
    (hf : ∀ j, f j ≤ M) : (∑ j, f j) ≤ (d : ℝ) * M := by
  exact (Finset.sum_le_sum fun j _ => hf j).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- Internal (#100; H6). Choose the Higgs pointwise moment coefficient before the Wiener space. -/
private theorem roughRestart_exists_higgs_point_moment_internal :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)},
      ∀ (S : YMHSetting n 𝔤 V) {T b τ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Ioc 0 T) B →
        ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K →
          0 < b → b < τ → τ ≤ T → τ ≤ 2 →
          ∀ (x : Torus2) (hW : IsCylindricalWiener 𝓕 P w) {Ψ : Ω → TestDual V},
          (∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
            (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
              covariantSpatialTestedRow K b ⇑(testComponentEmbedding v φ) ∧
            (fun ω => inner ℝ v (Ψ ω φ)) =ᵐ[P]
              (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) →
          ∀ p : ℝ, 2 ≤ p →
            eLpNorm (fun ω => pairKernel (Ψ ω) (fun y => K b y τ x)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (Real.sqrt ((p + 2) * (Module.finrank ℝ V : ℝ) *
                (C * Real.log (τ / (τ - b))))) := by
  obtain ⟨C, hC, hDiag⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ 𝓕 w S T b τ B hB K hK hb hbτ hτT hτ₂ x hW Ψ hΨ p hp
  obtain ⟨F, hF, hPair⟩ := exists_higgsLollipop_outgoing_sameWiener S hB hK hb hbτ hτT x hW hΨ
  have hSq (j : Fin (Module.finrank ℝ V)) : ‖F j‖ ^ 2 ≤ C * Real.log (τ / (τ - b)) := by
    simpa only [sub_zero] using
      roughRestart_norm_sq_higgsRow_le_log_internal hC.le hDiag S hB hK
        le_rfl hb.le hbτ hτT hτ₂ x j (hF j)
  have hTrace : (∑ j, ‖F j - 0‖ ^ 2) ≤ (Module.finrank ℝ V : ℝ) * (C * Real.log (τ / (τ - b))) := by
    simpa only [sub_zero] using roughRestart_sum_fin_le_card_mul_internal hSq
  have hZero : (fun ω => hW.noiseHiggs.cylindricalVectorIntegral F ω -
      hW.noiseHiggs.cylindricalVectorIntegral (fun _ => 0) ω) =ᵐ[P]
        hW.noiseHiggs.cylindricalVectorIntegral F := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω
    have h₀ : hW.noiseHiggs.cylindricalVectorIntegral (fun _ => 0) ω = 0 := by
      simp only [IsCylindricalWiener.cylindricalVectorIntegral, map_zero, hω, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero]
    rw [h₀, sub_zero]
  rw [eLpNorm_congr_ae (hPair.trans hZero.symm)]
  refine (hW.noiseHiggs.eLpNorm_sub_cylindricalVectorIntegral_le_trace_add_two F _ hp).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hTrace (by linarith only [hp])

/-- Internal (#100; H6). Choose the common-terminal Higgs increment coefficient before
the Wiener space. -/
private theorem roughRestart_exists_higgs_same_terminal_internal :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)},
      ∀ (S : YMHSetting n 𝔤 V) {T b₁ b₂ τ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Ioc 0 T) B →
        ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K →
          0 < b₁ → b₁ ≤ b₂ → b₂ < τ → τ ≤ T → τ ≤ 2 →
          ∀ (x : Torus2) (hW : IsCylindricalWiener 𝓕 P w) {Ψ : ℝ → Ω → TestDual V},
          (∀ b ∈ ({b₁, b₂} : Set ℝ), ∀ (φ : testFunctions) (v : V),
            ∃ J : cylindricalIntervalClosure V,
              (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
                covariantSpatialTestedRow K b ⇑(testComponentEmbedding v φ) ∧
              (fun ω => inner ℝ v (Ψ b ω φ)) =ᵐ[P]
                (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) →
          ∀ p : ℝ, 2 ≤ p →
            eLpNorm (fun ω => pairKernel (Ψ b₂ ω) (fun y => K b₂ y τ x) -
              pairKernel (Ψ b₁ ω) (fun y => K b₁ y τ x)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (Real.sqrt ((p + 2) * (Module.finrank ℝ V : ℝ) *
                (C * ((b₂ - b₁) / (τ - b₂))))) := by
  obtain ⟨C, hC, hDiag⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ 𝓕 w S T b₁ b₂ τ B hB K hK hb₁ hb₁₂ hb₂τ hτT hτ₂ x hW Ψ hΨ p hp
  obtain ⟨F₁, hF₁, hPair₁⟩ := exists_higgsLollipop_outgoing_sameWiener
    S hB hK hb₁ (hb₁₂.trans_lt hb₂τ) hτT x hW (hΨ b₁ (by simp))
  obtain ⟨F₂, hF₂, hPair₂⟩ := exists_higgsLollipop_outgoing_sameWiener
    S hB hK (hb₁.trans_le hb₁₂) hb₂τ hτT x hW (hΨ b₂ (by simp))
  have hSq (j : Fin (Module.finrank ℝ V)) :
      ‖F₂ j - F₁ j‖ ^ 2 ≤ C * ((b₂ - b₁) / (τ - b₂)) := by
    have hRow : ((F₂ j - F₁ j : cylindricalIntervalClosure V) :
          Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun s y => K s y τ x) j b₁ b₂ := by
      rw [Submodule.coe_sub]
      exact ae_sub_cylindricalKernelRowOn_of_le _ j hb₁.le hb₁₂ _ _ (hF₂ j) (hF₁ j)
    exact (roughRestart_norm_sq_higgsRow_le_log_internal hC.le hDiag S hB hK
      hb₁.le hb₁₂ hb₂τ hτT hτ₂ x j hRow).trans
      (mul_le_mul_of_nonneg_left (log_terminalLag_le_length_div hb₁₂ hb₂τ) hC.le)
  calc
    _ = eLpNorm (fun ω => hW.noiseHiggs.cylindricalVectorIntegral F₂ ω -
        hW.noiseHiggs.cylindricalVectorIntegral F₁ ω) (ENNReal.ofReal p) P :=
      eLpNorm_congr_ae (hPair₂.sub hPair₁)
    _ ≤ _ := ?_
  refine (hW.noiseHiggs.eLpNorm_sub_cylindricalVectorIntegral_le_trace_add_two F₂ F₁ hp).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have hp₀ : 0 ≤ p + 2 := by linarith only [hp]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (roughRestart_sum_fin_le_card_mul_internal hSq) hp₀

/-- Internal (#100; H6). Choose the Higgs spatial increment coefficient before the Wiener space. -/
private theorem roughRestart_exists_higgs_spatial_increment_internal (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)},
      ∀ {C₀ U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 ≤ C₀ → ∀ (hB : IsYMFlowOn S (Ioc 0 U) B),
      ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) U B K →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {t a : ℝ} (ht : 0 < t) (hta : t < a) (ha : a ≤ U), a ≤ 2 →
        ∀ (x δ : Fin 2 → ℝ) (hW : IsCylindricalWiener 𝓕 P w) {Ψ : Ω → TestDual V},
        (∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
          (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            covariantSpatialTestedRow K t ⇑(testComponentEmbedding v φ) ∧
          (fun ω => inner ℝ v (Ψ ω φ)) =ᵐ[P]
            (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) →
        ∀ p : ℝ, 2 ≤ p →
          let hSlice : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
              (Icc a a ×ˢ univ) := hB.1.continuousOn.mono (prod_mono
                (fun _ hz => ⟨(ht.trans hta).trans_le hz.1, hz.2.trans ha⟩) Subset.rfl)
          let L := transportAlongRay ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
            S.inner_rhoStar_left hSlice x 0 δ 1
          let X (ω : Ω) := pairKernel (Ψ ω) (fun y => K t y a (torusProj (x + δ)))
          let Y (ω : Ω) := pairKernel (Ψ ω) (fun y => K t y a (torusProj x))
          let D := ENNReal.ofReal (Real.sqrt ((p + 2) * ((Module.finrank ℝ V : ℝ) *
            ((C * M.toReal * (δ 0 ^ 2 + δ 1 ^ 2)) * (a - t)⁻¹))))
          eLpNorm (fun ω => X ω - L (Y ω)) (ENNReal.ofReal p) P ≤ D ∧
            eLpNorm (fun ω => ‖X ω‖ - ‖Y ω‖) (ENNReal.ofReal p) P ≤ D := by
  obtain ⟨C, hC, hSpatial⟩ := exists_integral_norm_sq_higgsLollipop_spatialIncrement_le S
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ 𝓕 w C₀ U B hC₀ hB K hK M hM t a ht hta ha ha₂ x δ hW Ψ hΨ p hp hSlice L X Y D
  obtain ⟨F, hF, hPairF⟩ := exists_higgsLollipop_outgoing_sameWiener
    S hB hK ht hta ha (torusProj (x + δ)) hW hΨ
  obtain ⟨G, hG, hPairG⟩ := exists_higgsLollipop_outgoing_sameWiener
    S hB hK ht hta ha (torusProj x) hW hΨ
  let A := C * M.toReal * (δ 0 ^ 2 + δ 1 ^ 2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let Q (u : ℝ) (y : Torus2) := K u y a (torusProj (x + δ)) - L.comp (K u y a (torusProj x))
  have hKi (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) t) : Integrable (fun y => ‖Q u y‖ ^ 2) := by
    have hKernel (z : Torus2) : Continuous (fun y => K u y a z) :=
      continuous_terminalKernel_sourceSlice hK.1 hu.1 (hu.2.trans_lt hta) ha z
    have hCont : Continuous (Q u) := (hKernel _).sub (continuous_const.clm_comp (hKernel _))
    exact (hCont.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hBound (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) t) : (∫ y, ‖Q u y‖ ^ 2) ≤ A * (a - u)⁻¹ ^ 2 := by
    have hLag : a - u ≤ 2 := (sub_le_self a hu.1.le).trans ha₂
    exact (hSpatial hC₀ hB hK hM hu.1 (hu.2.trans_lt hta) ha hLag x δ).trans_eq
      (by dsimp only [A]; ring)
  have hPair : eLpNorm (fun ω => X ω - L (Y ω)) (ENNReal.ofReal p) P ≤ D := by
    have hAE : (fun ω => X ω - L (Y ω)) =ᵐ[P]
        fun ω => hW.noiseHiggs.cylindricalVectorIntegral F ω -
          L (hW.noiseHiggs.cylindricalVectorIntegral G ω) := by
      filter_upwards [hPairF, hPairG] with ω hFω hGω
      change X ω = _ at hFω
      change Y ω = _ at hGω
      rw [hFω, hGω]
    rw [eLpNorm_congr_ae hAE]
    exact hW.noiseHiggs.eLpNorm_sub_transportedVectorIntegral_le_of_slices
      L ht.le hta hA hp hF hG hKi hBound
  refine ⟨hPair, ?_⟩
  have hIso (v : V) : ‖L v‖ = ‖v‖ :=
    norm_transportAlongRay_apply ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      S.inner_rhoStar_left hSlice x δ (show (0 : ℝ) ∈ Icc 0 (a - a) by simp)
      (show (1 : ℝ) ∈ Icc 0 1 by simp) v
  have hX : AEStronglyMeasurable X P :=
    (hW.noiseHiggs.stronglyMeasurable_cylindricalVectorIntegral F).aestronglyMeasurable.congr
      hPairF.symm
  have hY : AEStronglyMeasurable Y P :=
    (hW.noiseHiggs.stronglyMeasurable_cylindricalVectorIntegral G).aestronglyMeasurable.congr
      hPairG.symm
  refine (eLpNorm_mono (g := fun ω => X ω - L (Y ω))
    (hX.norm.sub hY.norm) (fun ω => ?_)).trans hPair
  change ‖‖X ω‖ - ‖Y ω‖‖ ≤ ‖X ω - L (Y ω)‖
  rw [Real.norm_eq_abs, ← hIso (Y ω)]
  exact abs_norm_sub_norm_le _ _

/-- Internal (#100; H6). Choose the Higgs terminal increment coefficient before the Wiener space. -/
private theorem roughRestart_eventually_higgs_fixed_start_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)},
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) U B K →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {t a b : ℝ}, 0 < t → t < a → a ≤ b → b ≤ U → b ≤ 2 →
        b - t ≤ 2 * (a - t) → ∀ (x : Torus2) (hW : IsCylindricalWiener 𝓕 P w)
        {Ψ : Ω → TestDual V},
        (∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
          (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            covariantSpatialTestedRow K t ⇑(testComponentEmbedding v φ) ∧
          (fun ω => inner ℝ v (Ψ ω φ)) =ᵐ[P]
            (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) →
        ∀ p : ℝ, 2 ≤ p →
          eLpNorm (fun ω => pairKernel (Ψ ω) (fun y => K t y b x) -
            pairKernel (Ψ ω) (fun y => K t y a x)) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (Real.sqrt (p + 2) *
              (Real.sqrt ((Module.finrank ℝ V : ℝ) * C) *
                (M.toReal * ((b - a) / (a - t))))) := by
  filter_upwards [eventually_exists_norm_deriv_terminal_isHiggsHeatKernel_le_gaussian S]
    with C₀ h
  obtain ⟨hC₀, c, C, hc, hC, hDeriv⟩ := h
  obtain ⟨Q, hQ, hMass⟩ := exists_integral_norm_sq_le_of_terminalLag_gaussian
    (E := V →L[ℝ] V) (half_pos hc)
  refine ⟨hC₀, Q * C ^ 2 / 2, by positivity, ?_⟩
  intro Ω mΩ P _ 𝓕 w U B hB K hK M hM t a b ht hta hab hbU hb₂ hComp x hW Ψ hΨ p hp
  obtain ⟨F, hF, hPairF⟩ :=
    exists_higgsLollipop_outgoing_sameWiener S hB hK ht (hta.trans_le hab) hbU x hW hΨ
  obtain ⟨G, hG, hPairG⟩ :=
    exists_higgsLollipop_outgoing_sameWiener S hB hK ht hta (hab.trans hbU) x hW hΨ
  let D := Q * (C * M.toReal) ^ 2 * (b - a) ^ 2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hSlice (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) t) :
      (∫ y, ‖K u y b x - K u y a x‖ ^ 2) ≤ D * (a - u)⁻¹ ^ 3 := by
    have hua := hu.2.trans_lt hta
    have hLag : b - u ≤ 2 := (sub_le_self b hu.1.le).trans hb₂
    have hComparable : b - u ≤ 2 * (a - u) := by linarith [hu.2]
    have hCont {r : ℝ} (hur : u < r) (hr : r ≤ U) : Continuous (fun y => K u y r x) :=
      continuous_terminalKernel_sourceSlice hK.1 hu.1 hur hr x
    exact hMass ((hCont (hua.trans_le hab) hbU).sub (hCont hua (hab.trans hbU)))
      (sub_pos.mpr hua) x (fun y => norm_sub_terminalKernel_le_gaussian_of_deriv hK.1 hc
        (mul_nonneg hC.le ENNReal.toReal_nonneg) (hDeriv hB hK hM)
        hu.1 hua hab hbU hLag hComparable y x)
  let δ := (b - a) / (a - t)
  let d := Module.finrank ℝ V
  let L := Q * C ^ 2 / 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab) (sub_pos.mpr hta).le
  have hSq (j : Fin d) : ‖F j - G j‖ ^ 2 ≤ L * (M.toReal * δ) ^ 2 := by
    refine (norm_sq_sub_cylindricalWindow_le_of_terminalSlices hK.1 hD ht.le hta hab hbU
      x j (F j) (G j) (hF j) (hG j) hSlice).trans_eq ?_
    dsimp only [D, L, δ]
    rw [div_eq_mul_inv (b - a), mul_pow]
    ring
  have hTrace : (∑ j, ‖F j - G j‖ ^ 2) ≤ (d : ℝ) * L * (M.toReal * δ) ^ 2 := by
    refine (Finset.sum_le_sum fun j _ => hSq j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  calc
    _ = eLpNorm (fun ω => hW.noiseHiggs.cylindricalVectorIntegral F ω -
        hW.noiseHiggs.cylindricalVectorIntegral G ω) (ENNReal.ofReal p) P :=
      eLpNorm_congr_ae (hPairF.sub hPairG)
    _ ≤ _ := ?_
  apply hW.noiseHiggs.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound _ _ hp
  refine (Real.sqrt_le_sqrt hTrace).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg d) hL),
    Real.sqrt_sq (mul_nonneg ENNReal.toReal_nonneg hδ)]

/-- Internal (#100; H6). Chaining gives the Higgs box estimate with a deterministic coefficient. -/
private theorem roughRestart_eventually_higgs_scalar_box_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      [MeasurableSpace V] [BorelSpace V] {𝓕 : Filtration ℝ≥0 mΩ}
      {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)},
      ∀ {κ T H a R : ℝ}, 0 < κ → κ < 1 → 0 < a → a < T →
        0 < R → 2 * R ≤ H → T + H ≤ 2 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 (T + H)) B →
      ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (T + H) B K →
      let M := gronwallPertLoss S C₀ (T + H) B 2
      M ≠ ⊤ → ∀ (hW : IsCylindricalWiener 𝓕 P w) {u : Ω → ℝ → TestDual V},
      (∀ᵐ ω ∂P, IsContNegHolderOn (-κ) (Icc 0 T) (u ω)) →
      (∀ b ∈ Icc 0 T, ∀ (φ : testFunctions) (v : V),
        ∃ J : cylindricalIntervalClosure V,
          (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            covariantSpatialTestedRow K b ⇑(testComponentEmbedding v φ) ∧
          (fun ω => inner ℝ v (u ω b φ)) =ᵐ[P]
            (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) →
      ∀ p : ℝ, 2 ≤ p →
        let Q := (Icc a T × Icc R (2 * R)) × Torus2
        let Y (ω : Ω) := ⨆ z : Q, ‖pairKernel (u ω (z.1.1 : ℝ))
          (fun y => K (z.1.1 : ℝ) y ((z.1.1 : ℝ) + (z.1.2 : ℝ)) z.2)‖ₑ
        let L := Real.sqrt ((p + 2) * (Module.finrank ℝ V : ℝ) * C)
        let A := L * (Real.sqrt (Real.log (2 / R)) + 1 + M.toReal)
        let D := L * Real.sqrt (M.toReal * R⁻¹)
        let E := 4 * A * Real.sqrt 2 + D * Real.sqrt (2 * R)
        AEStronglyMeasurable Y P ∧ eLpNorm Y (ENNReal.ofReal p) P ≤
          (ENNReal.ofReal (((T - a) / R + 1) * ((2 * Real.pi + 1) ^ 2 / R))) ^ p⁻¹ *
            (ENNReal.ofReal E * (2 : ℝ≥0∞) ^ (4 / p) *
              (1 - (2 : ℝ≥0∞) ^ (4 / p - 1 / 2))⁻¹ + ENNReal.ofReal A) := by
  obtain ⟨C₁, hC₁, hPoint⟩ := roughRestart_exists_higgs_point_moment_internal
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C₂, hC₂, hSame⟩ := roughRestart_exists_higgs_same_terminal_internal
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C₄, hC₄, hSpatial⟩ := roughRestart_exists_higgs_spatial_increment_internal
    S
  filter_upwards [roughRestart_eventually_higgs_fixed_start_internal
    S] with C₀ h
  obtain ⟨hC₀, C₃, hC₃, hFixed⟩ := h
  let C := C₁ + C₂ + C₃ + C₄
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨hC₀, C, hC, ?_⟩
  intro Ω mΩ P _ _ _ 𝓕 w κ T H a R hκ hκ₁ ha haT hR h2R hU B hB K hK M hM hW u hCont hTests
    p hp Q₀ Y L A D E
  have hC₁C : C₁ ≤ C := by dsimp only [C]; linarith
  have hC₂C : C₂ ≤ C := by dsimp only [C]; linarith
  have hC₃C : C₃ ≤ C := by dsimp only [C]; linarith
  have hC₄C : C₄ ≤ C := by dsimp only [C]; linarith
  have hR₁ : R ≤ 1 := by linarith
  have hp₁ := one_le_two.trans hp
  have hp₀ : 0 ≤ p + 2 := by linarith
  have hpENN : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp₁
  let d := (Module.finrank ℝ V : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hM₀ : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hCL {c : ℝ} (hc : c ≤ C) : √((p + 2) * d * c) ≤ L :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hc (mul_nonneg hp₀ hd))
  have hAlog : L * √(Real.log (2 / R)) ≤ A := by
    dsimp only [A]
    exact mul_le_mul_of_nonneg_left (by linarith) hL
  have hAL : L ≤ A := by
    dsimp only [A]
    nth_rw 1 [← mul_one L]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (Real.log (2 / R))]) hL
  have hAM : L * M.toReal ≤ A := by
    dsimp only [A]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (Real.log (2 / R))]) hL
  let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) (T - a)
  let t (v : ℝ × ℝ) := a + v.2
  let τ (v : ℝ × ℝ) := t v + v.1
  let F (v : ℝ × ℝ) (x : Torus2) (ω : Ω) := pairKernel (u ω (t v))
    (fun y => K (t v) y (τ v) x)
  let X (v : ℝ × ℝ) (x : Torus2) (ω : Ω) := ‖F v x ω‖
  have ht (v : Q) : 0 < t v.1 := add_pos_of_pos_of_nonneg ha v.2.2.1
  have htT (v : Q) : t v.1 ≤ T := by dsimp only [t]; linarith [v.2.2.2]
  have htτ (v : Q) : t v.1 < τ v.1 := lt_add_of_pos_right _ (hR.trans_le v.2.1.1)
  have hτ (v : Q) : τ v.1 ≤ T + H :=
    add_le_add (htT v) (v.2.1.2.trans h2R)
  have hTmem (v : Q) : t v.1 ∈ Icc 0 T := ⟨(ht v).le, htT v⟩
  have hGap (v : Q) : τ v.1 - t v.1 = v.1.1 := add_sub_cancel_left _ _
  obtain ⟨Z₀, hZ₀m, hZ₀c, hZ₀⟩ := exists_measurable_higgsLollipop_pairing_on_box
    hκ hκ₁ ha haT.le hR h2R hB hK hW hCont hTests
  let toBox (v : Q × Torus2) : Q₀ :=
    ((⟨t v.1.1, le_add_of_nonneg_right v.1.2.2.1, htT v.1⟩, ⟨v.1.1.1, v.1.2.1⟩), v.2)
  have hMap : Continuous toBox := by
    have hV : Continuous (fun v : Q × Torus2 => (v.1.1 : ℝ × ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.add (continuous_snd.comp hV)).subtype_mk _).prodMk
      ((continuous_fst.comp hV).subtype_mk _) |>.prodMk continuous_snd
  have hSurj : Function.Surjective toBox := by
    intro z
    let v : Q := ⟨(z.1.2, (z.1.1 : ℝ) - a), z.1.2.property,
      sub_nonneg.mpr z.1.1.property.1, sub_le_sub_right z.1.1.property.2 _⟩
    refine ⟨(v, z.2), Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl⟩
    change a + ((z.1.1 : ℝ) - a) = z.1.1
    ring
  let Z (v : (Q × Torus2) × Ω) := ‖Z₀ (toBox v.1, v.2)‖
  have hZm : Measurable Z :=
    (hZ₀m.comp ((hMap.measurable.comp measurable_fst).prodMk measurable_snd)).norm
  have hZc (ω : Ω) : Continuous fun v => Z (v, ω) := ((hZ₀c ω).comp hMap).norm
  have hZAe : ∀ᵐ ω ∂P, ∀ v : Q × Torus2, Z (v, ω) = X v.1.1 v.2 ω :=
    hZ₀.mono fun ω hω v => congrArg norm (hω (toBox v))
  have hFAe (v : Q) (x : Torus2) : AEStronglyMeasurable (F v.1 x) P := by
    have hm : Measurable (fun ω => Z₀ (toBox (v, x), ω)) :=
      hZ₀m.comp (measurable_const.prodMk measurable_id)
    exact hm.stronglyMeasurable.aestronglyMeasurable.congr
      (hZ₀.mono fun ω hω => hω (toBox (v, x)))
  have hNormInc (v z : Q) (x : Torus2) :
      eLpNorm (X v.1 x - X z.1 x) (ENNReal.ofReal p) P ≤
        eLpNorm (F v.1 x - F z.1 x) (ENNReal.ofReal p) P :=
    eLpNorm_mono ((hFAe v x).norm.sub (hFAe z x).norm) (fun ω => by
      change ‖‖F v.1 x ω‖ - ‖F z.1 x ω‖‖ ≤ ‖F v.1 x ω - F z.1 x ω‖
      rw [Real.norm_eq_abs]
      exact abs_norm_sub_norm_le _ _)
  have hPX (v : Q) (x : Torus2) :
      eLpNorm (X v.1 x) (ENNReal.ofReal p) P ≤ ENNReal.ofReal A := by
    change eLpNorm (fun ω => ‖F v.1 x ω‖) (ENNReal.ofReal p) P ≤ _
    rw [eLpNorm_norm _ (hFAe v x)]
    refine (hPoint S hB hK (ht v) (htτ v) (hτ v) ((hτ v).trans hU) x hW
      (hTests _ (hTmem v)) p hp).trans (ENNReal.ofReal_le_ofReal ?_)
    have hlog : Real.log (τ v.1 / (τ v.1 - t v.1)) ≤ Real.log (2 / R) := by
      rw [hGap v]
      have hτ₀ : 0 < τ v.1 := (ht v).trans (htτ v)
      exact Real.log_le_log (div_pos hτ₀ (hR.trans_le v.2.1.1))
        ((div_le_div_of_nonneg_right ((hτ v).trans hU) (hR.trans_le v.2.1.1).le).trans
          (div_le_div_of_nonneg_left zero_le_two hR v.2.1.1))
    calc
      _ ≤ √((p + 2) * d * C₁ * Real.log (2 / R)) := by
        apply Real.sqrt_le_sqrt
        simpa only [mul_assoc, d] using
          mul_le_mul_of_nonneg_left hlog (mul_nonneg (mul_nonneg hp₀ hd) hC₁.le)
      _ = √((p + 2) * d * C₁) * √(Real.log (2 / R)) :=
        Real.sqrt_mul (mul_nonneg (mul_nonneg hp₀ hd) hC₁.le) _
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hCL hC₁C) (Real.sqrt_nonneg _)).trans hAlog
  have hTimeOrdered (v z : Q) (x : Torus2) (hle : v.1.1 ≤ z.1.1)
      (he : v.1.2 = z.1.2 ∨ v.1.1 + v.1.2 = z.1.1 + z.1.2) :
      eLpNorm (X z.1 x - X v.1 x) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (A * √(|z.1.1 - v.1.1| / R)) := by
    have hδ : 0 ≤ z.1.1 - v.1.1 := sub_nonneg.mpr hle
    let θ := (z.1.1 - v.1.1) / R
    have hθ : 0 ≤ θ := div_nonneg hδ hR.le
    have hθ₁ : θ ≤ 1 := (div_le_one hR).2 (by linarith [z.2.1.2, v.2.1.1])
    rw [abs_of_nonneg hδ]
    refine (hNormInc z v x).trans ?_
    rcases he with he | he
    · have htEq : t v.1 = t z.1 := congrArg (a + ·) he
      have hτle : τ v.1 ≤ τ z.1 := by dsimp only [τ]; rw [htEq]; exact add_le_add le_rfl hle
      have hComparable : τ z.1 - t z.1 ≤ 2 * (τ v.1 - t z.1) := by
        rw [← htEq, hGap v, htEq, hGap z]
        linarith [z.2.1.2, v.2.1.1]
      have hvGap : t z.1 < τ v.1 := htEq ▸ htτ v
      have hRatio : (τ z.1 - τ v.1) / (τ v.1 - t z.1) ≤ θ := by
        have hnum : τ z.1 - τ v.1 = z.1.1 - v.1.1 := by dsimp only [τ]; rw [htEq]; ring
        rw [hnum, ← htEq, hGap v]
        exact div_le_div_of_nonneg_left hδ hR v.2.1.1
      have hMom := hFixed hB hK hM (ht z) hvGap hτle (hτ z) ((hτ z).trans hU)
        hComparable x hW (hTests _ (hTmem z)) p hp
      have hEq : F z.1 x - F v.1 x = fun ω =>
          pairKernel (u ω (t z.1)) (fun y => K (t z.1) y (τ z.1) x) -
            pairKernel (u ω (t z.1)) (fun y => K (t z.1) y (τ v.1) x) := by
        funext ω
        simp only [Pi.sub_apply, F, htEq]
      rw [hEq]
      refine hMom.trans (ENNReal.ofReal_le_ofReal ?_)
      have hFac : √(p + 2) * √(d * C₃) ≤ L := by
        rw [← Real.sqrt_mul hp₀, ← mul_assoc]
        exact hCL hC₃C
      have hθsqrt : θ ≤ √θ :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right hθ hθ₁)
      calc
        _ = (√(p + 2) * √(d * C₃)) *
            (M.toReal * ((τ z.1 - τ v.1) / (τ v.1 - t z.1))) := by ring
        _ ≤ L * (M.toReal * θ) :=
          mul_le_mul hFac (mul_le_mul_of_nonneg_left hRatio ENNReal.toReal_nonneg)
            (by positivity) hL
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul hAM hθsqrt hθ hA
    · have hEqτ : τ v.1 = τ z.1 := by
        dsimp only [τ, t]
        linarith
      have hDiff : t v.1 - t z.1 = z.1.1 - v.1.1 := by dsimp only [t]; linarith
      have htz : t z.1 ≤ t v.1 := by linarith
      have hRatio : (t v.1 - t z.1) / (τ v.1 - t v.1) ≤ θ := by
        rw [hDiff, hGap v]
        exact div_le_div_of_nonneg_left hδ hR v.2.1.1
      have hMom := hSame S hB hK (ht z) htz (htτ v) (hτ v) ((hτ v).trans hU)
        x hW (Ψ := fun t ω => u ω t) (fun b hb => by
          rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hb :
            b = t z.1 ∨ b = t v.1) with rfl | rfl
          · exact hTests _ (hTmem z)
          · exact hTests _ (hTmem v)) p hp
      rw [eLpNorm_sub_comm]
      have hEq : F v.1 x - F z.1 x = fun ω =>
          pairKernel (u ω (t v.1)) (fun y => K (t v.1) y (τ v.1) x) -
            pairKernel (u ω (t z.1)) (fun y => K (t z.1) y (τ v.1) x) := by
        funext ω
        simp only [Pi.sub_apply, F, ← hEqτ]
      rw [hEq]
      refine hMom.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ √((p + 2) * d * C₂ * θ) := by
          apply Real.sqrt_le_sqrt
          simpa only [mul_assoc, d] using mul_le_mul_of_nonneg_left hRatio
            (mul_nonneg (mul_nonneg hp₀ hd) hC₂.le)
        _ = √((p + 2) * d * C₂) * √θ :=
          Real.sqrt_mul (mul_nonneg (mul_nonneg hp₀ hd) hC₂.le) _
        _ ≤ _ := mul_le_mul_of_nonneg_right ((hCL hC₂C).trans hAL) (Real.sqrt_nonneg _)
  have hTemporal (v z : Q) (x : Torus2) :
      eLpNorm (X v.1 x - X z.1 x) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (4 * A * √(min ((|v.1.1 - z.1.1| + |v.1.2 - z.1.2|) / R) 1)) := by
    apply eLpNorm_sub_le_of_heatRectangle_directions (fun v => X v x) hp₁ hR hA
      (fun v hv => hPX ⟨v, hv⟩ x) _ v v.2 z z.2
    intro v hv z hz he
    rcases le_total v.1 z.1 with hle | hle
    · rw [eLpNorm_sub_comm, abs_sub_comm]
      exact hTimeOrdered ⟨v, hv⟩ ⟨z, hz⟩ x hle he
    · exact hTimeOrdered ⟨z, hz⟩ ⟨v, hv⟩ x hle
        (he.elim (fun h => .inl h.symm) (fun h => .inr h.symm))
  have hSpace (v : Q) (x y : Fin 2 → ℝ) :
      eLpNorm (X v.1 (torusProj x) - X v.1 (torusProj y)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (D * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) := by
    let δ := x - y
    let J := (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
    have hJ : 0 ≤ J := by dsimp only [J]; positivity
    have he : y + δ = x := by dsimp only [δ]; abel
    have hMom := (hSpatial hC₀ hB hK hM (ht v) (htτ v) (hτ v) ((hτ v).trans hU)
      y δ hW (hTests _ (hTmem v)) p hp).2
    dsimp only at hMom
    rw [he, hGap v] at hMom
    refine hMom.trans (ENNReal.ofReal_le_ofReal ?_)
    have hInv : (v.1.1)⁻¹ ≤ R⁻¹ := inv_anti₀ hR v.2.1.1
    have hBase : 0 ≤ (p + 2) * d * C * (M.toReal * R⁻¹) := by positivity
    calc
      _ ≤ √((p + 2) * d * C * (M.toReal * R⁻¹) * J) := by
        apply Real.sqrt_le_sqrt
        have hCM : C₄ * M.toReal ≤ C * M.toReal :=
          mul_le_mul_of_nonneg_right hC₄C ENNReal.toReal_nonneg
        have h := mul_le_mul hCM hInv
          (inv_nonneg.mpr (hR.trans_le v.2.1.1).le) (mul_nonneg hC.le ENNReal.toReal_nonneg)
        simpa only [δ, Pi.sub_apply, J, d, mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hJ) (mul_nonneg hp₀ hd)
      _ = _ := by
        rw [Real.sqrt_mul hBase, Real.sqrt_mul (mul_nonneg (mul_nonneg hp₀ hd) hC.le)]
  have hJoint (v z : Q) (x y : Fin 2 → ℝ) :
      eLpNorm (X v.1 (torusProj x) - X z.1 (torusProj y)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal
          (4 * A * √(min ((|v.1.1 - z.1.1| + |v.1.2 - z.1.2|) / R) 1) +
            D * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) := by
    rw [show X v.1 (torusProj x) - X z.1 (torusProj y) =
      (X v.1 (torusProj y) - X z.1 (torusProj y)) +
        (X v.1 (torusProj x) - X v.1 (torusProj y)) by abel]
    exact (eLpNorm_add_le hpENN).trans
      ((add_le_add (hTemporal v z (torusProj y)) (hSpace v x y)).trans_eq
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm)
  have hZpoint (v : Q) (x : Torus2) :
      eLpNorm (fun ω => Z ((v, x), ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal A := by
    rw [eLpNorm_congr_ae (hZAe.mono fun ω hω => hω (v, x))]
    exact hPX v x
  have hZinc (v z : Q) (x y : Fin 2 → ℝ) :
      eLpNorm (fun ω => Z ((v, torusProj x), ω) - Z ((z, torusProj y), ω))
        (ENNReal.ofReal p) P ≤
        ENNReal.ofReal
          (4 * A * √(min ((|v.1.1 - z.1.1| + |v.1.2 - z.1.2|) / R) 1) +
            D * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) := by
    have hEq : (fun ω => Z ((v, torusProj x), ω) - Z ((z, torusProj y), ω)) =ᵐ[P]
        X v.1 (torusProj x) - X z.1 (torusProj y) :=
      hZAe.mono fun ω hω => by
        change Z ((v, torusProj x), ω) - Z ((z, torusProj y), ω) =
          X v.1 (torusProj x) ω - X z.1 (torusProj y) ω
        rw [hω (v, torusProj x), hω (z, torusProj y)]
    rw [eLpNorm_congr_ae hEq]
    exact hJoint v z x y
  obtain ⟨hYmeas, hYbound⟩ := eLpNorm_iSup_lollipop_scalar_parabolicBoxes_le
    hR hR₁ (sub_pos.mpr haT) hp₁ hA hD rfl Z hZm hZc hZpoint hZinc
  have hY : (fun ω => ⨆ v : Q × Torus2, ‖Z (v, ω)‖ₑ) =ᵐ[P] Y := by
    filter_upwards [hZAe] with ω hω
    dsimp only [Y]
    rw [← hSurj.iSup_comp]
    apply iSup_congr
    intro v
    rw [hω v]
    change ‖‖F v.1.1 v.2 ω‖‖ₑ = ‖F v.1.1 v.2 ω‖ₑ
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact ⟨hYmeas.congr hY, (eLpNorm_congr_ae hY.symm).le.trans hYbound⟩

end Higgs

section Connection

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; H6). Transfer the connection box bound from a reference
Wiener process. Only the deterministic rows enter the transfer. -/
private theorem roughRestart_eventually_conn_box_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Conn},
        ∀ (hW : IsCylindricalWiener 𝓕 P W) {κ T H a R : ℝ},
        0 < κ → κ < 1 → 0 < a → a ≤ T → 0 < R → 2 * R ≤ H → T + H ≤ 2 →
        ∀ {B : ℝ → Torus2 → Conn}, IsYMFlowOn S (Ioc 0 (T + H)) B →
        twoFormL1LinfNorm (fun r => curvature S (B r)) 0 (T + H) ≠ ⊤ →
        ∀ {q : Kernel Conn}, IsCovHeatKernelCurv S S.bracket (T + H) B q →
        let M := gronwallPertLoss S C₀ (T + H) B 2
        M ≠ ⊤ → ∀ {U : Ω → ℝ → TestDual Conn},
        (∀ᵐ ω ∂P, IsContNegHolderOn (-κ) (Icc 0 T) (U ω)) →
        (∀ b ∈ Ioc 0 T, ∀ τ, b < τ → τ ≤ T + H → ∀ x,
          ∀ F : Fin (Module.finrank ℝ Conn) → cylindricalIntervalClosure Conn,
            (∀ j, (F j : Lp Conn 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
              cylindricalKernelRowOn (fun s y => q s y τ x) j 0 b) →
            (fun ω => pairKernel (U ω b) (fun y => q b y τ x)) =ᵐ[P]
              hW.cylindricalVectorIntegral F) →
        ∀ p : ℝ, 2 ≤ p →
          let Q := (Icc a T × Icc R (2 * R)) × Torus2
          let Y (ω : Ω) := ⨆ z : Q, ‖pairKernel (U ω (z.1.1 : ℝ))
            (fun y => q (z.1.1 : ℝ) y ((z.1.1 : ℝ) + (z.1.2 : ℝ)) z.2)‖ₑ
          let d : ℝ := Module.finrank ℝ Conn
          let G := lollipopRowGronwallFactor S B (T + H)
          let A := √(p + 2) * (√d * G * √C₁ * (√(Real.log (2 / R)) + 1) + √(d * C₂) * M.toReal)
          let D := √((p + 2) * (d * (C₃ * M.toReal * R⁻¹)))
          let E := 4 * A * √2 + D * √(2 * R)
          AEMeasurable Y P ∧ eLpNorm Y (ENNReal.ofReal p) P ≤
            (ENNReal.ofReal ((T / R + 1) * ((2 * Real.pi + 1) ^ 2 / R))) ^ p⁻¹ *
              (ENNReal.ofReal E * (2 : ℝ≥0∞) ^ (4 / p) *
                (1 - (2 : ℝ≥0∞) ^ (4 / p - 1 / 2))⁻¹ + ENNReal.ofReal A) := by
  classical
  by_cases hExist : ∃ (Ω₀ : Type u) (m₀ : MeasurableSpace Ω₀) (P₀ : @Measure Ω₀ m₀),
      IsProbabilityMeasure P₀ ∧ ∃ (𝓕₀ : Filtration ℝ≥0 m₀) (W₀ : Ω₀ → ℝ → TestDual Conn),
        IsCylindricalWiener 𝓕₀ P₀ W₀
  · obtain ⟨Ω₀, m₀, P₀, hP₀, 𝓕₀, W₀, hW₀⟩ := hExist
    let : MeasurableSpace Ω₀ := m₀
    let : IsProbabilityMeasure P₀ := hP₀
    filter_upwards [eventually_exists_continuous_covariantLollipop_scalar_norm
      (P := P₀) (𝓕 := 𝓕₀) (W := W₀) S] with C₀ h
    obtain ⟨hC₀, C₁, C₂, C₃, hC₁, hC₂, hC₃, hRef⟩ := h
    refine ⟨hC₀, C₁, C₂, C₃, hC₁, hC₂, hC₃, ?_⟩
    intro Ω mΩ P hP 𝓕 W hW κ T H a R hκ hκ' ha haT hR hRH hU B hB hInt q hq M hM
      U hCont hRows p hp Q Y d G A D E
    have hT := ha.trans_le haT
    obtain ⟨F, Z, hF, _, hZc, hZEq, hMom⟩ := hRef hR hT.le (add_le_add le_rfl hRH)
      hU hB hInt hq hM hW₀
    let Q₀ := ↥(Icc R (2 * R) ×ˢ Icc (0 : ℝ) T)
    let lift (z : Q) : Q₀ × Torus2 :=
      (⟨(z.1.2, z.1.1), z.1.2.2, ha.le.trans z.1.1.2.1, z.1.1.2.2⟩, z.2)
    have hLift : Continuous lift := by
      apply Continuous.prodMk _ continuous_snd
      exact ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).subtype_mk _
    let X (z : Q) (ω : Ω) := ‖pairKernel (U ω (z.1.1 : ℝ))
      (fun y => q (z.1.1 : ℝ) y ((z.1.1 : ℝ) + (z.1.2 : ℝ)) z.2)‖ₑ
    let X₀ (z : Q) (ω : Ω₀) := ‖Z (lift z, ω)‖ₑ
    have hx (z : Q) : X z =ᵐ[P] fun ω => ‖hW.cylindricalVectorIntegral (F (lift z).1 z.2) ω‖ₑ := by
      have ht : (z.1.1 : ℝ) ∈ Ioc 0 T := ⟨ha.trans_le z.1.1.2.1, z.1.1.2.2⟩
      have hs : 0 < (z.1.2 : ℝ) := hR.trans_le z.1.2.2.1
      have hτ := add_le_add ht.2 (z.1.2.2.2.trans hRH)
      have hRows' (j : Fin (Module.finrank ℝ Conn)) := hF (lift z).1 z.2 j
      have he : (lift z).1.1.1 + (lift z).1.1.2 = (z.1.1 : ℝ) + z.1.2 := add_comm _ _
      simp only [he] at hRows'
      exact (hRows _ ht _ (lt_add_of_pos_right _ hs) hτ z.2 _ hRows').mono
        fun _ h => congrArg enorm h
    have hx₀ (z : Q) : X₀ z =ᵐ[P₀]
        fun ω => ‖hW₀.cylindricalVectorIntegral (F (lift z).1 z.2) ω‖ₑ := by
      filter_upwards [hZEq (lift z).1 z.2] with ω hω
      change ‖Z (lift z, ω)‖ₑ = _
      rw [show (lift z).2 = z.2 from rfl] at hω ⊢
      rw [hω, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _), ofReal_norm]
    have hc := hCont.mono fun ω hω =>
      (continuousOn_pairKernel_lollipopOutgoing hκ hκ' ha haT hR hRH hq hω).enorm
    have hc₀ : ∀ᵐ ω ∂P₀, Continuous (fun z => X₀ z ω) :=
      Eventually.of_forall fun ω => ((hZc ω).comp hLift).enorm
    obtain ⟨hY, hY₀, hEq⟩ := roughRestart_eLpNorm_sup_eq_of_rows_internal hW hW₀
      (fun z : Q => F (lift z).1 z.2) hc hc₀ hx hx₀ (ENNReal.ofReal p)
    refine ⟨hY, hEq.le.trans ?_⟩
    refine (eLpNorm_mono_enorm hY₀.aestronglyMeasurable (g := fun ω =>
      ⨆ z : Q₀ × Torus2, ‖Z (z, ω)‖ₑ) fun ω => ?_).trans ?_
    · simp only [enorm_eq_self]
      exact iSup_le fun z => le_iSup (fun z : Q₀ × Torus2 => ‖Z (z, ω)‖ₑ) (lift z)
    · exact ((hMom p hp).2.2 hT).2
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with C₀ hC₀
    refine ⟨hC₀, 1, 1, 1, one_pos, one_pos, one_pos, ?_⟩
    intro Ω mΩ P hP 𝓕 W hW
    exact (hExist ⟨Ω, mΩ, P, hP, 𝓕, W, hW⟩).elim

end Connection

section Weighted

/-- Internal (#100; H6). The geometric chaining multiplier is uniformly finite
above the moment order used for parabolic boxes. -/
private theorem roughRestart_exists_chaining_bound_internal : ∃ J : ℝ, 0 < J ∧
    ∀ p : ℝ, 9 ≤ p → (2 : ℝ≥0∞) ^ (4 / p) *
      (1 - (2 : ℝ≥0∞) ^ (4 / p - 1 / 2))⁻¹ ≤ ENNReal.ofReal J := by
  let g : ℝ≥0∞ := (1 - (2 : ℝ≥0∞) ^ (-1 / 18 : ℝ))⁻¹
  have hg : g ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt
    (ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).ne'
  refine ⟨2 * g.toReal + 1, by positivity, fun p hp => ?_⟩
  have hdiv : 4 / p ≤ 4 / 9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
  have hpow : (2 : ℝ≥0∞) ^ (4 / p) ≤ 2 := by
    simpa only [ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
        (hdiv.trans (by norm_num : (4 : ℝ) / 9 ≤ 1))
  have hInv : (1 - (2 : ℝ≥0∞) ^ (4 / p - 1 / 2))⁻¹ ≤ g :=
    ENNReal.inv_le_inv' (tsub_le_tsub_left
      (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [hdiv] : 4 / p - 1 / 2 ≤ (-1 / 18 : ℝ))) 1)
  calc
    _ ≤ 2 * g := mul_le_mul' hpow hInv
    _ = ENNReal.ofReal (2 * g.toReal) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_toReal hg]
      norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

/-- Internal (#100; H6). Convert the common unweighted chaining profile into
the decaying lag-band estimate, uniformly over the probability space. -/
private theorem roughRestart_exists_weighted_profile_internal {κ : ℝ} (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {c R T C M : ℝ} {Y : Ω → ℝ≥0∞},
      0 < c → c ≤ 1 → 0 < R → 2 * R ≤ c → 0 ≤ T → T ≤ 1 →
      0 < C → 1 ≤ M → M ≤ c ^ (-(κ / 16)) → AEMeasurable Y P →
      (∀ p ≥ (2 : ℝ), ∃ A D : ℝ,
        let L := C * √(p + 2) * M * (√(Real.log (2 / R)) + 1)
        A ≤ L ∧ D * √(2 * R) ≤ L ∧
        eLpNorm Y (ENNReal.ofReal p) P ≤
          (ENNReal.ofReal ((T / R + 1) * ((2 * Real.pi + 1) ^ 2 / R))) ^ p⁻¹ *
            (ENNReal.ofReal (4 * A * √2 + D * √(2 * R)) * (2 : ℝ≥0∞) ^ (4 / p) *
              (1 - (2 : ℝ≥0∞) ^ (4 / p - 1 / 2))⁻¹ + ENNReal.ofReal A)) →
      ∀ p ≥ (2 : ℝ),
        eLpNorm (fun ω => ENNReal.ofReal ((2 * R) ^ (κ / 2)) * Y ω) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal ((K * C) * √p * c ^ (κ / 4)) * ENNReal.ofReal R ^ (κ / 100) := by
  obtain ⟨J, hJ, hSeries⟩ := roughRestart_exists_chaining_bound_internal
  obtain ⟨Cw, hCw, hPower⟩ := lollipop_weighted_power_bound hκ
    (show κ / 16 ≤ κ / 12 by linarith only [hκ])
  let p₀ : ℝ := max 9 (24 / κ)
  let Dg := (4 * √2 + 1) * J + 1
  have hDg : 0 < Dg := by dsimp only [Dg]; positivity
  have hp₀ : 9 ≤ p₀ := le_max_left _ _
  refine ⟨Dg * Cw * √(p₀ + 2), by positivity, ?_⟩
  intro Ω mΩ P hP c R T C M Y hc hc₁ hR hRc hT hT₁ hC hM hMpow hY hBox p hp
  let X (ω : Ω) := ENNReal.ofReal ((2 * R) ^ (κ / 2)) * Y ω
  let N := (T / R + 1) * ((2 * Real.pi + 1) ^ 2 / R)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hX : AEMeasurable X P := aemeasurable_const.mul hY
  let r := max p p₀
  have hr₀ : p₀ ≤ r := le_max_right _ _
  have hr₉ := hp₀.trans hr₀
  have hr : 2 ≤ r := (by norm_num : (2 : ℝ) ≤ 9).trans hr₉
  have hrpos : 0 < r := zero_lt_two.trans_le hr
  obtain ⟨A, D, hA, hD, hMom⟩ := hBox r hr
  let L := C * √(r + 2) * M * (√(Real.log (2 / R)) + 1)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hE : 4 * A * √2 + D * √(2 * R) ≤ (4 * √2 + 1) * L := by
    calc
      _ ≤ 4 * L * √2 + L := add_le_add (by gcongr) hD
      _ = _ := by ring
  have hLocal : ENNReal.ofReal (4 * A * √2 + D * √(2 * R)) * (2 : ℝ≥0∞) ^ (4 / r) *
        (1 - (2 : ℝ≥0∞) ^ (4 / r - 1 / 2))⁻¹ + ENNReal.ofReal A ≤
      ENNReal.ofReal (Dg * L) := by
    rw [mul_assoc]
    refine (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hE) (hSeries r hr₉))
      (ENNReal.ofReal_le_ofReal hA)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hL]
    congr 1
    dsimp only [Dg]
    ring
  have hrle : r ≤ p₀ * p := by
    refine max_le ?_ ?_
    · exact le_mul_of_one_le_left (by positivity) (by linarith only [hp₀])
    · exact le_mul_of_one_le_right (by positivity) (one_le_two.trans hp)
  have hRoot : √(r + 2) ≤ √(p₀ + 2) * √p := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ p₀ + 2)]
    exact Real.sqrt_le_sqrt (by linarith only [hrle, hp])
  calc
    eLpNorm X (ENNReal.ofReal p) P ≤ eLpNorm X (ENNReal.ofReal r) P :=
      eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ ≤ ENNReal.ofReal ((2 * R) ^ (κ / 2)) * (ENNReal.ofReal N ^ r⁻¹ *
        ENNReal.ofReal (Dg * L)) := by
      dsimp only [X]
      rw [eLpNorm_const_mul_ennreal hY.aestronglyMeasurable]
      exact mul_le_mul_right (hMom.trans (mul_le_mul_right hLocal _)) _
    _ = ENNReal.ofReal (Dg * C * √(r + 2) *
        ((2 * R) ^ (κ / 2) * N ^ r⁻¹ * M * (√(Real.log (2 / R)) + 1))) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hN (inv_nonneg.mpr hrpos.le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hN _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [L]
      ring
    _ ≤ ENNReal.ofReal (Dg * C * √(r + 2) * (Cw * R ^ (κ / 100) * c ^ (κ / 4))) := by
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left (?_ : _ ≤ Cw * R ^ (κ / 100) * c ^ (κ / 4)) (by positivity)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMpow (by positivity))
        (by positivity)).trans ?_
      exact hPower hR hRc hc₁ hT hT₁ hr₀
    _ ≤ ENNReal.ofReal ((Dg * Cw * √(p₀ + 2) * C) * √p * c ^ (κ / 4)) *
        ENNReal.ofReal R ^ (κ / 100) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hR.le (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRoot (by positivity))
        (by positivity)).trans_eq (by ring)

end Weighted

section Assembly

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; H6). The spatial factor loses only one square root of the
perturbation bound. The box's spatial diameter cancels the inverse lag. -/
private theorem roughRestart_spatial_profile_internal {d C M R r L : ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C) (hM : 1 ≤ M) (hR : 0 < R) (hr : 0 ≤ r + 2)
    (hL : 1 ≤ L) :
    √((r + 2) * (d * (C * M * R⁻¹))) * √(2 * R) ≤
      √(2 * d * C) * (√(r + 2) * M * L) := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hBase : 0 ≤ (r + 2) * (d * (C * M * R⁻¹)) := by positivity
  have hRoot : √M ≤ M := (Real.sqrt_le_left hM₀).2 (by
    rw [sq]
    exact le_mul_of_one_le_right hM₀ hM)
  calc
    _ = √(((r + 2) * (d * (C * M * R⁻¹))) * (2 * R)) := (Real.sqrt_mul hBase _).symm
    _ = √((2 * d * C) * ((r + 2) * M)) := by congr 1; field_simp
    _ = √(2 * d * C) * (√(r + 2) * √M) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * d * C), Real.sqrt_mul hr]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact (mul_le_mul_of_nonneg_left hRoot (Real.sqrt_nonneg _)).trans
        (le_mul_of_one_le_right (by positivity) hL)

/-- Internal (#100; H6). Uniform rough-start box moments for the two actual outgoing
responses. The connection bound is transferred by the row law and the Higgs bound
uses the uniform deterministic row coefficients. -/
theorem rough_restart_weighted_box_moments_internal_thm (S : YMHSetting n 𝔤 V) :
    rough_restart_weighted_box_moments_internal.{_, _, u} S := by
  filter_upwards [roughRestart_eventually_conn_box_internal.{_, _, u} S,
    roughRestart_eventually_higgs_scalar_box_internal.{_, _, u} S,
    eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ hConn hHiggs hC₀K
  obtain ⟨hC₀, C₁, C₂, C₃, hC₁, hC₂, hC₃, hConn⟩ := hConn
  obtain ⟨_, C₄, hC₄, hHiggs⟩ := hHiggs
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  let κ := kappaOf ϰ
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hκ₁ : κ < 1 := (pow_le_of_le_one hϰ.1.le hϰ₁ (by decide : (64 : ℕ) ≠ 0)).trans_lt
    (hϰ.2.trans (by norm_num))
  obtain ⟨K, hK, hProfile⟩ := roughRestart_exists_weighted_profile_internal (κ := κ) hκ
  let dq : ℝ := Module.finrank ℝ Conn
  let dh : ℝ := Module.finrank ℝ V
  have hdq : 0 ≤ dq := Nat.cast_nonneg _
  have hdh : 0 ≤ dh := Nat.cast_nonneg _
  let Cq := √dq * √C₁ + √(dq * C₂) + √(2 * dq * C₃) + 1
  let Ch := 2 * √(dh * C₄) + √(2 * dh * C₄) + 1
  have hCq : 0 < Cq := by dsimp only [Cq]; positivity
  have hCh : 0 < Ch := by dsimp only [Ch]; positivity
  refine ⟨K * Cq + K * Ch, by positivity, ?_⟩
  intro Ω mΩ P hP 𝓕 W hW c B q k U Z hc hB hLoss hInt hq hk hCont hRows hTests i j rad Box r hr
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace Conn := borel Conn
  let : BorelSpace Conn := ⟨rfl⟩
  have hc₁ : c ≤ 1 := hc.2.trans (by norm_num)
  have hc₂ : c + c ≤ 2 := by linarith only [hc₁]
  let a := rad i
  let R := rad j
  have ha : 0 < a := cylindricalDyadicRadius_pos hc.1 i
  have ha₂ : 2 * a ≤ c := two_mul_cylindricalDyadicRadius_le hc.1 i
  have haT : a < c := by linarith only [ha, ha₂]
  have hR : 0 < R := cylindricalDyadicRadius_pos hc.1 j
  have hRc : 2 * R ≤ c := two_mul_cylindricalDyadicRadius_le hc.1 j
  have hB' : IsYMFlowOn S (Ioc 0 (c + c)) B := by simpa only [two_mul] using hB
  have hq' : IsCovHeatKernelCurv S S.bracket (c + c) B q := by simpa only [two_mul] using hq
  have hk' : IsCovHeatKernel (higgsAct S) (c + c) B k := by simpa only [two_mul] using hk
  have hInt' : twoFormL1LinfNorm (fun t => curvature S (B t)) 0 (c + c) ≠ ⊤ := by
    simpa only [two_mul] using hInt
  let L := gronwallPertLoss S C₀ (c + c) B 2
  have hLle : L ≤ ENNReal.ofReal (c ^ (-(κ / 16))) := by
    simpa only [L, two_mul] using hLoss
  have hLfin : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLle
  have hLpow : L.toReal ≤ c ^ (-(κ / 16)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLle
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg hc.1.le _)] at h
  let F (s : ℝ) := curvature S (B s)
  have hGr := gronwallFactor_le_gronwallPertLoss S C₀ (c + c) B 2
  have hL₁ : 1 ≤ L.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hLfin
      ((one_le_gronwallFactor hC₀ F 0 (c + c)).trans hGr)
  have hG : lollipopRowGronwallFactor S B (c + c) ≤ L.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hLfin).1
      ((ofReal_exp_curvature01_le_gronwallFactor S B (by positivity)
        (add_nonneg hc.1.le hc.1.le)).trans
        ((gronwallFactor_mono_const hC₀K F 0 (c + c)).trans hGr))
  have hRows' (b : ℝ) (hb : b ∈ Ioc 0 c) (τ : ℝ) (hbτ : b < τ) (hτ : τ ≤ c + c) :=
    hRows b hb τ hbτ (by simpa only [two_mul] using hτ)
  have hQbox := hConn hW.noiseConn hκ hκ₁ ha haT.le hR hRc hc₂ hB' hInt' hq' hLfin
    (hCont.mono fun _ h => h.1) hRows'
  have hHbox := hHiggs hκ hκ₁ ha haT hR hRc hc₂ hB' hk' hLfin hW
    (hCont.mono fun _ h => h.2) hTests
  let Q := (Icc a c × Icc R (2 * R)) × Torus2
  let f (z : Q) (ω : Ω) := pairKernel (U ω z.1.1) (fun y => q z.1.1 y (z.1.1 + z.1.2) z.2)
  let g (z : Q) (ω : Ω) := pairKernel (Z ω z.1.1) (fun y => k z.1.1 y (z.1.1 + z.1.2) z.2)
  let Yq (ω : Ω) := ⨆ z : Q, ‖f z ω‖ₑ
  let Yh (ω : Ω) := ⨆ z : Q, ‖g z ω‖ₑ
  have hYq : AEMeasurable Yq P := (hQbox 2 le_rfl).1
  have hYh : AEMeasurable Yh P := (hHbox 2 le_rfl).1.aemeasurable
  let w := ENNReal.ofReal ((2 * R) ^ (κ / 2))
  let RHS := ENNReal.ofReal R ^ (κ / 100)
  have hQ : eLpNorm (fun ω => w * Yq ω) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal ((K * Cq) * √r * c ^ (κ / 4)) * RHS := by
    apply hProfile hc.1 hc₁ hR hRc hc.1.le hc₁ hCq hL₁ hLpow hYq _ r hr
    intro p hp
    let N := √(Real.log (2 / R)) + 1
    have hN : 1 ≤ N := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have hN₀ := zero_le_one.trans hN
    let A := √(p + 2) * (√dq * lollipopRowGronwallFactor S B (c + c) * √C₁ * N +
      √(dq * C₂) * L.toReal)
    let D := √((p + 2) * (dq * (C₃ * L.toReal * R⁻¹)))
    refine ⟨A, D, ?_, ?_, (hQbox p hp).2⟩
    · dsimp only [A]
      calc
        _ ≤ √(p + 2) * (√dq * L.toReal * √C₁ * N + √(dq * C₂) * L.toReal * N) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hN₀)
            (le_mul_of_one_le_right (by positivity) hN)
        _ = (√dq * √C₁ + √(dq * C₂)) * √(p + 2) * L.toReal * N := by ring
        _ ≤ _ := by
          have hC : √dq * √C₁ + √(dq * C₂) ≤ Cq := by
            dsimp only [Cq]
            linarith only [Real.sqrt_nonneg (2 * dq * C₃)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)) ENNReal.toReal_nonneg) hN₀
    · refine (roughRestart_spatial_profile_internal hdq hC₃.le hL₁ hR (by positivity) hN).trans ?_
      calc
        _ = √(2 * dq * C₃) * √(p + 2) * L.toReal * N := by ring
        _ ≤ _ := by
          have hC : √(2 * dq * C₃) ≤ Cq := by
            dsimp only [Cq]
            linarith only [Real.sqrt_nonneg (dq * C₂),
              mul_nonneg (Real.sqrt_nonneg dq) (Real.sqrt_nonneg C₁)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)) ENNReal.toReal_nonneg) hN₀
  have hH : eLpNorm (fun ω => w * Yh ω) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal ((K * Ch) * √r * c ^ (κ / 4)) * RHS := by
    apply hProfile hc.1 hc₁ hR hRc (sub_nonneg.mpr haT.le) ((sub_le_self _ ha.le).trans hc₁)
      hCh hL₁ hLpow hYh _ r hr
    intro p hp
    let N := √(Real.log (2 / R)) + 1
    have hN : 1 ≤ N := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have hN₀ := zero_le_one.trans hN
    let A := √((p + 2) * dh * C₄) * (N + L.toReal)
    let D := √((p + 2) * dh * C₄) * √(L.toReal * R⁻¹)
    have hp₀ : 0 ≤ p + 2 := by linarith only [hp]
    refine ⟨A, D, ?_, ?_, (hHbox p hp).2⟩
    · have hAdd : N + L.toReal ≤ 2 * (L.toReal * N) := by
        rw [two_mul]
        exact add_le_add (le_mul_of_one_le_left (by positivity) hL₁)
          (le_mul_of_one_le_right ENNReal.toReal_nonneg hN)
      dsimp only [A]
      rw [mul_assoc (p + 2), Real.sqrt_mul hp₀]
      calc
        _ ≤ √(p + 2) * √(dh * C₄) * (2 * (L.toReal * N)) := by gcongr
        _ = (2 * √(dh * C₄)) * √(p + 2) * L.toReal * N := by ring
        _ ≤ _ := by
          have hC : 2 * √(dh * C₄) ≤ Ch := by
            dsimp only [Ch]
            linarith only [Real.sqrt_nonneg (2 * dh * C₄)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)) ENNReal.toReal_nonneg) hN₀
    · dsimp only [D]
      rw [← Real.sqrt_mul (by positivity : 0 ≤ (p + 2) * dh * C₄),
        show (p + 2) * dh * C₄ * (L.toReal * R⁻¹) =
          (p + 2) * (dh * (C₄ * L.toReal * R⁻¹)) by ring]
      refine (roughRestart_spatial_profile_internal hdh hC₄.le hL₁ hR hp₀ hN).trans ?_
      calc
        _ = √(2 * dh * C₄) * √(p + 2) * L.toReal * N := by ring
        _ ≤ _ := by
          have hC : √(2 * dh * C₄) ≤ Ch := by
            dsimp only [Ch]
            linarith only [Real.sqrt_nonneg (dh * C₄)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)) ENNReal.toReal_nonneg) hN₀
  have hb (z : Q) : (z.1.1 : ℝ) ∈ Ioc 0 c := ⟨ha.trans_le z.1.1.2.1, z.1.1.2.2⟩
  have hGap (z : Q) : (z.1.1 : ℝ) < z.1.1 + z.1.2 :=
    lt_add_of_pos_right _ (hR.trans_le z.1.2.2.1)
  have hτ (z : Q) : (z.1.1 : ℝ) + z.1.2 ≤ c + c :=
    add_le_add (hb z).2 (z.1.2.2.2.trans hRc)
  have hm : AEMeasurable Box P := by
    apply roughRestart_aemeasurable_iSup_internal
    · intro z
      choose G hG using fun l => exists_mem_cylindricalIntervalClosure_row_curv_bracket S
        hB' hInt' hq' le_rfl (hb z).1 (hGap z) (hτ z)
        (by simpa only [sub_zero] using (hτ z).trans hc₂) z.2 l
      have hf : AEMeasurable (f z) P := by
        exact (hW.noiseConn.stronglyMeasurable_cylindricalVectorIntegral G).aemeasurable.congr
          (hRows' _ (hb z) _ (hGap z) (hτ z) z.2 G hG).symm
      have hg := roughRestart_aemeasurable_pairKernel_internal (P := P) (u := fun ω => Z ω z.1.1)
        (fun φ v => by
          obtain ⟨J, _, hJ⟩ := hTests _ (Ioc_subset_Icc_self (hb z)) φ v
          exact (Lp.stronglyMeasurable _).aemeasurable.congr hJ.symm)
        (fun y => k z.1.1 y (z.1.1 + z.1.2) z.2)
      exact ((aemeasurable_const.mul hf.norm).ennreal_ofReal).sup
        ((aemeasurable_const.mul hg.norm).ennreal_ofReal)
    · filter_upwards [hCont] with ω hω
      have hfc := continuousOn_pairKernel_lollipopOutgoing hκ hκ₁ ha haT.le hR hRc hq' hω.1
      have hgc := continuous_pairKernel_lollipopOutgoing_of_smooth hκ hκ₁
        ha haT.le hR hRc hk'.1 hω.2
      have hw : Continuous (fun z : Q => (z.1.2 : ℝ) ^ (κ / 2)) :=
        (Real.continuous_rpow_const (by positivity)).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
      exact (ENNReal.continuous_ofReal.comp (hw.mul hfc.norm)).sup
        (ENNReal.continuous_ofReal.comp (hw.mul hgc.norm))
  have hp₁ : 1 ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (one_le_two.trans hr)
  let Qw (ω : Ω) := w * Yq ω
  let Hw (ω : Ω) := w * Yh ω
  calc
    eLpNorm Box (ENNReal.ofReal r) P ≤ eLpNorm (Qw + Hw) (ENNReal.ofReal r) P := by
      refine eLpNorm_mono_enorm hm.aestronglyMeasurable fun ω => ?_
      simp only [enorm_eq_self]
      apply iSup_le
      intro z
      have hz : (z.1.2 : ℝ) ^ (κ / 2) ≤ (2 * R) ^ (κ / 2) :=
        Real.rpow_le_rpow ((hR.trans_le z.1.2.2.1).le) z.1.2.2.2 (by positivity)
      change _ ≤ Qw ω + Hw ω
      apply max_le
      · rw [ENNReal.ofReal_mul (Real.rpow_nonneg ((hR.trans_le z.1.2.2.1).le) _), ofReal_norm]
        exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hz)
          (le_iSup (fun a : Q => ‖f a ω‖ₑ) z)).trans le_self_add
      · rw [ENNReal.ofReal_mul (Real.rpow_nonneg ((hR.trans_le z.1.2.2.1).le) _), ofReal_norm]
        exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hz)
          (le_iSup (fun a : Q => ‖g a ω‖ₑ) z)).trans le_add_self
    _ ≤ _ := (eLpNorm_add_le hp₁).trans ((add_le_add hQ hH).trans_eq (by
      have hcp : 0 ≤ c ^ (κ / 4) := Real.rpow_nonneg hc.1.le _
      have hA : 0 ≤ (K * Cq) * √r * c ^ (κ / 4) :=
        mul_nonneg (mul_nonneg (mul_nonneg hK.le hCq.le) (Real.sqrt_nonneg _)) hcp
      have hB : 0 ≤ (K * Ch) * √r * c ^ (κ / 4) :=
        mul_nonneg (mul_nonneg (mul_nonneg hK.le hCh.le) (Real.sqrt_nonneg _)) hcp
      rw [← add_mul, ← ENNReal.ofReal_add hA hB]
      congr 2
      ring))

/-- Internal (#100; H6). The actual rough-start responses have uniform normalized
moments for both full running covariant norms. -/
theorem normalized_rough_restart_moments_internal_thm (S : YMHSetting n 𝔤 V) :
    normalized_rough_restart_moments_internal.{_, _, u} S :=
  normalized_rough_restart_moments_of_weighted_boxes_internal S
    (rough_restart_weighted_box_moments_internal_thm S)

end Assembly

end YangMillsGlobal

end
