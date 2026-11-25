module

public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Section5.WeightedDerivativeMixedNorm
public import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon

import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.InvNorm.RelativeGaugeTemporal
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prescribed admissible horizons for rough Yang–Mills backgrounds

The common flow, perturbation, linear propagation and gauge satisfy the trace,
remainder, spatial curvature and squared-energy estimates of
`Yang-Mills_Global.tex` L6286–6312.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "GaugeMatrixDerivWithinAt" =>
  @HasDerivWithinAt ℝ _ (GaugeMatrixSpace _)
    Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
    (@UniformSpace.toTopologicalSpace _
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _

/-- Internal. The common witnesses and estimates of L6294–6310. -/
@[expose] def RoughAdmissibleWitness (S : YMHSetting n 𝔤 V) (κ C₀ T K C : ℝ)
    (Bs : ℝ → Torus2 → OneFormVal 𝔤) (u₀ : TestDual (OneFormVal 𝔤))
    (B U L : ℝ → Torus2 → OneFormVal 𝔤)
    (g : ℝ → Torus2 → S.G) (g₀ : Torus2 → S.G) : Prop :=
  g 0 = g₀ ∧
  (∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t)) ∧
  (∀ t ∈ Icc 0 T, Tendsto
    (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
    (𝓝[Icc 0 T] t) (𝓝 0)) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
    (Ioc 0 T ×ˢ univ) ∧
  (∀ t ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
    (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (Bs t) (U t) x)) (Ioc 0 T) t) ∧
  (∃ (f : C(Torus2, OneFormVal 𝔤)) (A₀ : TestDual (OneFormVal 𝔤)),
    ⇑f = Bs 0 ∧ IsGaugeActionConn S κ g₀ (torusContinuousTestDual f + u₀) A₀ ∧
    IsYMFlowFrom S κ T A₀ B) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) ∧
  (∀ t ∈ Ioc 0 T, IsSmoothGaugeActionConn S (g t)⁻¹ (B t) (Bs t + U t)) ∧
  IsCovHeatPropagationCurv S S.bracket κ T Bs u₀ L ∧
  (∀ t₀ ∈ Ioc 0 T, covariantHeatJetOrderTwoNormOf S (-κ) t₀ Bs (U - L) ≤
    ENNReal.ofReal (C * K ^ 2 * t₀ ^ ((1 - κ) / 2)) * gronwallPertLoss S C₀ T Bs 2) ∧
  (∀ t ∈ Ioc 0 T, ∀ p : ℝ≥0∞, p = 2 ∨ p = ⊤ →
    let F := fun x => curvature S (Bs t) x 0 1
    let G := fun x => curvature S (B t) x 0 1
    eLpNorm G p volume ≤ eLpNorm F p volume +
      ENNReal.ofReal (C * K * t ^ (-(κ / 2)) * (t ^ (-(1 / 2 : ℝ)) + 1)) ∧
    (∑ i : Fin 2, eLpNorm (covD S.bracket (B t) i G) p volume) ≤
      (∑ i : Fin 2, eLpNorm (covD S.bracket (Bs t) i F) p volume) +
      ENNReal.ofReal (C * K * t ^ (-(κ / 2))) *
        (ENNReal.ofReal (t ^ (-1 : ℝ)) + eLpNorm F p volume)) ∧
  ∀ t ∈ Ioc 0 T,
    let F := fun s x => curvature S (Bs s) x 0 1
    let J := covariantCurl S (Bs t) (L t)
    let Q := fun x => S.bracket (L t x 0) (L t x 1)
    ENNReal.ofReal |(∫ x, ‖curvature S (B t) x 0 1‖ ^ 2) - (∫ x, ‖F t x‖ ^ 2) -
      (∫ x, ‖J x‖ ^ 2) - 2 * (∫ x, inner ℝ (F t x) (J x + Q x))| ≤
      ENNReal.ofReal C * gronwallPertLoss S C₀ T Bs 3 *
        (ENNReal.ofReal (K ^ 2 * t ^ (-κ)) *
          weightedDerivativeMixedNorm S.bracket Bs t 2 2 (fun _ => 1) F 1 +
        ENNReal.ofReal (K ^ 3 * t ^ (-(1 + 3 * κ) / 2)) +
        ENNReal.ofReal (K ^ 3 * t ^ ((1 - 3 * κ) / 2)) * eLpNorm (F t) 2 volume)

private theorem ofReal_sqrt_integral_norm_sq {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E}
    (hf : AEStronglyMeasurable f μ) (hInt : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) = eLpNorm f 2 μ := by
  rw [ofReal_sqrt_integral_eq_lintegral_rpow_half hInt
    (.of_forall fun _ => sq_nonneg _),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

private theorem ofReal_sqrt_curvatureGradient_energy_le
    (S : YMHSetting n 𝔤 V) {t : ℝ} (ht : 0 < t)
    {Bs : ℝ → Torus2 → OneFormVal 𝔤} (hBs : IsYMFlowOn S (Icc 0 t) Bs) :
    let F := fun s x => curvature S (Bs s) x 0 1
    let D := fun s => covariantGradient S.bracket (Bs s) (F s)
    ENNReal.ofReal (Real.sqrt (∫ s in 0..t, ∫ x, ‖D s x‖ ^ 2)) ≤
      weightedDerivativeMixedNorm S.bracket Bs t 2 2 (fun _ => 1) F 1 := by
  intro F D
  let d (i : Fin 2) (s : ℝ) := covD S.bracket (Bs s) i (F s)
  let J (i : Fin 2) (s : ℝ) : ℝ := ∫ x, ‖d i s x‖ ^ 2
  have hF : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2)) (Icc 0 t ×ˢ univ) :=
    contDiffOn_curvature_torusLift S ht (m := ∞) (by simpa using hBs.1) 0 1
  have hd (i : Fin 2) :
      Continuous (fun z : Icc 0 t × Torus2 => d i z.1 z.2) :=
    continuous_torusLift_slab (f := d i)
      (contDiffOn_covD_torusLift S.bracket ht (m := ∞) hBs.1
        (by simpa using hF) i).continuousOn
  have hds (i : Fin 2) {s : ℝ} (hs : s ∈ Icc 0 t) : Continuous (d i s) :=
    (hd i).comp (continuous_const (y := (⟨s, hs⟩ : Icc 0 t)) |>.prodMk continuous_id)
  have hJ (i : Fin 2) : ContinuousOn (J i) (Icc 0 t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun s : Icc 0 t => ∫ x, ‖d i s x‖ ^ 2)
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := (volume : Measure Torus2))
        (s := univ) (f := fun (s : Icc 0 t) x => ‖d i s x‖ ^ 2)
        (show Continuous (fun z : Icc 0 t × Torus2 => ‖d i z.1 z.2‖ ^ 2) from
          (hd i).norm.pow 2) isCompact_univ
  have hJ₀ (i : Fin 2) (s : ℝ) : 0 ≤ J i s := integral_nonneg fun _ => sq_nonneg _
  have hSplit : (∫ s in 0..t, ∫ x, ‖D s x‖ ^ 2) =
      (∫ s in 0..t, J 0 s) + ∫ s in 0..t, J 1 s := by
    rw [← intervalIntegral.integral_add ((hJ 0).intervalIntegrable_of_Icc ht.le)
      ((hJ 1).intervalIntegrable_of_Icc ht.le)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.le] at hs
    have hi (i : Fin 2) : Integrable (fun x => ‖d i s x‖ ^ 2) volume :=
      ((hds i hs).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_add (hi 0) (hi 1)]
    congr 1
    funext x
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rfl
  have hWord (i : Fin 2) : ENNReal.ofReal (Real.sqrt (∫ s in 0..t, J i s)) =
      weightedWordMixedNorm S.bracket Bs t 2 2 (fun _ => 1) F [i] := by
    rw [intervalIntegral.integral_of_le ht.le]
    let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
    let a := fun s => Real.sqrt (J i s)
    have ha (s : ℝ) : ‖a s‖ ^ 2 = J i s := by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hJ₀ i s)]
    have hAi : Integrable (fun s => ‖a s‖ ^ 2) μ := by
      simp_rw [ha]
      exact ((hJ i).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hAc : AEStronglyMeasurable a μ :=
      (((hJ i).sqrt).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    change ENNReal.ofReal (Real.sqrt (∫ s, J i s ∂μ)) = _
    simp_rw [← ha]
    rw [ofReal_sqrt_integral_norm_sq hAc hAi, ← eLpNorm_enorm a hAc]
    unfold weightedWordMixedNorm
    simp only [one_smul, covariantDerivativeWord]
    apply eLpNorm_congr_ae
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    change ‖a s‖ₑ = eLpNorm (d i s) 2 volume
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact ofReal_sqrt_integral_norm_sq (hds i (Ioc_subset_Icc_self hs)).aestronglyMeasurable
      (((hds i (Ioc_subset_Icc_self hs)).norm.pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _))
  rw [hSplit, weightedDerivativeMixedNorm]
  simp only [covariantDerivativeWords, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [← hWord 0, ← hWord 1, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let a := ∫ s in 0..t, J 0 s
  let b := ∫ s in 0..t, J 1 s
  have ha : 0 ≤ a := intervalIntegral.integral_nonneg ht.le fun s _ => hJ₀ 0 s
  have hb : 0 ≤ b := intervalIntegral.integral_nonneg ht.le fun s _ => hJ₀ 1 s
  change Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b
  rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (add_nonneg ha hb)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Internal. L6286–6312 on the little negative Hölder domain. -/
theorem admissible_timescale_general_internal_thm (S : YMHSetting n 𝔤 V) :
  ∀ᶠ C₀ : ℝ in atTop, ∀ κ : ℝ, 0 < κ → κ < 1 / 2 →
  ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℝ), T ∈ Ioc 0 1 →
    ∀ (Bs : ℝ → Torus2 → OneFormVal 𝔤), IsYMFlowOn S (Icc 0 T) Bs →
    ∀ (u₀ : TestDual (OneFormVal 𝔤)), u₀ ∈ negHolderSpace (-κ) →
    ∀ K : ℝ, 1 ≤ K →
    gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤ ENNReal.ofReal c₀ →
    covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K →
    ∃ (B U L : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → S.G) (g₀ : Torus2 → S.G),
      RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀ := by
  let b : ℝ := ‖S.bracket.toContinuousBilinearMap‖
  have hb : 0 ≤ b := norm_nonneg S.bracket.toContinuousBilinearMap
  filter_upwards [eventually_ge_atTop (108 * b)] with C₀ hC₀
  intro κ hκ hκ'
  obtain ⟨c₀, Cstar, Cenergy, hc₀, hc₀₁, hCstar, hCenergy, hSolve⟩ :=
    S.exists_rough_yangMills_on_admissible_horizon_with_gauge_velocity hκ hκ'
  let mass := eLpNorm (fun _ : Torus2 => (1 : ℝ)) 2 volume
  have hmass : mass ≠ ⊤ :=
    ((eLpNorm_const_lt_top_iff (by norm_num) (by simp)).2
      (Or.inr (measure_lt_top _ _))).ne
  let v := max 1 mass.toReal
  have hv : 0 ≤ v := zero_le_one.trans (le_max_left _ _)
  have hvp (p : ℝ≥0∞) (hp : p = 2 ∨ p = ⊤) :
      eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume ≤ ENNReal.ofReal v := by
    rcases hp with rfl | rfl
    · change mass ≤ ENNReal.ofReal v
      exact (ENNReal.ofReal_toReal hmass).ge.trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    · rw [eLpNorm_exponent_top aestronglyMeasurable_const,
        eLpNormEssSup_const _ (NeZero.ne (volume : Measure Torus2))]
      simpa only [enorm_one, ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (le_max_left 1 mass.toReal)
  let Ccurv := 2 * (2 + b) * v
  let Cgrad := 4 * (2 + 4 * b + b ^ 2) * v
  let Cmix := 4 * b
  have hCcurv : 0 ≤ Ccurv := by positivity
  have hCgrad : 0 ≤ Cgrad := by positivity
  have hCmix : 0 ≤ Cmix := by positivity
  let C := 1 + 48 * Cstar + Cenergy + Ccurv + Cgrad + Cmix
  have hC : 0 < C := by positivity
  have hCrem : 48 * Cstar ≤ C := by dsimp only [C]; linarith
  have hC₁ : Ccurv ≤ C := by dsimp only [C]; linarith
  have hC₂ : Cgrad ≤ C := by dsimp only [C]; linarith
  have hC₃ : Cmix ≤ C := by dsimp only [C]; linarith
  have hCe : Cenergy ≤ C := by dsimp only [C]; linarith
  refine ⟨c₀, ⟨hc₀, hc₀₁⟩, C, hC, ?_⟩
  intro T hT Bs hBs u₀ hu₀ K hK hSmall hNorm
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hM₂ := gronwallPertLoss_ne_top_of_isYMFlowOn (C₀ := C₀) S hT.1 hBs
  have hM₃ : gronwallPertLoss S C₀ T Bs 3 ≠ ⊤ := by
    unfold gronwallPertLoss at hM₂ ⊢
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, ← mul_assoc]
    exact ENNReal.mul_ne_top hM₂ (ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, curvNorm_ne_top_of_isYMFlowOn S hT.1 hBs⟩)
  have hSmallReal :
      (gronwallPertLoss S C₀ T Bs 2).toReal * T ^ ((1 - κ) / 2) * K ≤ c₀ := by
    rw [mul_assoc, ← ENNReal.ofReal_le_ofReal_iff hc₀.le,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM₂]
    exact hSmall
  obtain ⟨L, u, g, f, Z, hL, hU, hg, _hEnd, hODE, hHolder, hCont, hYM, hf, hZ,
    hGauge, hRep, _hTrace, _hJets, _hRem, hRemNorm, hCurv, hDirs, hEnergy⟩ :=
    hSolve hT.1 hT.2 hBs hu₀ hC₀ hK hNorm hSmallReal
  let U (t : ℝ) : Torus2 → OneFormVal 𝔤 := u t
  let B (t : ℝ) := S.matrixGaugeActionConn (g t) (Bs t + U t)
  refine ⟨B, U, L, g, g 0, rfl, hHolder, hCont, hg, hODE,
    ⟨f, Z 0, hf, hGauge, hT.1, hYM, Z, hZ, rfl, hRep⟩, hU, ?_, hL, ?_, ?_, ?_⟩
  · intro t ht
    have hgt : IsSmoothGauge S (g t) :=
      contDiff_torus_slice (f := fun s => gaugeMatrix S (g s)) hg ht
    have hinv : S.matrixGaugeActionConn (g t)⁻¹ (B t) = Bs t + U t :=
      S.matrixGaugeActionConn_inv hgt _
    rw [← hinv]
    exact S.isSmoothGaugeActionConn_matrixGaugeActionConn _ (S.isSmoothGauge_inv hgt) _
  · intro t₀ ht₀
    refine (hRemNorm t₀ ht₀).trans ?_
    conv_rhs => rw [← ENNReal.ofReal_toReal hM₂, ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have hr : 0 ≤ t₀ ^ ((1 - κ) / 2) := Real.rpow_nonneg ht₀.1.le _
    calc
      _ = (48 * Cstar) * K ^ 2 * t₀ ^ ((1 - κ) / 2) *
          (gronwallPertLoss S C₀ T Bs 2).toReal := by ring
      _ ≤ _ := by gcongr
  · intro t ht p hp F G
    have hp₁ : 1 ≤ p := hp.elim (fun h => h ▸ by norm_num) (fun h => h ▸ le_top)
    have ht₀ := ht.1
    have hpow (j : ℝ) : t ^ (-((j + κ) / 2)) = t ^ (-(κ / 2)) * t ^ (-(j / 2)) := by
      rw [← Real.rpow_add ht₀]
      congr 1
      ring
    have hpow₁ : t ^ (-((1 + κ) / 2)) = t ^ (-(κ / 2)) * t ^ (-(1 / 2 : ℝ)) :=
      hpow 1
    have hpow₂ : t ^ (-((2 + κ) / 2)) = t ^ (-(κ / 2)) * t ^ (-1 : ℝ) := by
      rw [hpow, show (2 : ℝ) / 2 = 1 by norm_num]
    let N := eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume
    let W := K * t ^ (-(κ / 2))
    have hW : 0 ≤ W := by positivity
    have hValue : ENNReal.ofReal ((2 + b) * (2 * K * t ^ (-((1 + κ) / 2)))) * N ≤
        ENNReal.ofReal (C * K * t ^ (-(κ / 2)) * (t ^ (-(1 / 2 : ℝ)) + 1)) := by
      refine (mul_le_mul_right (hvp p hp) _).trans ?_
      rw [← ENNReal.ofReal_mul' hv, hpow₁]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = Ccurv * W * t ^ (-(1 / 2 : ℝ)) := by dsimp only [Ccurv, W]; ring
        _ ≤ C * W * (t ^ (-(1 / 2 : ℝ)) + 1) := by
          gcongr
          exact le_add_of_nonneg_right zero_le_one
        _ = _ := by dsimp only [W]; ring
    have hDerivative :
        2 * (ENNReal.ofReal ((2 + 4 * b + b ^ 2) * (2 * K * t ^ (-((2 + κ) / 2)))) * N +
            ENNReal.ofReal (b * (2 * K * t ^ (-(κ / 2)))) * eLpNorm F p volume) ≤
          ENNReal.ofReal (C * K * t ^ (-(κ / 2))) *
            (ENNReal.ofReal (t ^ (-1 : ℝ)) + eLpNorm F p volume) := by
      rw [mul_add, mul_add]
      apply add_le_add
      · rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
        refine (mul_le_mul_right (hvp p hp) _).trans ?_
        rw [← ENNReal.ofReal_mul' hv, hpow₂]
        conv_rhs => rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg ht₀.le _)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = Cgrad * W * t ^ (-1 : ℝ) := by dsimp only [Cgrad, W]; ring
          _ ≤ C * W * t ^ (-1 : ℝ) := by gcongr
          _ = _ := by dsimp only [W]; ring
      · rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
        apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = Cmix * W := by dsimp only [Cmix, W]; ring
          _ ≤ C * W := by gcongr
          _ = _ := by dsimp only [W]; ring
    exact ⟨((hCurv t ht).2 p hp₁).1.trans (add_le_add le_rfl hValue),
      (hDirs t ht p hp₁).trans (add_le_add le_rfl hDerivative)⟩
  · intro t ht F J Q
    have ht₀ := ht.1
    have hBs' : IsYMFlowOn S (Icc 0 t) Bs :=
      ⟨hBs.1.mono (prod_mono_left (Icc_subset_Icc_right ht.2)),
        fun s hs => hBs.2 s (interior_mono (Icc_subset_Icc_right ht.2) hs)⟩
    have hGrad := ofReal_sqrt_curvatureGradient_energy_le S ht₀ hBs'
    have hFc : Continuous (F t) := continuous_of_continuous_comp_torusProj
      (contDiff_curvature S (m := 0)
        ((contDiff_torus_slice hBs.1 (Ioc_subset_Icc_self ht)).of_le (by simp)) 0 1).continuous
    have hF₂ := ofReal_sqrt_integral_norm_sq (μ := volume) hFc.aestronglyMeasurable
      ((hFc.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    refine (ENNReal.ofReal_le_ofReal (hEnergy t ht)).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hCenergy ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul hCenergy, ENNReal.ofReal_toReal hM₃,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ K ^ 2 * t ^ (-κ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ K ^ 3 * t ^ ((1 - 3 * κ) / 2)), hF₂]
    exact mul_le_mul'
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCe) _)
      (add_le_add (add_le_add (mul_le_mul_right hGrad _) le_rfl) le_rfl)

end YangMillsGlobal.Proofs

end
