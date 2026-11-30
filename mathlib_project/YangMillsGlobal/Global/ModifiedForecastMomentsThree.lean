/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedForecastMomentsTwo
public import YangMillsGlobal.Heat.CurvatureGradientLocalization
public import YangMillsGlobal.Stochastic.DerivativeCurvatureBandMoments

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import YangMillsGlobal.Global.OrdinaryCertificateSize
import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.Heat.RoughStartScalarDomination
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalCutoffResponse
import YangMillsGlobal.Stochastic.CylindricalTestedKernelRows
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.WindowFieldChaos
import YangMillsGlobal.YMFlow.RoughComparison

/-! # Active forecast energy and the remaining unrestricted forecast estimates -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

private theorem exists_measurable_forecastEnergy (S : YMHSetting n 𝔤 V)
    {X : Type*} [MeasurableSpace X] {A : X → Torus2 → Conn} {H : X → Torus2 → V}
    (hA : Measurable[_, borel Conn] (Function.uncurry A))
    (hH : Measurable[_, borel V] (Function.uncurry H))
    {r γ : ℝ} :
    ∃ K : X → ℝ≥0∞, Measurable K ∧ ∀ x, ContDiff ℝ 1 (A x ∘ torusProj) →
      K x = covEnergy S r γ 3 (A x) (H x) := by
  borelize 𝔤 Conn V
  let A' := CertificateSize.Field.deterministic (Y := Unit) (fun x (_ : ℝ) => A x)
    (hA.comp (measurable_fst.prodMk measurable_snd.snd))
  let pr (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  let c (i : Fin 2) := A'.mapContinuous (pr i) (pr i).continuous
  let atZero (p : X × Torus2) : (X × TestedWienerPath Unit) × ℝ × Torus2 :=
    ((p.1, fun _ => 0), 0, p.2)
  let d (i j : Fin 2) (p : X × Torus2) := ((c j).partial i).value (atZero p).1 0 p.2
  have hAt : Measurable atZero :=
    (measurable_fst.prodMk measurable_const).prodMk (measurable_const.prodMk measurable_snd)
  have hd (i j : Fin 2) : Measurable (d i j) := ((c j).partial i).measured.comp hAt
  let b (p : X × Torus2) := S.bracket (A p.1 p.2 0) (A p.1 p.2 1)
  have hb : Measurable b :=
    ((S.bracket.toContinuousBilinearMap.continuous.comp (pr 0).continuous).clm_apply
      (pr 1).continuous).measurable.comp hA
  let F (p : X × Torus2) := d 0 1 p - d 1 0 p + b p
  have hF : Measurable F := ((hd 0 1).sub (hd 1 0)).add hb
  let K (x : X) := ENNReal.ofReal (∫ y, ‖F (x, y)‖ ^ 2) +
    eLpNorm (H x) 4 volume ^ γ + eLpNorm (H x) (ENNReal.ofReal r) volume ^ (3 : ℝ) + 10
  have hF' : Measurable (fun x => ENNReal.ofReal (∫ y, ‖F (x, y)‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((hF.norm.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hNorm {p : ℝ≥0∞} (hp : p ≠ ⊤) : Measurable (fun x => eLpNorm (H x) p volume) := by
    have hSlice (x : X) : AEStronglyMeasurable (H x) volume :=
      (hH.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    by_cases hz : p = 0
    · simp only [hz, eLpNorm_exponent_zero (hSlice _)]; exact measurable_const
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hz hp (hSlice _)]
    have hF : Measurable (fun z : X × Torus2 => ‖H z.1 z.2‖ₑ ^ p.toReal) :=
      (ENNReal.continuous_rpow_const (y := p.toReal)).measurable.comp hH.enorm
    exact ENNReal.continuous_rpow_const.measurable.comp
      (hF.lintegral_prod_right' (ν := volume))
  have h₄ : Measurable (fun x => eLpNorm (H x) 4 volume ^ γ) :=
    (ENNReal.continuous_rpow_const (y := γ)).measurable.comp (hNorm ENNReal.ofNat_ne_top)
  have hr : Measurable (fun x => eLpNorm (H x) (ENNReal.ofReal r) volume ^ (3 : ℝ)) :=
    (ENNReal.continuous_rpow_const (y := (3 : ℝ))).measurable.comp (hNorm ENNReal.ofReal_ne_top)
  have hK : Measurable K :=
    ((hF'.add h₄).add hr).add measurable_const
  refine ⟨K, hK, fun x hx => ?_⟩
  have hd' (i j : Fin 2) (y : Torus2) :
      d i j (x, y) = torusPartial i (fun z => A x z j) y :=
    (c j).partial_eq rfl i y
      (CertificateSize.differentiableAt_torusLine ((pr j).contDiff.comp hx) i y)
  have hEq (y : Torus2) : F (x, y) = curvature S (A x) y 0 1 := by
    simp only [F, hd', curvature, b]
  have hCurv := eLpNorm_twoFormNorm_curvature_sq S
    ((continuous_curvature_zero_one S hx).norm.pow 2)
  unfold K covEnergy
  simp_rw [hEq, hCurv]

private theorem activeEnergy_bound_of_jet (S : YMHSetting n 𝔤 V)
    {T M Y r γ : ℝ} (hT : T ∈ Ioc 0 1) (hM : 0 < M) (hY : 1 ≤ Y)
    (hr : 1 ≤ r) (hγ : γ ∈ Icc 0 5)
    {B C v : Torus2 → Conn} {Φ : Torus2 → V}
    (hA : ContDiff ℝ 1 ((B + C) ∘ torusProj)) (hvS : ContDiff ℝ 1 (v ∘ torusProj))
    (hΦ : Continuous Φ) (hΦT : ∀ x, ‖Φ x‖ ≤ M * T ^ (-2 : ℝ))
    (hC : ∀ x, ‖C x‖ ≤ M * T ^ (-1 / 2 : ℝ))
    (hF : ∀ x, ‖curvature S (B + C) x 0 1‖ ≤ M * T ^ (-5 / 4 : ℝ))
    (hv : ∀ x, ‖v x‖ ≤ (2 * Y) * T ^ (-1 / 4 : ℝ))
    (hDv : ∀ i : Fin 2, ∀ x, ‖covDOneForm S.bracket B i v x‖ ≤
      (2 * Y) * T ^ (-3 / 4 : ℝ)) :
    let b := ‖S.bracket.toContinuousBilinearMap‖
    let K := 1 + M + 4 * (1 + b * M) + 4 * b
    let N := max 1 ((volume : Measure Torus2) univ).toReal * K
    let G := N ^ 2 + N ^ γ + N ^ (3 : ℝ) + 10
    covEnergy S r γ 3 (B + C + v) Φ ≤
      ENNReal.ofReal (G * T ^ (-10 : ℝ)) * ENNReal.ofReal Y ^ (10 : ℝ) := by
  intro b K N G
  have hT₀ := hT.1.le
  have hY₀ := zero_le_one.trans hY
  have hb : 0 ≤ b := norm_nonneg S.bracket.toContinuousBilinearMap
  have hK : 0 < K := by dsimp only [K]; positivity
  have hN : 0 < N := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hK
  have hY₂ : Y ≤ Y ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hY₀ hY
  have hComp (w : Torus2 → Conn) (h : ContDiff ℝ 1 (w ∘ torusProj)) (i : Fin 2) :
      Differentiable ℝ ((fun y => w y i) ∘ torusProj) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp h).differentiable one_ne_zero
  have hD (i j : Fin 2) (x : Torus2) :
      ‖covD S.bracket (B + C) i (fun y => v y j) x‖ ≤
        (1 + b * M) * (2 * Y) * T ^ (-3 / 4 : ℝ) := by
    rw [covD_add_connection]
    have hBase := (PiLp.norm_apply_le (covDOneForm S.bracket B i v x) j).trans (hDv i x)
    have hAdd : ‖S.bracket (C x i) (v x j)‖ ≤
        b * (M * T ^ (-1 / 2 : ℝ)) * ((2 * Y) * T ^ (-1 / 4 : ℝ)) := by
      refine (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ i).trans (hC x)) hb)
        ((PiLp.norm_apply_le _ j).trans (hv x)) (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add hBase hAdd).trans_eq ?_)
    rw [show (-3 / 4 : ℝ) = -1 / 2 + -1 / 4 by norm_num, Real.rpow_add hT.1]
    ring
  have hP {q : ℝ} (hq : (-2 : ℝ) ≤ q) : T ^ q ≤ T ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 hq
  have hF' (x : Torus2) : ‖curvature S (B + C + v) x 0 1‖ ≤ K * Y ^ 2 * T ^ (-2 : ℝ) := by
    rw [← twoFormNorm_curvature_eq_norm]
    refine (twoFormNorm_curvature_add_le S (hComp _ hA) (hComp _ hvS) (hv x)
      (fun i j => hD i j x)).trans ?_
    rw [twoFormNorm_curvature_eq_norm, mul_pow, ← Real.rpow_natCast (T ^ (-1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hT₀, show (-1 / 4 : ℝ) * (↑(2 : ℕ) : ℝ) = -1 / 2 by norm_num]
    have hScale := Real.rpow_nonneg hT₀ (-2)
    have hYsq : 1 ≤ Y ^ 2 := hY.trans hY₂
    have hCross := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hY₂ (show 0 ≤ 4 * (1 + b * M) by positivity)) hScale
    calc
      _ ≤ (M + 4 * (1 + b * M) * Y + 4 * b * Y ^ 2) * T ^ (-2 : ℝ) := by
        refine (add_le_add (add_le_add ((hF x).trans (mul_le_mul_of_nonneg_left
          (hP (by norm_num)) hM.le)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hP (by norm_num)) (by positivity)) (by norm_num)))
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (hP (by norm_num)) (sq_nonneg _)) hb)).trans_eq (by ring)
      _ ≤ _ := by
        dsimp only [K]
        nlinarith only [hCross, mul_nonneg (mul_nonneg hM.le hScale) (sub_nonneg.mpr hYsq),
          mul_nonneg (sq_nonneg Y) hScale]
  have hK' : M ≤ K := by dsimp only [K]; linarith [mul_nonneg hb hM.le]
  have hK'' : M ≤ K * Y ^ 2 :=
    hK'.trans (le_mul_of_one_le_right hK.le (hY.trans hY₂))
  have hPre := preparedForecastEnergy_le_internal S (mul_pos hK (sq_pos_of_pos
    (zero_lt_one.trans_le hY))) hT hγ hr
    (continuous_curvature_zero_one S (A := B + C + v) (hA.add hvS)) hΦ hF'
    (fun x => (hΦT x).trans (mul_le_mul_of_nonneg_right hK'' (Real.rpow_nonneg hT₀ _)))
  have hPow {q : ℝ} (hq : q ∈ Icc 0 5) : (N * Y ^ 2) ^ q ≤ N ^ q * Y ^ (10 : ℝ) := by
    rw [Real.mul_rpow hN.le (sq_nonneg _), ← Real.rpow_natCast Y 2, ← Real.rpow_mul hY₀]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by
      push_cast; linarith [hq.2])) (Real.rpow_nonneg hN.le _)
  have hOne : 1 ≤ Y ^ (10 : ℝ) := Real.one_le_rpow hY (by norm_num)
  refine hPre.trans ?_
  have hn : max 1 ((volume : Measure Torus2) univ).toReal * (K * Y ^ 2) = N * Y ^ 2 :=
    (mul_assoc _ _ _).symm
  rw [hn, ENNReal.ofReal_rpow_of_nonneg hY₀ (by norm_num : (0 : ℝ) ≤ 10),
    ← ENNReal.ofReal_mul (show 0 ≤ G * T ^ (-10 : ℝ) by dsimp only [G]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.rpow_two (N * Y ^ 2), mul_right_comm G]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hT₀ _)
  dsimp only [G]
  rw [← Real.rpow_two N, add_mul, add_mul, add_mul]
  exact add_le_add (add_le_add (add_le_add (hPow (by norm_num)) (hPow hγ))
    (hPow (by norm_num))) (le_mul_of_one_le_right (by norm_num) hOne)

/-- Internal (#98; J11/E). The fixed active window has the full forecast energy moment. -/
theorem fixedWindowActiveEnergy_moments_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ∃ e > (0 : ℝ), ∀ p : ℝ, 1 ≤ p → ∃ Cp > (0 : ℝ),
        ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
          IsCylindricalWiener 𝓕 P W →
          ∀ {T : ℝ≥0} {χ ρ : ℝ → ℝ} {z : Split 𝔤 V} {d : Prepared S}
            {Bext : ℝ → Torus2 → Conn},
            (T : ℝ) ∈ Ioc 0 e → χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
            IsCapPreparation S C₀ ϰ T z d Bext → PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
            ∀ v : Ω → C(Torus2, Conn),
              (∀ᵐ x ∂P, ∃ U Z U₁, ModWindowData S ϰ T ((T : ℝ) / 2) χ ρ d
                (W x) U Z U₁ (v x)) →
              (∫⁻ x, covEnergy S (rOf ϰ) γ₁ 3 (d.B T + d.C T + v x) (d.H T) ^ p ∂P) ≤
                ENNReal.ofReal (Cp * (T : ℝ) ^ (-10 * p)) := by
  filter_upwards [forecastCarrier_quarterBounds_internal S, ordinaryForecastEndpoint_internal_thm S,
    midpointTransfer_weightedJet_moments_internal.{uLaw} S] with C₀ hCarrier hEndpoint hJet
  filter_upwards [hEndpoint, eventually_forecastMoment_parameters_internal] with γ₀ hEndpoint hReg
  filter_upwards [hEndpoint] with γ₁ hEndpoint
  filter_upwards [hEndpoint] with a hEndpoint
  filter_upwards [hCarrier, hJet, hEndpoint, hReg, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)]
    with ϰ hCarrier hJet hEndpoint hReg hϰ
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hκ : kappaOf ϰ ≤ 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le hϰ₁ (by decide : (64 : ℕ) ≠ 0)).trans (hϰ.2.le.trans (by norm_num))
  have hδ : deltaLossOf ϰ ∈ Icc 0 (1 / 4) :=
    ⟨pow_nonneg hϰ.1.le _,
      (pow_le_of_le_one hϰ.1.le hϰ₁ (by decide : (256 : ℕ) ≠ 0)).trans hϰ.2.le⟩
  obtain ⟨e₀, he₀, M₀, hM₀, hCarrier⟩ := hCarrier hReg.1 hReg.2.1 hReg.2.2 hδ
  obtain ⟨_, _, _, hr, hφ, hγ₁, _, e₁, he₁, M₁, hM₁, hEndpoint⟩ := hEndpoint
  obtain ⟨e₂, he₂, D, hD, hJet⟩ := hJet
  let M := max M₀ M₁
  have hM : 0 < M := hM₀.trans_le (le_max_left _ _)
  have hγ : γ₁ ∈ Icc 0 5 := ⟨by linarith [hγ₁.1], hγ₁.2.le⟩
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let K := 1 + M + 4 * (1 + b * M) + 4 * b
  let N := max 1 ((volume : Measure Torus2) univ).toReal * K
  let G := N ^ 2 + N ^ γ₁ + N ^ (3 : ℝ) + 10
  have hG : 0 < G := by dsimp only [G, N, K, b]; positivity
  refine ⟨min (min e₀ e₁) e₂, lt_min (lt_min he₀ he₁) he₂.1, fun p hp => ?_⟩
  let q := 10 * p
  let A := (D * Real.sqrt q) ^ q
  have hq : 0 < q := by dsimp only [q]; linarith
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨G ^ p * (1 + A), by positivity, ?_⟩
  intro Ω mΩ P hP 𝓕 W hW T χ ρ z d Bext hT hχ hρ hPrep hSlab v hWin
  have hT₂ := hT.2.trans (min_le_right _ _)
  have hT₁ : (T : ℝ) ∈ Ioc 0 1 := ⟨hT.1, hT₂.trans (he₂.2.trans (by norm_num))⟩
  have hT₀ := hT.1.le
  obtain ⟨hC₀, hF₀⟩ := hCarrier hT.1 hT₁.2
    (hT.2.trans ((min_le_left _ _).trans (min_le_left _ _))) hPrep.1 hSlab
  obtain ⟨hSmooth, hH, _, hHB⟩ := hEndpoint (NNReal.coe_pos.mp hT.1)
    (hT.2.trans ((min_le_left _ _).trans (min_le_right _ _))) hPrep.1 hSlab
  have hC (x : Torus2) := (hC₀ x).trans (mul_le_mul_of_nonneg_right (le_max_left M₀ M₁)
    (Real.rpow_nonneg hT₀ _))
  have hF (x : Torus2) := (hF₀ x).trans (mul_le_mul_of_nonneg_right (le_max_left M₀ M₁)
    (Real.rpow_nonneg hT₀ _))
  have hHB' (x : Torus2) : ‖d.H T x‖ ≤ M * (T : ℝ) ^ (-2 : ℝ) :=
    (hHB x).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hT.1 hT₁.2 (by linarith)) hM₁.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right M₀ M₁) (Real.rpow_nonneg hT₀ _)))
  obtain ⟨X, hX, hBounds, hPoint⟩ := hJet hW ⟨hT.1, hT₂⟩
    hχ hρ hPrep.1 hPrep.2.1 hPrep.2.2.1 hPrep.2.2.2
  let w := ENNReal.ofReal ((T : ℝ) ^ (-(kappaOf ϰ / 5)))
  have hw : 1 ≤ w := by
    have hNeg : -(kappaOf ϰ / 5) ≤ 0 :=
      neg_nonpos.mpr (div_nonneg (pow_nonneg hϰ.1.le _) (by norm_num))
    simpa only [Real.rpow_zero, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT.1 hT₁.2 hNeg)
  let Z (x : Ω) := w * X x
  have hZ : AEMeasurable Z P := aemeasurable_const.mul hX
  have hZq : AEMeasurable (fun x => Z x ^ q) P :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hZ
  have hInt : (∫⁻ x, Z x ^ q ∂P) ≤ ENNReal.ofReal A := by
    have hNorm : eLpNorm Z (ENNReal.ofReal q) P ≤ ENNReal.ofReal (D * Real.sqrt q) :=
      hBounds q (by dsimp only [q]; linarith)
    have hEq : (∫⁻ x, Z x ^ q ∂P) = eLpNorm Z (ENNReal.ofReal q) P ^ q := by
      rw [eLpNorm_eq_eLpNorm' (by simpa using hq) ENNReal.ofReal_ne_top
        hZ.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
      simpa only [enorm_eq_self] using (lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := Z) (μ := P) hq)
    rw [hEq]
    exact (ENNReal.rpow_le_rpow hNorm hq.le).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le)
  have hFin : ∀ᵐ x ∂P, Z x ≠ ⊤ := by
    filter_upwards [ae_lt_top' hZq (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hInt)] with x hx he
    rw [he, ENNReal.top_rpow_of_pos hq] at hx
    exact (lt_irrefl _ hx).elim
  let Q := ENNReal.ofReal ((G * (T : ℝ) ^ (-10 : ℝ)) ^ p)
  have hMoment : (fun x => covEnergy S (rOf ϰ) γ₁ 3 (d.B T + d.C T + v x) (d.H T) ^ p)
      ≤ᵐ[P] fun x => Q * (1 + Z x ^ q) := by
    filter_upwards [hPoint, hWin, hFin] with x hx ⟨U, H, U₁, hWin⟩ hFin
    obtain ⟨_, f, hf, hEq⟩ := hWin.2.2 (half_pos hT.1)
    have hJ (i : Fin 2) (y : Torus2) := hx hWin.1 hf i y
    simp only [hEq] at hJ
    have hZx : X x ≤ Z x := le_mul_of_one_le_left' hw
    let Y := max 1 (Z x).toReal
    have hY : 1 ≤ Y := le_max_left _ _
    have hZY : (Z x).toReal ≤ Y := le_max_right _ _
    have hv (y : Torus2) : ‖v x y‖ ≤ (2 * Y) * (T : ℝ) ^ (-1 / 4 : ℝ) := by
      have h := (hJ 0 y).1.trans hZx
      rw [← ofReal_norm] at h
      refine (forecast_jet_unweight_internal hT₁ (norm_nonneg (v x y))
        (show kappaOf ϰ / 2 ≤ 1 / 4 by linarith) (by norm_num) hFin h).trans ?_
      simpa only [neg_div] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hZY (show (0 : ℝ) ≤ 2 by norm_num))
        (Real.rpow_nonneg hT₀ (-1 / 4))
    have hDv (i : Fin 2) (y : Torus2) :
        ‖covDOneForm S.bracket (d.B T) i (v x) y‖ ≤ (2 * Y) * (T : ℝ) ^ (-3 / 4 : ℝ) := by
      have h := (hJ i y).2.trans hZx
      rw [← ofReal_norm] at h
      refine (forecast_jet_unweight_internal hT₁ (norm_nonneg (covDOneForm S.bracket
        (d.B T) i (v x) y)) (show (1 + kappaOf ϰ) / 2 ≤ 3 / 4 by linarith)
        (by norm_num) hFin h).trans ?_
      simpa only [neg_div] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hZY (show (0 : ℝ) ≤ 2 by norm_num))
        (Real.rpow_nonneg hT₀ (-3 / 4))
    have hvS := forecast_transfer_smooth_internal hWin (half_pos hT.1) (half_lt_self hT.1)
    have hEnergy := activeEnergy_bound_of_jet S (r := rOf ϰ) (B := d.B T) (C := d.C T)
      (v := v x) (Φ := d.H T) hT₁ hM hY (by linarith) hγ
      (hSmooth.of_le (by simp)) hvS
      (continuous_of_continuous_comp_torusProj hH.continuous) hHB' hC hF hv hDv
    have hYT : ENNReal.ofReal Y ^ q ≤ 1 + Z x ^ q := by
      dsimp only [Y]
      rw [ENNReal.ofReal_max, ENNReal.ofReal_one, ENNReal.ofReal_toReal hFin]
      rcases le_total 1 (Z x) with h | h
      · rw [max_eq_right h]; exact le_add_self
      · rw [max_eq_left h, ENNReal.one_rpow]; exact le_self_add
    refine (ENNReal.rpow_le_rpow hEnergy (zero_le_one.trans hp)).trans ?_
    change (ENNReal.ofReal (G * (T : ℝ) ^ (-10 : ℝ)) * ENNReal.ofReal Y ^ (10 : ℝ)) ^ p ≤ _
    rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hp), ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hG.le (Real.rpow_nonneg hT₀ _))
        (zero_le_one.trans hp)]
    exact mul_le_mul_right hYT _
  refine (lintegral_mono_ae hMoment).trans ?_
  have hSum : AEMeasurable (fun x => 1 + Z x ^ q) P := aemeasurable_const.add hZq
  rw [lintegral_const_mul'' Q hSum, lintegral_add_left (f := fun _ : Ω => (1 : ℝ≥0∞))
    measurable_const, lintegral_const, measure_univ, mul_one]
  refine (mul_le_mul_right (add_le_add_right hInt 1) Q).trans_eq ?_
  dsimp only [Q]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hA,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hG.le (Real.rpow_nonneg hT₀ _)) _),
    Real.mul_rpow hG.le (Real.rpow_nonneg hT₀ _), ← Real.rpow_mul hT₀]
  congr 1
  ring

private theorem active_half_eq {ϰ a ε δ γ₀ : ℝ} {S : YMHSetting n 𝔤 V}
    (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients) (b : RestartState S ϰ a ε δ γ₀)
    (h : plannedHalf D k b ≠ 0) :
    plannedHalf D k b = stateCap S ϰ a ε δ γ₀ b / 2 := by
  dsimp only [plannedHalf, halfDelay] at h ⊢
  split_ifs at h ⊢
  · rfl
  · exact (h rfl).elim

/-- Internal (#98; J11/E). The active forecast energy has its unrestricted moment
at the incoming history, including samples with a shortened actual lifetime. -/
theorem activeForecastEnergy_moments_internal (S : YMHSetting n 𝔤 V) :
    ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ e > (0 : ℝ), ∀ p : ℝ, 1 ≤ p → ∃ Cp > (0 : ℝ), ∀ ρ ∈ mollifierClass,
      ∀ {ε δ Krough : ℝ} {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
        {E : Set (Input S ϰ a ε δ γ₀)}, ε ∈ Ioc 0 e → k.γ₁ = γ₁ →
        OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
        ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
          IsCylindricalWiener 𝓕 P W →
          ∀ {b₀ : RestartState S ϰ a ε δ γ₀} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕},
            RunData D k χ ρ P 𝓕 W b₀ R → ∀ m : ℕ,
            let j := m + 1
            condLExp (R.G m) P ((R.active D k j).indicator (fun x => R.XstarENN D k W j x ^ p))
              ≤ᵐ[P] (R.active D k j).indicator
                (fun x => ENNReal.ofReal (Cp * R.T j x ^ (-10 * p))) := by
  classical
  intro χ hχ
  filter_upwards [fixedWindowActiveEnergy_moments_internal.{uLaw} S] with C₀ hMoment
  filter_upwards [hMoment] with γ₀ hMoment
  filter_upwards [hMoment] with γ₁ hMoment
  filter_upwards [hMoment] with a hMoment
  filter_upwards [hMoment, exists_forecastTransfer_kernel_internal.{uLaw} S χ hχ]
    with ϰ hMoment hKernel
  obtain ⟨e₀, he₀, hKernel⟩ := hKernel
  obtain ⟨e₁, he₁, hMoment⟩ := hMoment
  refine ⟨min e₀ e₁, lt_min he₀.1 he₁, ?_⟩
  intro p hp
  obtain ⟨Cp, hCp, hMoment⟩ := hMoment p hp
  refine ⟨Cp, hCp, ?_⟩
  intro ρ hρ ε δ Krough D k E hε hγ hOrd Ω mΩ P hP 𝓕 W hW b₀ R hR m
  borelize Conn C(Torus2, Conn) V
  obtain ⟨v, hvM, hvLaw⟩ := hKernel ρ hρ ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ hOrd
  obtain ⟨hSections, hDiag⟩ := hvLaw hW
  let B := RestartState S ϰ a ε δ γ₀
  let T := stateCap S ϰ a ε δ γ₀
  let X := (B × ℝ≥0) × TestedWienerPath Noise
  let A (b : B) := (D.base.plan b).B (T b) + (D.base.plan b).C (T b)
  let H (b : B) := (D.base.plan b).H (T b)
  have hData (b : B) := hOrd.2.2.2.1 b
  have hPrep (b : B) : IsPrepared S ϰ (T b) b.val.1 (D.base.plan b) := (hData b).1.1
  have hT : Measurable T := ordinaryRestart_measurableCap_internal hOrd.1 hPrep
  have hCap (b : B) : (T b : ℝ) ∈ Ioc 0 e₁ :=
    ordinaryRestart_preparedCap_range_internal ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ b (hPrep b)
  have hAS (b : B) : ContDiff ℝ 1 (A b ∘ torusProj) := by
    obtain ⟨_, _, _, _, _, _, _, _, hFlow, _, _, _, hSol, _⟩ := hPrep b
    have hAt : (T b : ℝ) ∈ Ioc 0 (T b : ℝ) := ⟨(hCap b).1, le_rfl⟩
    exact ((contDiff_torusLift_slice hFlow.1.2.1.1 hAt).add
      (contDiff_torusLift_slice hSol.2.1.1 hAt)).of_le (by simp)
  let q (x : X × Torus2) := (x.1.1.1, (T x.1.1.1 : ℝ), x.2)
  have hq : Measurable q := measurable_fst.fst.fst.prodMk
    ((hT.coe_nnreal_real.comp measurable_fst.fst.fst).prodMk measurable_snd)
  have hAM : Measurable (Function.uncurry (fun x : X => A x.1.1)) :=
    ((hOrd.1.2.1 Prepared.B (Or.inr (Or.inl rfl))).comp hq).add
      ((hOrd.1.2.1 Prepared.C (Or.inr (Or.inr rfl))).comp hq)
  have hHM : Measurable (Function.uncurry (fun x : X => H x.1.1)) := hOrd.1.2.2.1.comp hq
  have hvM' : Measurable (Function.uncurry (fun x : X => ⇑(v x))) := by
    refine (measurable_uncurry_of_continuous_of_measurable
      (u := fun y x => v x y) (fun x => (v x).continuous) ?_).comp measurable_swap
    intro y
    exact (continuous_eval_const y).measurable.comp hvM
  obtain ⟨K, hK, hKval⟩ := exists_measurable_forecastEnergy S
    (A := fun x : X => A x.1.1 + v x) (r := rOf ϰ) (γ := γ₁) (hAM.add hvM') hHM
  let J (x : X) := if x.1.2 = 0 then 0 else K x ^ p
  have hJ : Measurable J :=
    Measurable.ite (measurableSet_eq_fun measurable_fst.snd measurable_const) measurable_const
      ((ENNReal.continuous_rpow_const (y := p)).measurable.comp hK)
  let θ (x : Ω) := (R.state m x, plannedHalf D k (R.state m x))
  have hθ : Measurable[R.G m] θ := ((hR.2.2.2.1 m).1).prodMk (hR.2.2.2.1 m).2.2.1
  have hEq : (R.active D k (m + 1)).indicator (fun x => R.XstarENN D k W (m + 1) x ^ p) =ᵐ[P]
      fun x => J (θ x, testedWienerPath (shiftNoise W (R.t m)) x) := by
    filter_upwards [hDiag hR m, hR.2.2.2.2 m] with x hd hx
    let b := R.state m x
    let s := plannedHalf D k b
    let i : X := (θ x, testedWienerPath (shiftNoise W (R.t m)) x)
    by_cases hs : s = 0
    · have hOff : x ∉ R.active D k (m + 1) := fun h => h hs
      rw [indicator_of_notMem hOff]
      change 0 = if s = 0 then 0 else K i ^ p
      rw [ite_eq_left hs]
    · have hActive : x ∈ R.active D k (m + 1) := hs
      have hPos : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
      have hHalf : (s : ℝ) = (T b : ℝ) / 2 := by
        rw [show s = T b / 2 from active_half_eq D k b hs, NNReal.coe_div, NNReal.coe_two]
      have hLt : (s : ℝ) < T b := hHalf ▸ half_lt_self (hCap b).1
      have hvs : ContDiff ℝ 1 (⇑(v i) ∘ torusProj) := by
        rw [← hd]
        exact forecast_transfer_smooth_internal hx.2.2.2.2.2.1 hPos hLt
      rw [indicator_of_mem hActive]
      change covEnergy S (rOf ϰ) k.γ₁ 3 (A b + D.transfer (R.runInput W m x)) (H b) ^ p = _
      rw [hγ, hd]
      change _ = if s = 0 then 0 else K i ^ p
      rw [ite_eq_right hs, hKval i ((hAS b).add hvs)]
  refine (condLExp_congr_ae (mΩ := R.G m) hEq).le.trans
    ((forecast_condLExp_eq_incoming_integral_internal hW hR m hθ hJ).le.trans ?_)
  exact Eventually.of_forall fun x => by
    let b := R.state m x
    let s := plannedHalf D k b
    let g (y : TestedWienerPath Noise) := J (θ x, y)
    have hg : Measurable g := hJ.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ y, g y ∂P.map (testedWienerPath W)) ≤ (R.active D k (m + 1)).indicator _ x
    rw [lintegral_map hg hW.measurable_testedWienerPath]
    by_cases hs : s = 0
    · have hOff : x ∉ R.active D k (m + 1) := fun h => h hs
      rw [indicator_of_notMem hOff]
      change (∫⁻ y, (if s = 0 then 0 else K ((b, s), testedWienerPath W y) ^ p) ∂P) ≤ 0
      simp only [ite_eq_left hs, lintegral_zero, le_refl]
    have hAct : x ∈ R.active D k (m + 1) := hs
    rw [indicator_of_mem hAct]
    have hDelay : ((min s (T b / 2) : ℝ≥0) : ℝ) = (T b : ℝ) / 2 := by
      rw [show s = T b / 2 from active_half_eq D k b hs, min_self, NNReal.coe_div, NNReal.coe_two]
    let v₀ (y : Ω) := v ((b, s), testedWienerPath W y)
    have hSection := hSections b s
    change ∀ᵐ y ∂P, ∃ U Z U₁, ModWindowData S ϰ (T b) (min s (T b / 2) : ℝ≥0)
      χ ρ (D.base.plan b) (W y) U Z U₁ (v₀ y) at hSection
    have hAt : ∀ᵐ y ∂P, ∃ U Z U₁, ModWindowData S ϰ (T b) ((T b : ℝ) / 2)
        χ ρ (D.base.plan b) (W y) U Z U₁ (v₀ y) := by
      simpa only [hDelay] using hSection
    have hInt : (fun y => J (θ x, testedWienerPath W y)) =ᵐ[P] fun y =>
        covEnergy S (rOf ϰ) γ₁ 3 (A b + v₀ y) (H b) ^ p := by
      filter_upwards [hAt] with y ⟨U, Z, U₁, hWin⟩
      have hts := (hCap b).1
      have hvs := forecast_transfer_smooth_internal hWin (half_pos hts) (half_lt_self hts)
      have hK' := hKval ((b, s), testedWienerPath W y) ((hAS b).add hvs)
      change (if s = 0 then 0 else K ((b, s), testedWienerPath W y) ^ p) = _
      rw [ite_eq_right hs, hK']
    change (∫⁻ y, J (θ x, testedWienerPath W y) ∂P) ≤ _
    rw [lintegral_congr_ae hInt]
    exact hMoment hW (hCap b) hχ hρ (hData b).1 (hData b).2.1 v₀ hAt


/-- Internal (#98; TeX J11/E). A heat-kernel majorant on a fixed forcing
window gives the logarithmic Gaussian point moment for either component across a jump. -/
theorem exists_forecastGaussian_window_moments_internal :
    ∃ C > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {W' : Ω → ℝ → TestDual E} (hW' : IsCylindricalWiener 𝓕 P W')
      {u v t G : ℝ}, 0 ≤ u → u < v → v < t → t - u ≤ 2 → 0 ≤ G →
      ∀ (x : Torus2) (K : ℝ → Torus2 → E →L[ℝ] E),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
          (Ioo u v ×ˢ univ) →
        (∀ s ∈ Ioo u v, ∀ y, ‖K s y‖ ≤ G * torusHeatKernel (t - s) (x - y)) →
        ∃ F : Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E,
          (∀ j, (F j : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            cylindricalKernelRowOn K j u v) ∧
          Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
              noisePathIntegral (W' sample) K w.1 w.2 - hW'.cylindricalVectorIntegral F sample) 2 P)
            ((𝓝[>] u) ×ˢ (𝓝[<] v)) (𝓝 0) ∧
          ∀ p : ℝ, 2 ≤ p → eLpNorm (hW'.cylindricalVectorIntegral F) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (Real.sqrt p * (Real.sqrt (2 * (Module.finrank ℝ E : ℝ)) * G *
              Real.sqrt (C * min (Real.log ((t - u) / (t - v))) ((v - u) / (t - v))))) := by
  obtain ⟨C, hC, hDiag⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ 𝓕 E _ _ _ W' hW' u v t G hu huv hvt ht hG x K hSmooth hBound
  let K₀ (s : ℝ) (y : Torus2) := if s ∈ Ioo u v then K s y else 0
  have heq (s : ℝ) (hs : s ∈ Ioo u v) (y : Torus2) : K₀ s y = K s y := ite_eq_left hs
  have hCont (s : ℝ) (hs : s ∈ Ioc u v) : Continuous (K₀ s) := by
    by_cases hs' : s ∈ Ioo u v
    · rw [show K₀ s = K s from funext (heq s hs')]
      apply torusProj_isOpenQuotientMap.continuous_comp_iff.mp
      exact hSmooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hs', mem_univ _⟩)
    · simpa only [K₀, ite_eq_right hs'] using (continuous_const (y := (0 : E →L[ℝ] E)))
  have hBound₀ (s : ℝ) (hs : s ∈ Ioc u v) (y : Torus2) :
      ‖K₀ s y‖ ≤ G * torusHeatKernel (t - s) (x - y) := by
    by_cases hs' : s ∈ Ioo u v
    · rw [heq s hs' y]
      exact hBound s hs' y
    · simpa only [K₀, ite_eq_right hs', norm_zero] using
        mul_nonneg hG (torusHeatKernel_pos (sub_pos.mpr (hs.2.trans_lt hvt)) (x - y)).le
  have hMass (s : ℝ) (hs : s ∈ Ioc u v) :
      (∫ y, ‖K₀ s y‖ ^ 2) ≤ (G ^ 2 * C) * (t - s)⁻¹ := by
    have hLag : 0 < t - s := sub_pos.mpr (hs.2.trans_lt hvt)
    have hHeat : Continuous (fun y => torusHeatKernel (t - s) (x - y)) :=
      (continuous_torusHeatKernel hLag).comp (continuous_const.sub continuous_id)
    calc
      _ ≤ ∫ y, (G * torusHeatKernel (t - s) (x - y)) ^ 2 :=
        integral_mono (integrable_of_continuous_torus ((hCont s hs).norm.pow 2))
          (integrable_of_continuous_torus ((continuous_const.mul hHeat).pow 2))
          (fun y => pow_le_pow_left₀ (norm_nonneg _) (hBound₀ s hs y) 2)
      _ = G ^ 2 * torusHeatKernel (2 * (t - s)) 0 := by
        simp_rw [mul_pow, integral_const_mul, Proofs.integral_torusHeatKernel_sub_sq hLag x]
      _ ≤ G ^ 2 * (C / (t - s)) := mul_le_mul_of_nonneg_left
        (hDiag _ hLag ((sub_le_sub_left hs.1.le t).trans ht)) (sq_nonneg _)
      _ = _ := by rw [div_eq_mul_inv, mul_assoc]
  obtain ⟨M, hM⟩ := exists_bound_torusHeatKernel_positive_lag (b := t - u) (sub_pos.mpr hvt)
  have hUniform (s : ℝ) (hs : s ∈ Ioo u v) (y : Torus2) : ‖K s y‖ ≤ G * (M : ℝ) :=
    (hBound s hs y).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hM _ ⟨sub_le_sub_left hs.2.le _, sub_le_sub_left hs.1.le _⟩ _)) hG)
  obtain ⟨F, hF, hLimit⟩ :=
    hW'.exists_tendsto_eLpNorm_noisePathIntegral_window hu huv hSmooth hUniform
  have hLog : 0 ≤ Real.log ((t - u) / (t - v)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hvt)).mpr (by linarith))
  have hMin : min (Real.log ((t - u) / (t - v))) ((v - u) / (t - v)) =
      Real.log ((t - u) / (t - v)) := min_eq_left (log_terminalLag_le_length_div huv.le hvt)
  have hRow (j : Fin (Module.finrank ℝ E)) :
      ‖F j‖ ^ 2 ≤ G ^ 2 * C * Real.log ((t - u) / (t - v)) := by
    have hlint := lintegral_enorm_sq_cylindricalKernelRowOn_le_log K₀ j huv.le hvt
      (mul_nonneg (sq_nonneg G) hC.le)
      (fun s hs => integrable_of_continuous_torus ((hCont s hs).norm.pow 2)) hMass
    have hAe : cylindricalKernelRowOn K j u v =ᵐ[volume] cylindricalKernelRowOn K₀ j u v := by
      have hEnd : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)), z.1 ≠ v := by
        rw [Measure.volume_eq_prod]
        exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ v by
          simp [ae_iff, measure_singleton])
      filter_upwards [hEnd] with z hz
      by_cases hz' : z ∈ Prod.fst ⁻¹' Ioc u v
      · have hInside : z.1 ∈ Ioo u v := ⟨hz'.1, lt_of_le_of_ne hz'.2 hz⟩
        simp only [cylindricalKernelRowOn, indicator_of_mem hz', cylindricalKernelRow_eq_adjoint,
          heq z.1 hInside]
      · simp only [cylindricalKernelRowOn, indicator_of_notMem hz']
    exact norm_sq_lagBandClosure_le_of_lintegral ((hF j).trans hAe)
      (mul_nonneg (mul_nonneg (sq_nonneg G) hC.le) hLog) hlint
  refine ⟨F, hF, hLimit, fun p hp => (hW'.eLpNorm_cylindricalVectorIntegral_le_of_cutoffRows
    F hp hRow).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  calc
    _ ≤ Real.sqrt ((p * (2 * (Module.finrank ℝ E : ℝ))) *
        (G ^ 2 * C * Real.log ((t - u) / (t - v)))) := by
      apply Real.sqrt_le_sqrt
      rw [show p * (2 * (Module.finrank ℝ E : ℝ)) = (2 * p) * Module.finrank ℝ E by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (sq_nonneg G) hC.le) hLog)
    _ = _ := by
      rw [hMin, Real.sqrt_mul (by positivity : 0 ≤ p * (2 * (Module.finrank ℝ E : ℝ))),
        Real.sqrt_mul (by positivity : 0 ≤ p), mul_assoc (G ^ 2),
        Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq hG, mul_assoc, mul_assoc]

private theorem forecast_log_quarter {x : ℝ} (hx : 0 < x) :
    Real.log (1 + x) ≤ 8 * x ^ (1 / 4 : ℝ) := by
  by_cases h : x ≤ 1
  · have hLog : Real.log (1 + x) ≤ x := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by positivity)]
    refine hLog.trans ((?_ : x ≤ x ^ (1 / 4 : ℝ)).trans ?_)
    · conv_lhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_ge hx h (by norm_num)
    · exact le_mul_of_one_le_left (Real.rpow_nonneg hx.le _) (by norm_num)
  · have h₂ : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ 2 by norm_num) (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    calc
      _ ≤ (1 + x) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
        Real.log_le_rpow_div (by positivity) (by norm_num)
      _ ≤ (2 * x) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity)
          (by linarith [le_of_not_ge h]) (by norm_num)) (by norm_num)
      _ = ((2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) * 4 := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]; ring
      _ ≤ _ := by
        have h' := mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hx.le (1 / 4))
        linarith

private theorem forecast_scaled_windowLog {T t α : ℝ} (hT : T ∈ Ioc 0 1)
    (ht : 0 < t) (hα : α ≤ 1 / 8) :
    T ^ (-α) * Real.sqrt (Real.log (1 + T / t)) ≤
      Real.sqrt 8 * t ^ (-1 / 8 : ℝ) := by
  have hx := div_pos hT.1 ht
  have hLog := Real.sqrt_le_sqrt (forecast_log_quarter hx)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_eq_rpow ((T / t) ^ (1 / 4 : ℝ)),
    ← Real.rpow_mul hx.le, show (1 / 4 : ℝ) * (1 / 2 : ℝ) = 1 / 8 by norm_num] at hLog
  have hExp : T ^ (1 / 8 - α) ≤ 1 :=
    Real.rpow_le_one hT.1.le hT.2 (sub_nonneg.mpr hα)
  calc
    _ ≤ T ^ (-α) * (Real.sqrt 8 * (T / t) ^ (1 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hLog (Real.rpow_nonneg hT.1.le _)
    _ = T ^ (1 / 8 - α) * (Real.sqrt 8 * t ^ (-1 / 8 : ℝ)) := by
      rw [Real.div_rpow hT.1.le ht.le, Real.rpow_sub hT.1,
        show (-1 / 8 : ℝ) = -(1 / 8) by norm_num,
        Real.rpow_neg ht.le, Real.rpow_neg hT.1.le]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hExp

/-- Internal (#98; J11/E). For a positive-lag heat majorant, the incoming
window loss is absorbed by the time ratio in the variance. This applies to
both the connection and the Higgs value rows. -/
theorem exists_forecastGaussian_scaled_value_moments_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ C > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {W : Ω → ℝ → TestDual E}, IsCylindricalWiener 𝓕 P W →
      ∀ {s T t G α β : ℝ}, 0 ≤ s → s < T → T ≤ 1 →
      t ∈ Ioc 0 1 → 0 ≤ G → α ≤ 1 / 8 → β ≤ 1 / 8 →
      ∀ (x : Torus2) (K : ℝ → Torus2 → E →L[ℝ] E),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
          (Ioo s T ×ˢ univ) →
        (∀ r ∈ Ioo s T, ∀ y,
          ‖K r y‖ ≤ (G * T ^ (-α) * t ^ (-β)) * torusHeatKernel (T + t - r) (x - y)) →
        ∀ g : Ω → E,
          Tendsto (fun q : ℝ × ℝ => eLpNorm (fun sample =>
            noisePathIntegral (W sample) K q.1 q.2 - g sample) 2 P)
            ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0) →
          ∀ p ≥ (2 : ℝ), eLpNorm g (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (C * G * Real.sqrt p * t ^ (-1 / 4 : ℝ)) := by
  obtain ⟨L, hL, hGaussian⟩ := exists_forecastGaussian_window_moments_internal.{uLaw}
  let D := Real.sqrt (2 * (Module.finrank ℝ E : ℝ)) * Real.sqrt L
  refine ⟨1 + D * Real.sqrt 8, by dsimp only [D]; positivity, ?_⟩
  intro Ω mΩ P _ 𝓕 W hW s T t G α β hs hsT hT ht hG hα hβ x K hK hBound g hlim p hp
  have hT' : T ∈ Ioc 0 1 := ⟨hs.trans_lt hsT, hT⟩
  have hCut : 0 ≤ G * T ^ (-α) * t ^ (-β) :=
    mul_nonneg (mul_nonneg hG (Real.rpow_nonneg hT'.1.le _)) (Real.rpow_nonneg ht.1.le _)
  obtain ⟨F, _, hLim, hMom⟩ := hGaussian hW hs hsT
    (lt_add_of_pos_right T ht.1) (by linarith [ht.2]) hCut x K hK hBound
  have hEq : g =ᵐ[P] hW.cylindricalVectorIntegral F :=
    tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hlim)
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hLim)
  rw [eLpNorm_congr_ae hEq]
  have hRat : (T + t - s) / (T + t - T) ≤ 1 + T / t := by
    rw [add_sub_cancel_left, show T + t - s = t + (T - s) by ring, add_div, div_self ht.1.ne']
    exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_self _ hs) ht.1.le) 1
  have hLog := Real.log_le_log (div_pos (by linarith [ht.1]) (by linarith [ht.1])) hRat
  have hRt : t ^ (-β) * t ^ (-1 / 8 : ℝ) ≤ t ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_add ht.1]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
  refine (hMom p hp).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ Real.sqrt p * (Real.sqrt (2 * (Module.finrank ℝ E : ℝ)) *
        (G * T ^ (-α) * t ^ (-β)) * (Real.sqrt L * Real.sqrt (Real.log (1 + T / t)))) := by
      rw [← Real.sqrt_mul hL.le]
      gcongr
      exact (min_le_left _ _).trans hLog
    _ = (D * G * Real.sqrt p * t ^ (-β)) *
        (T ^ (-α) * Real.sqrt (Real.log (1 + T / t))) := by dsimp only [D]; ring
    _ ≤ (D * G * Real.sqrt p * t ^ (-β)) * (Real.sqrt 8 * t ^ (-1 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left (forecast_scaled_windowLog hT' ht.1 hα)
        (mul_nonneg (by dsimp only [D]; positivity) (Real.rpow_nonneg ht.1.le _))
    _ = (D * Real.sqrt 8 * G * Real.sqrt p) * (t ^ (-β) * t ^ (-1 / 8 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hG) (Real.sqrt_nonneg _))
      hRt (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg ht.1.le _))
      (by dsimp only [D]; positivity)

local notation "ConnKernel" => (ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn)

/-- Internal (#98; J11/E). At positive outgoing lag, the connection gradient
has a crude Gaussian moment from the curvature growth factors of the fixed
flows. The bound uses the sum of the source and outgoing lags. -/
theorem exists_firstForecast_gradientMoments_of_growth_internal (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {W : Ω → ℝ → TestDual Conn}, IsCylindricalWiener 𝓕 P W →
      ∀ {s T t α β M : ℝ}, 0 ≤ s → s < T → T ≤ 1 / 128 → t ∈ Ioc 0 (1 / 128) →
      α ≤ 1 / 8 → β ≤ 1 / 8 → 0 ≤ M →
      ∀ {Bm Bp : ℝ → Torus2 → Conn} {qm qp Q : ConnKernel}
        {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn},
      IsYMFlowOn S (Ioc s T) Bm → IsYMFlowOn S (Icc T (s + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (T - s) (fun r => Bm (s + r)) qm →
      IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => Bp (T + r)) qp →
      (∀ τ ∈ Ioc T (s + 2), ∀ x y,
        Tendsto (fun r => qp r y (τ - T) x) (𝓝[>] 0) (𝓝 (Kp τ x y))) →
      (∀ r ∈ Ioo s T, ∀ y, ∀ τ ∈ Ioc T (s + 2), ∀ x,
        Q r y τ x = ∫ z, (Kp τ x z).comp (qm (r - s) y (T - s) z)) →
      (∀ r ∈ Ioo s T, Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
          ((∫ w in r..T, ⨆ y : Torus2, ‖curvature S (Bm w) y 0 1‖) +
            ∫ w in T..(T + t), ⨆ y : Torus2, ‖curvature S (Bp w) y 0 1‖)) *
          (1 + weightedCurvatureGradient01L1 S S.bracket Bp (T + t / 2) (T + t)) ≤
        M * (T ^ (-α) * t ^ (-β))) →
      ∀ (x : Torus2) (i : Fin 2) (g : Ω → Conn),
        Tendsto (fun q : ℝ × ℝ => eLpNorm (fun sample =>
          noisePathIntegral (W sample) (fun r y =>
            curvatureTerminalGradientKernel S Bp Q i r y (T + t) x) q.1 q.2 - g sample) 2 P)
          ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0) →
        ∀ p : ℝ, 2 ≤ p → eLpNorm g (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * M * Real.sqrt p * t ^ (-3 / 4 : ℝ)) := by
  obtain ⟨L, hL, hGaussian⟩ := exists_forecastGaussian_window_moments_internal.{uLaw}
  obtain ⟨C, hC, hGrad⟩ := exists_norm_terminalGradient_jumpKernel_le_of_Ioc
    (n := n) (𝔤 := 𝔤) (V := V)
  let dimC := Real.sqrt (2 * (Module.finrank ℝ Conn : ℝ))
  let D := 1 + dimC * C * Real.sqrt 2 * Real.sqrt L * Real.sqrt 8
  have hD : 0 < D := by dsimp only [D, dimC]; positivity
  refine ⟨D, hD, ?_⟩
  intro Ω mΩ P _ 𝓕 W hW s T t α β M hs hsT hT ht hα hβ hM Bm Bp qm qp Q Kp
    hBm hBp hqm hqp hKp hQ hGrowth x i g hlim p hp
  have hT' : T ∈ Ioc 0 1 := ⟨hs.trans_lt hsT, hT.trans (by norm_num)⟩
  have ht' : T + t ∈ Ioc T (s + 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let m := T + t / 2
  let τ := (T + t) + 7 * (t / 2)
  let K (r : ℝ) (y : Torus2) := curvatureTerminalGradientKernel S Bp Q i r y (T + t) x
  let G := C * (M * (T ^ (-α) * t ^ (-β))) / Real.sqrt (t / 2)
  have hG : 0 ≤ G := by
    dsimp only [G]
    exact div_nonneg (mul_nonneg hC.le (mul_nonneg hM (mul_nonneg (Real.rpow_nonneg hT'.1.le _)
      (Real.rpow_nonneg ht.1.le _)))) (Real.sqrt_nonneg _)
  have hBound (r : ℝ) (hr : r ∈ Ioo s T) (y : Torus2) :
      ‖K r y‖ ≤ G * torusHeatKernel (τ - r) (x - y) := by
    have h := hGrad S hBm hBp hqm hqp hKp hQ hr.1 hr.2
      (show T < m by dsimp only [m]; linarith [ht.1])
      (show m < T + t by dsimp only [m]; linarith [ht.1]) ht'.2
      (show T + t - m ≤ 1 by dsimp only [m]; linarith [ht.2]) i y x
    rw [show T + t - m = t / 2 by dsimp only [m]; ring,
      show 8 * (t / 2) + (m - r) = τ - r by dsimp only [τ, m]; ring,
      mul_assoc C] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hGrowth r hr) hC.le)
        (Real.sqrt_nonneg _))
      (torusHeatKernel_pos (by dsimp only [τ]; linarith [hr.2, ht.1]) _).le)
  obtain ⟨F, _, hLim, hMom⟩ := hGaussian hW hs hsT
    (show T < τ by dsimp only [τ]; linarith [ht.1])
    (show τ - s ≤ 2 by dsimp only [τ]; linarith [ht.2]) hG x K
    (contDiffOn_terminalGradient_jumpKernel_source S hBp hqm hqp hKp hQ i ht' x) hBound
  have hEq : g =ᵐ[P] hW.cylindricalVectorIntegral F :=
    tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hlim)
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hLim)
  rw [eLpNorm_congr_ae hEq]
  have hCoeff : (τ - s) / (τ - T) ≤ 1 + T / t := by
    have hτ : 0 < τ - T := by dsimp only [τ]; linarith [ht.1]
    have hτt : t ≤ τ - T := by dsimp only [τ]; linarith [ht.1]
    rw [show τ - s = (τ - T) + (T - s) by ring, add_div, div_self hτ.ne']
    exact add_le_add_right ((div_le_div_of_nonneg_left (sub_nonneg.mpr hsT.le) ht.1 hτt).trans
      (div_le_div_of_nonneg_right (sub_le_self _ hs) ht.1.le)) _
  have hLog := Real.log_le_log
    (div_pos (by dsimp only [τ]; linarith [ht.1]) (by dsimp only [τ]; linarith [ht.1])) hCoeff
  have hR : t ^ (-(1 / 2 : ℝ)) * t ^ (-β) * t ^ (-1 / 8 : ℝ) ≤ t ^ (-3 / 4 : ℝ) := by
    rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans (by norm_num)) (by linarith)
  refine (hMom p hp).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ Real.sqrt p * (dimC * G * (Real.sqrt L * Real.sqrt (Real.log (1 + T / t)))) := by
      rw [← Real.sqrt_mul hL.le]
      gcongr
      exact (min_le_left _ _).trans hLog
    _ = (dimC * C * Real.sqrt 2 * Real.sqrt L * M * Real.sqrt p) *
        (t ^ (-(1 / 2 : ℝ)) * t ^ (-β)) *
          (T ^ (-α) * Real.sqrt (Real.log (1 + T / t))) := by
      dsimp only [G]
      rw [Real.rpow_neg ht.1.le (1 / 2)]
      rw [Real.sqrt_div ht.1.le, div_div_eq_mul_div, Real.sqrt_eq_rpow t, Real.rpow_neg ht.1.le,
        div_eq_mul_inv]
      ring
    _ ≤ _ := by
      have hHalf := Real.rpow_nonneg ht.1.le (-(1 / 2 : ℝ))
      have hBeta := Real.rpow_nonneg ht.1.le (-β)
      have hRnonneg := mul_nonneg (mul_nonneg hHalf hBeta)
        (Real.rpow_nonneg ht.1.le (-1 / 8 : ℝ))
      refine (mul_le_mul_of_nonneg_left (forecast_scaled_windowLog hT' ht.1 hα)
        (mul_nonneg (by dsimp only [dimC]; positivity) (mul_nonneg hHalf hBeta))).trans ?_
      calc
        _ = (dimC * C * Real.sqrt 2 * Real.sqrt L * Real.sqrt 8) * M * Real.sqrt p *
            (t ^ (-(1 / 2 : ℝ)) * t ^ (-β) * t ^ (-1 / 8 : ℝ)) := by ring
        _ ≤ D * M * Real.sqrt p * t ^ (-3 / 4 : ℝ) := mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left zero_le_one) hM) (Real.sqrt_nonneg _))
          hR hRnonneg (mul_nonneg (mul_nonneg hD.le hM) (Real.sqrt_nonneg _))

section FirstFresh

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- Internal (#98; J11/E). Fixed-history absolute moments of the first forecast
under the product law of the retained connection and Higgs observations. -/
@[expose] def ForecastFirstFreshAt
    (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients) (R : ModifiedRun S ϰ a ε δ γ₀ 𝓕)
    (P : Measure Ω) (W : Ω → ℝ → TestDual Noise) (Cp : ℝ → ℝ) : Prop :=
  ∀ p ≥ 1, ∀ m : ℕ,
    let j := m + 1
    ∃ K : Ω × TestedWienerPath Conn × TestedWienerPath V → ℝ,
      Measurable[(R.H D k W j).prod inferInstance, borel ℝ] K ∧
      (R.firstForecast D k W (j + 1) =ᵐ[P] fun x => K (x,
        testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
        testedHiggsPath (shiftNoise W (R.t m)) x)) ∧
      (fun x => ∫⁻ y, ENNReal.ofReal |K (x, y)| ^ (2 * p)
        ∂((P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W)))) ≤ᵐ[P]
          fun x => ENNReal.ofReal (Cp p * R.T₂ D k W j x ^ (-4 * p))

end FirstFresh

private theorem forecast_lintegral_power_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {q : ℝ} (hq : 0 < q) :
    (∫⁻ x, ENNReal.ofReal |f x| ^ q ∂μ) = eLpNorm f (ENNReal.ofReal q) μ ^ q := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq.le, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' hq]
  simp only [Real.enorm_eq_ofReal_abs]

private theorem forecast_spatial_power_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω × Torus2 → ℝ}
    (hf : Measurable f) {q : ℝ} (hq : 1 ≤ q) {M : ℝ≥0∞}
    (hMom : ∀ᵐ y ∂(volume : Measure Torus2),
      eLpNorm (fun sample => f (sample, y)) (ENNReal.ofReal q) P ≤ M) :
    let v := (volume : Measure Torus2) univ
    (∫⁻ sample, ENNReal.ofReal |∫ y, f (sample, y)| ^ q ∂P) ≤
      (v ^ (1 - 1 / q)) ^ q * (v * M ^ q) := by
  intro v
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hq₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq
  have hfx (sample : Ω) : StronglyMeasurable (fun y => f (sample, y)) :=
    (hf.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  have hfy (y : Torus2) : StronglyMeasurable (fun sample => f (sample, y)) :=
    (hf.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
  let J (sample : Ω) := eLpNorm (fun y => f (sample, y)) (ENNReal.ofReal q) volume
  have hBounds (sample : Ω) :
      ENNReal.ofReal |∫ y, f (sample, y)| ≤ J sample * v ^ (1 - 1 / q) := by
    have hOne := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume)
      hq₁ (hfx sample).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm (hfx sample).aestronglyMeasurable,
      ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hq₀.le] at hOne
    refine le_trans ?_ hOne
    simpa only [Real.enorm_eq_ofReal_abs] using
      (enorm_integral_le_lintegral_enorm (μ := volume) (fun y => f (sample, y)))
  have hJ (sample : Ω) : J sample ^ q = ∫⁻ y, ENNReal.ofReal |f (sample, y)| ^ q := by
    exact (forecast_lintegral_power_eq (hfx sample).aestronglyMeasurable hq₀).symm
  have hg : Measurable (fun z : Ω × Torus2 => ENNReal.ofReal |f z| ^ q) :=
    ENNReal.continuous_rpow_const.measurable.comp
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf))
  calc
    _ ≤ ∫⁻ sample, (v ^ (1 - 1 / q)) ^ q * J sample ^ q ∂P := by
      apply lintegral_mono
      intro sample
      change ENNReal.ofReal |∫ y, f (sample, y)| ^ q ≤ (v ^ (1 - 1 / q)) ^ q * J sample ^ q
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hq₀.le]
      exact ENNReal.rpow_le_rpow ((hBounds sample).trans_eq (mul_comm (J sample) _)) hq₀.le
    _ = (v ^ (1 - 1 / q)) ^ q * ∫⁻ y, ∫⁻ sample,
        ENNReal.ofReal |f (sample, y)| ^ q ∂P := by
      simp_rw [hJ]
      rw [lintegral_const_mul _ (hg.lintegral_prod_right'), ← lintegral_prod _ hg.aemeasurable,
        lintegral_prod_symm _ hg.aemeasurable]
    _ ≤ _ := by
      apply mul_le_mul_right
      rw [mul_comm v, ← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [hMom] with y hy
      exact (forecast_lintegral_power_eq (hfy y).aestronglyMeasurable hq₀).trans_le
        (ENNReal.rpow_le_rpow hy hq₀.le)

private theorem firstForecast_row_abs_le_integral (S : YMHSetting n 𝔤 V)
    {t γ K M : ℝ} (ht : t ∈ Ioc 0 1) (hK : 0 ≤ K) (hM : 0 ≤ M)
    {B : ℝ → Torus2 → Conn} {H : Torus2 → V} (v : TransferRows 𝔤 V)
    (hF : ∀ x, ‖curvature S (B t) x 0 1‖ ≤ M * t ^ (-5 / 4 : ℝ))
    (hH : ∀ x, K * (eLpNorm H 4 volume).toReal ^ (γ - 4) *
      ‖v.hplus t x‖ ^ 3 ≤ M * t ^ (-7 / 4 : ℝ))
    {Y : Torus2 → ℝ} (hY : ∀ x, 1 ≤ Y x) (hi : Integrable (fun x => (Y x) ^ 2))
    (ha : ∀ x, ‖v.a t x‖ ≤ Y x * t ^ (-1 / 4 : ℝ))
    (hj : ∀ x, ‖covariantCurl S (B t) (v.a t) x‖ ≤ Y x * t ^ (-3 / 4 : ℝ))
    (hm : ∀ x, ‖v.hminus t x‖ ≤ Y x * t ^ (-1 / 4 : ℝ)) :
    |iterationTerms S γ K t B H v| ≤
      ((1 + 3 * M + 2 * M * ‖S.bracket.toContinuousBilinearMap‖) * t ^ (-2 : ℝ)) *
        ∫ x, (Y x) ^ 2 := by
  let F := fun x => curvature S (B t) x 0 1
  let J := covariantCurl S (B t) (v.a t)
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let C := K * (eLpNorm H 4 volume).toReal ^ (γ - 4)
  have hb : 0 ≤ b := norm_nonneg S.bracket.toContinuousBilinearMap
  have hC : 0 ≤ C := mul_nonneg hK (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hpow {a : ℝ} (ha : (-2 : ℝ) ≤ a) :
      t ^ a ≤ t ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 ha
  have hY₀ (x) : 0 ≤ Y x := zero_le_one.trans (hY x)
  have hY₂ (x) : Y x ≤ (Y x) ^ 2 := by nlinarith only [hY x, sq_nonneg (Y x - 1)]
  have hSq (x) : |‖J x‖ ^ 2| ≤ t ^ (-2 : ℝ) * (Y x) ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (Y x * t ^ (-3 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hj x) 2
      _ = t ^ (-3 / 2 : ℝ) * (Y x) ^ 2 := by
        rw [mul_pow, sq (t ^ (-3 / 4 : ℝ)), ← Real.rpow_add ht.1]
        norm_num
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpow (by norm_num)) (sq_nonneg _)
  have hPair (x) : ‖inner ℝ (F x) (J x)‖ ≤ (M * t ^ (-2 : ℝ)) * (Y x) ^ 2 := by
    calc
      _ ≤ ‖F x‖ * ‖J x‖ := norm_inner_le_norm _ _
      _ ≤ (M * t ^ (-5 / 4 : ℝ)) * (Y x * t ^ (-3 / 4 : ℝ)) :=
        mul_le_mul (hF x) (hj x) (norm_nonneg _)
          (mul_nonneg hM (Real.rpow_nonneg ht.1.le _))
      _ = (M * t ^ (-2 : ℝ)) * Y x := by
        rw [show (-2 : ℝ) = -5 / 4 + -3 / 4 by norm_num, Real.rpow_add ht.1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hY₂ x) (mul_nonneg hM (Real.rpow_nonneg ht.1.le _))
  let Q (x : Torus2) := S.bracket (v.a t x 0) (v.a t x 1)
  have hQuad (x) : ‖Q x‖ ≤ (b * (Y x) ^ 2) * t ^ (-1 / 2 : ℝ) := by
    have hu (i : Fin 2) : ‖v.a t x i‖ ≤ Y x * t ^ (-1 / 4 : ℝ) :=
      (PiLp.norm_apply_le _ i).trans (ha x)
    calc
      _ ≤ b * (Y x * t ^ (-1 / 4 : ℝ)) * (Y x * t ^ (-1 / 4 : ℝ)) := by
        refine (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hu 0) hb) (hu 1) (norm_nonneg _)
          (mul_nonneg hb (mul_nonneg (hY₀ x) (Real.rpow_nonneg ht.1.le _)))
      _ = _ := by rw [show (-1 / 2 : ℝ) = -1 / 4 + -1 / 4 by norm_num, Real.rpow_add ht.1]
                  ring
  have hBracket (x) : ‖inner ℝ (F x) (Q x)‖ ≤ ((M * b) * t ^ (-2 : ℝ)) * (Y x) ^ 2 := by
    calc
      _ ≤ ‖F x‖ * ‖Q x‖ := norm_inner_le_norm _ _
      _ ≤ (M * t ^ (-5 / 4 : ℝ)) * ((b * (Y x) ^ 2) * t ^ (-1 / 2 : ℝ)) :=
        mul_le_mul (hF x) (hQuad x) (norm_nonneg _)
          (mul_nonneg hM (Real.rpow_nonneg ht.1.le _))
      _ = ((M * b) * t ^ (-7 / 4 : ℝ)) * (Y x) ^ 2 := by
        rw [show (-7 / 4 : ℝ) = -5 / 4 + -1 / 2 by norm_num, Real.rpow_add ht.1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpow (by norm_num)) (mul_nonneg hM hb)) (sq_nonneg _)
  let P (x : Torus2) :=
    ‖v.hplus t x‖ ^ 2 * inner ℝ (v.hplus t x) (v.hminus t x)
  have hHiggs (x) : ‖C * P x‖ ≤ (M * t ^ (-2 : ℝ)) * (Y x) ^ 2 := by
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC, P,
      abs_of_nonneg (sq_nonneg ‖v.hplus t x‖)]
    calc
      _ ≤ (C * ‖v.hplus t x‖ ^ 3) * ‖v.hminus t x‖ := by
        have hi := norm_inner_le_norm (𝕜 := ℝ) (v.hplus t x) (v.hminus t x)
        refine (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) hC).trans_eq ?_
        ring
      _ ≤ (M * t ^ (-7 / 4 : ℝ)) * (Y x * t ^ (-1 / 4 : ℝ)) :=
        mul_le_mul (hH x) (hm x) (norm_nonneg _)
          (mul_nonneg hM (Real.rpow_nonneg ht.1.le _))
      _ = (M * t ^ (-2 : ℝ)) * Y x := by
        rw [show (-2 : ℝ) = -7 / 4 + -1 / 4 by norm_num, Real.rpow_add ht.1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hY₂ x) (mul_nonneg hM (Real.rpow_nonneg ht.1.le _))
  have hInt {f : Torus2 → ℝ} {c : ℝ} (h : ∀ x, ‖f x‖ ≤ c * (Y x) ^ 2) :
      |∫ x, f x| ≤ c * ∫ x, (Y x) ^ 2 := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hi.const_mul c) (Eventually.of_forall h)
  have hAbsH : C * |∫ x, P x| ≤ (M * t ^ (-2 : ℝ)) * ∫ x, (Y x) ^ 2 := by
    rw [← abs_of_nonneg hC, ← abs_mul, ← integral_const_mul]
    exact hInt hHiggs
  let q : ℝ := ∫ x, ‖J x‖ ^ 2
  let cross : ℝ := ∫ x, inner ℝ (F x) (J x)
  let quad : ℝ := ∫ x, inner ℝ (F x) (Q x)
  let h := C * |∫ x, P x|
  let U : ℝ := ∫ x, (Y x) ^ 2
  change |q + 2 * cross + 2 * quad + h| ≤ _
  have hq : |q| ≤ t ^ (-2 : ℝ) * U :=
    hInt (by simpa only [Real.norm_eq_abs] using hSq)
  have h₂ : (0 : ℝ) ≤ 2 := by norm_num
  calc
    _ ≤ |q| + |2 * cross| + |2 * quad| + |h| :=
      (abs_add_le _ _).trans (add_le_add_left
        ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
    _ = |q| + 2 * |cross| + 2 * |quad| + h := by
      rw [abs_mul, abs_mul, abs_of_nonneg h₂, abs_of_nonneg (mul_nonneg hC (abs_nonneg _))]
    _ ≤ t ^ (-2 : ℝ) * U + 2 * ((M * t ^ (-2 : ℝ)) * U) +
        2 * (((M * b) * t ^ (-2 : ℝ)) * U) + (M * t ^ (-2 : ℝ)) * U :=
      add_le_add (add_le_add (add_le_add hq (mul_le_mul_of_nonneg_left (hInt hPair) h₂))
        (mul_le_mul_of_nonneg_left (hInt hBracket) h₂)) hAbsH
    _ = _ := by dsimp only [b, U]; ring

/-- Internal (#98; J11/E). The absolute first forecast moment follows from
pointwise moments of the weighted terminal connection, curl and Higgs fields.
The pointwise moment bound is needed almost everywhere in space. -/
theorem firstForecast_absMoment_of_ae_terminalMoments_internal (S : YMHSetting n 𝔤 V)
    {p M L : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {t γ K : ℝ},
      t ∈ Ioc 0 1 → 0 ≤ K →
      ∀ {B : ℝ → Torus2 → Conn} {H : Torus2 → V} {v : Ω → TransferRows 𝔤 V},
        (∀ x, ‖curvature S (B t) x 0 1‖ ≤ M * t ^ (-5 / 4 : ℝ)) →
        (∀ᵐ sample ∂P, ∀ x, K * (eLpNorm H 4 volume).toReal ^ (γ - 4) *
          ‖(v sample).hplus t x‖ ^ 3 ≤ M * t ^ (-7 / 4 : ℝ)) →
        let A (z : Ω × Torus2) := (v z.1).a t z.2
        let J (z : Ω × Torus2) := covariantCurl S (B t) ((v z.1).a t) z.2
        let Z (z : Ω × Torus2) := (v z.1).hminus t z.2
        Measurable[_, borel Conn] A → Measurable[_, borel 𝔤] J → Measurable[_, borel V] Z →
        (∀ᵐ sample ∂P, Continuous (A ∘ Prod.mk sample) ∧ Continuous (J ∘ Prod.mk sample) ∧
          Continuous (Z ∘ Prod.mk sample)) →
        (∀ᵐ y ∂(volume : Measure Torus2),
          eLpNorm (fun sample => t ^ (1 / 4 : ℝ) * ‖A (sample, y)‖) (ENNReal.ofReal (4 * p)) P ≤
            ENNReal.ofReal L ∧
          eLpNorm (fun sample => t ^ (3 / 4 : ℝ) * ‖J (sample, y)‖) (ENNReal.ofReal (4 * p)) P ≤
            ENNReal.ofReal L ∧
          eLpNorm (fun sample => t ^ (1 / 4 : ℝ) * ‖Z (sample, y)‖) (ENNReal.ofReal (4 * p)) P ≤
            ENNReal.ofReal L) →
        (∫⁻ sample, ENNReal.ofReal |iterationTerms S γ K t B H (v sample)| ^ (2 * p) ∂P) ≤
          ENNReal.ofReal (C * t ^ (-4 * p)) := by
  let q := 2 * p
  let c := 1 + 3 * M + 2 * M * ‖S.bracket.toContinuousBilinearMap‖
  let vol := (volume : Measure Torus2) univ
  let D := (vol ^ (1 - 1 / q)) ^ q * (vol * ((ENNReal.ofReal (1 + 3 * L)) ^ (2 : ℝ)) ^ q)
  have hq : 1 ≤ q := by dsimp only [q]; linarith
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hc : 0 < c := by dsimp only [c]; positivity
  have hvol : vol ≠ ⊤ := measure_ne_top _ _
  have hD : D ≠ ⊤ := by
    dsimp only [D]
    have hExp : 0 ≤ 1 - 1 / q := sub_nonneg.2 ((div_le_one₀ hq₀).2 hq)
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hq₀.le (ENNReal.rpow_ne_top_of_nonneg hExp hvol))
      (ENNReal.mul_ne_top hvol
        (ENNReal.rpow_ne_top_of_nonneg hq₀.le
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)))
  refine ⟨1 + c ^ q * D.toReal, by positivity, ?_⟩
  intro Ω mΩ P _ t γ K ht hK B H v hF hH A J Z hA hJ hZ hCont hMoms
  borelize Conn 𝔤 V
  let a (z : Ω × Torus2) := t ^ (1 / 4 : ℝ) * ‖A z‖
  let j (z : Ω × Torus2) := t ^ (3 / 4 : ℝ) * ‖J z‖
  let h (z : Ω × Torus2) := t ^ (1 / 4 : ℝ) * ‖Z z‖
  let Y (z : Ω × Torus2) := 1 + a z + j z + h z
  let f (z : Ω × Torus2) := (Y z) ^ 2
  have ha : Measurable a := measurable_const.mul hA.norm
  have hj : Measurable j := measurable_const.mul hJ.norm
  have hh : Measurable h := measurable_const.mul hZ.norm
  have hY : Measurable Y := ((measurable_const.add ha).add hj).add hh
  have hf : Measurable f := hY.pow_const 2
  have ha₀ (z) : 0 ≤ a z := mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)
  have hj₀ (z) : 0 ≤ j z := mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)
  have hh₀ (z) : 0 ≤ h z := mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)
  have hY₁ (z) : 1 ≤ Y z := by dsimp only [Y]; linarith only [ha₀ z, hj₀ z, hh₀ z]
  have hY₀ (z) : 0 ≤ Y z := zero_le_one.trans (hY₁ z)
  have hDom {u θ : ℝ} {z : Ω × Torus2} (hle : t ^ θ * u ≤ Y z) :
      u ≤ Y z * t ^ (-θ) := by
    rw [Real.rpow_neg ht.1.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)).2 ((mul_comm u _).le.trans hle)
  have hRow : ∀ᵐ sample ∂P, |iterationTerms S γ K t B H (v sample)| ≤
      (c * t ^ (-2 : ℝ)) * ∫ y, f (sample, y) := by
    filter_upwards [hH, hCont] with sample hHs hCs
    have hYc : Continuous (fun y => Y (sample, y)) :=
      ((continuous_const.add (continuous_const.mul hCs.1.norm)).add
        (continuous_const.mul hCs.2.1.norm)).add (continuous_const.mul hCs.2.2.norm)
    have hDa (y) : a (sample, y) ≤ Y (sample, y) := by
      dsimp only [Y]; linarith only [hj₀ (sample, y), hh₀ (sample, y)]
    have hDj (y) : j (sample, y) ≤ Y (sample, y) := by
      dsimp only [Y]; linarith only [ha₀ (sample, y), hh₀ (sample, y)]
    have hDh (y) : h (sample, y) ≤ Y (sample, y) := by
      dsimp only [Y]; linarith only [ha₀ (sample, y), hj₀ (sample, y)]
    exact firstForecast_row_abs_le_integral S ht hK hM (v sample) hF hHs (fun y => hY₁ _)
      (integrable_of_continuous_torus (hYc.pow 2))
      (fun y => by simpa only [neg_div] using hDom (hDa y))
      (fun y => by simpa only [neg_div] using hDom (hDj y))
      (fun y => by simpa only [neg_div] using hDom (hDh y))
  have hBounds : ∀ᵐ y ∂(volume : Measure Torus2),
      eLpNorm (fun sample => f (sample, y)) (ENNReal.ofReal q) P ≤
      (ENNReal.ofReal (1 + 3 * L)) ^ (2 : ℝ) := by
    filter_upwards [hMoms] with y hBy
    let e := ENNReal.ofReal (4 * p)
    have he : (1 : ℝ≥0∞) ≤ e := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hm (g : Ω × Torus2 → ℝ) (hg : Measurable g) :
      AEStronglyMeasurable (fun sample => g (sample, y)) P :=
      (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have h1 : eLpNorm (fun _ : Ω => (1 : ℝ)) e P = 1 := by
      rw [eLpNorm_const' _ (zero_lt_one.trans_le he).ne' ENNReal.ofReal_ne_top]
      simp
    obtain ⟨haB, hjB, hhB⟩ := hBy
    have hYb : eLpNorm (fun sample => Y (sample, y)) e P ≤ ENNReal.ofReal (1 + 3 * L) := by
      let one : Ω → ℝ := fun _ => 1
      let u : Ω → ℝ := fun sample => a (sample, y)
      let v' : Ω → ℝ := fun sample => j (sample, y)
      let w : Ω → ℝ := fun sample => h (sample, y)
      refine (eLpNorm_add_le (f := one + u + v') (g := w) (μ := P) he).trans ?_
      calc
        _ ≤ ((1 + ENNReal.ofReal L) + ENNReal.ofReal L) + ENNReal.ofReal L := by
          refine add_le_add ((eLpNorm_add_le (f := one + u) (g := v') he).trans
            (add_le_add ?_ hjB)) hhB
          exact (eLpNorm_add_le (f := one) (g := u) he).trans (add_le_add h1.le haB)
        _ = _ := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hL,
            ← ENNReal.ofReal_add (by linarith) hL, ← ENNReal.ofReal_add (by linarith) hL]
          congr 1
          ring
    have hq2 : ENNReal.ofReal q * ENNReal.ofReal (2 : ℝ) = e := by
      rw [← ENNReal.ofReal_mul hq₀.le]
      congr 1
      dsimp only [q, e]
      ring
    calc
      _ = eLpNorm (fun sample => ‖Y (sample, y)‖ ^ (2 : ℝ)) (ENNReal.ofReal q) P := by
        congr 1 with sample
        simp only [f, Real.norm_of_nonneg (hY₀ _), Real.rpow_two]
      _ = eLpNorm (fun sample => Y (sample, y)) e P ^ (2 : ℝ) := by
        rw [eLpNorm_norm_rpow _ (hm Y hY) (by norm_num : (0 : ℝ) < 2), hq2]
      _ ≤ _ := ENNReal.rpow_le_rpow hYb (by norm_num)
  have hInt := forecast_spatial_power_bound hf hq hBounds
  let d := c * t ^ (-2 : ℝ)
  have hd : 0 ≤ d := mul_nonneg hc.le (Real.rpow_nonneg ht.1.le _)
  have hFun : Measurable (fun sample => ENNReal.ofReal |∫ y, f (sample, y)| ^ q) :=
    ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp hf.stronglyMeasurable.integral_prod_right'.measurable))
  change (∫⁻ sample, ENNReal.ofReal |iterationTerms S γ K t B H (v sample)| ^ q ∂P) ≤ _
  calc
    _ ≤ ∫⁻ sample, (ENNReal.ofReal d) ^ q *
        ENNReal.ofReal |∫ y, f (sample, y)| ^ q ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hRow] with sample hs
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hq₀.le, ← ENNReal.ofReal_mul hd]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (hs.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hd))) hq₀.le
    _ ≤ (ENNReal.ofReal d) ^ q * D := by
      rw [lintegral_const_mul _ hFun]
      exact mul_le_mul_right hInt _
    _ = (ENNReal.ofReal d) ^ q * ENNReal.ofReal D.toReal :=
      congrArg (fun u => (ENNReal.ofReal d) ^ q * u) (ENNReal.ofReal_toReal hD).symm
    _ = ENNReal.ofReal ((c ^ q * D.toReal) * t ^ (-4 * p)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hd hq₀.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hd _)]
      congr 1
      dsimp only [d, q]
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le]
      rw [show (-2 : ℝ) * (2 * p) = -4 * p by ring]
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg ht.1.le _))

/-- Internal (#98; J11/E). The absolute first forecast moment follows from
pointwise moments of the weighted terminal connection, curl and Higgs fields.
Only the fourth-order moment relative to the requested order is needed. -/
theorem firstForecast_absMoment_of_terminalMoments_internal (S : YMHSetting n 𝔤 V)
    {p M L : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {t γ K : ℝ},
      t ∈ Ioc 0 1 → 0 ≤ K →
      ∀ {B : ℝ → Torus2 → Conn} {H : Torus2 → V} {v : Ω → TransferRows 𝔤 V},
        (∀ x, ‖curvature S (B t) x 0 1‖ ≤ M * t ^ (-5 / 4 : ℝ)) →
        (∀ᵐ sample ∂P, ∀ x, K * (eLpNorm H 4 volume).toReal ^ (γ - 4) *
          ‖(v sample).hplus t x‖ ^ 3 ≤ M * t ^ (-7 / 4 : ℝ)) →
        let A (z : Ω × Torus2) := (v z.1).a t z.2
        let J (z : Ω × Torus2) := covariantCurl S (B t) ((v z.1).a t) z.2
        let Z (z : Ω × Torus2) := (v z.1).hminus t z.2
        Measurable[_, borel Conn] A → Measurable[_, borel 𝔤] J → Measurable[_, borel V] Z →
        (∀ᵐ sample ∂P, Continuous (A ∘ Prod.mk sample) ∧ Continuous (J ∘ Prod.mk sample) ∧
          Continuous (Z ∘ Prod.mk sample)) →
        (∀ y,
          eLpNorm (fun sample => t ^ (1 / 4 : ℝ) * ‖A (sample, y)‖) (ENNReal.ofReal (4 * p)) P ≤
            ENNReal.ofReal L ∧
          eLpNorm (fun sample => t ^ (3 / 4 : ℝ) * ‖J (sample, y)‖) (ENNReal.ofReal (4 * p)) P ≤
            ENNReal.ofReal L ∧
          eLpNorm (fun sample => t ^ (1 / 4 : ℝ) * ‖Z (sample, y)‖) (ENNReal.ofReal (4 * p)) P ≤
            ENNReal.ofReal L) →
        (∫⁻ sample, ENNReal.ofReal |iterationTerms S γ K t B H (v sample)| ^ (2 * p) ∂P) ≤
          ENNReal.ofReal (C * t ^ (-4 * p)) := by
  obtain ⟨C, hC, hBound⟩ := firstForecast_absMoment_of_ae_terminalMoments_internal S hp hM hL
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P hProb t γ K ht hK B H v hF hH A J Z hA hJ hZ hCont hMom
  exact hBound ht hK hF hH hA hJ hZ hCont (Eventually.of_forall hMom)

/-- Internal (#98; J11/E). The incoming prepared slab and the outgoing
forecast cap control curvature growth through the Grönwall losses. The outgoing
carrier can start at any smooth planned connection. -/
theorem eventually_firstForecast_curvatureGrowth_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ∃ ε₀ > (0 : ℝ),
      let M := max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)
      let α := deltaLossOf ϰ
      0 < α ∧ α ≤ 1 / 8 ∧ ∀ {ε δ a γ₀ γ₁ T t : ℝ}
        {z : Split 𝔤 V} {d : Prepared S} {A : Torus2 → Conn} {H : Torus2 → V}
        {B : ℝ → Torus2 → Conn},
      ε ∈ Ioc 0 ε₀ → T ∈ Ioc 0 1 → t ∈ Ioc 0 1 →
      t ≤ (forecastCap S ϰ ε δ γ₀ γ₁ A H : ℝ) →
      PreparedSlabBounds S C₀ ϰ a γ₀ T z d → IsSmoothYMFlowFrom S A B →
      (∀ y, ‖curvature S (B t) y 0 1‖ ≤ t ^ (-5 / 4 : ℝ)) ∧
      ∀ s ∈ Icc 0 T, Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
          ((∫ r in s..T, ⨆ y : Torus2, ‖curvature S (d.B r) y 0 1‖) +
            ∫ r in 0..t, ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖)) *
          (1 + weightedCurvatureGradient01L1 S S.bracket B (t / 2) t) ≤
        M * T ^ (-α) * t ^ (-α) := by
  let c := 4 * ‖S.bracket.toContinuousBilinearMap‖
  let M := max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (norm_nonneg S.bracket.toContinuousBilinearMap)
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  filter_upwards [eventually_ge_atTop c] with C₀ hC₀
  have hC : 0 ≤ C₀ := hc.trans hC₀
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with ϰ hϰ
  let α := deltaLossOf ϰ
  have hα : 0 < α := pow_pos hϰ.1 _
  have hαsmall : α ≤ 1 / 8 := (pow_le_of_le_one hϰ.1.le
    (hϰ.2.le.trans (by norm_num)) (by decide : (256 : ℕ) ≠ 0)).trans hϰ.2.le
  obtain ⟨e, he, hεloss⟩ :=
    IsSmoothYMFlowFrom.exists_lossFactor_le_rpow_neg_of_le_restartHorizon S hC hϰ.1 hα
  refine ⟨min e (1 / 2), lt_min he (by norm_num), hα, hαsmall, ?_⟩
  intro ε δ a γ₀ γ₁ T t z d A H B hε hT ht hCap hd hB
  have hCap' := hCap
  rw [forecastCap, capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg] at hCap'
  have hIn : gronwallPertLoss S C₀ T d.B 2 ≤ ENNReal.ofReal (T ^ (-α)) :=
    (gronwallPertLoss_mono_k S C₀ T d.B (by decide : 2 ≤ 10)).trans
      ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T d.B).trans hd.2.1)
  have hOut : gronwallPertLoss S C₀ t B 2 ≤ ENNReal.ofReal (t ^ (-α)) :=
    (gronwallPertLoss_mono_k S C₀ t B (by decide : 2 ≤ 10)).trans
      ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ t B).trans
        (hεloss hB hε.1 (hε.2.trans (min_le_left _ _)) (hε.2.trans (min_le_right _ _))
          ht.1 hCap'))
  let F (r : ℝ) := curvature S (B r)
  have hJ (B' : ℝ → Torus2 → Conn) (v : ℝ) {j : ℕ} (hj : j ≤ 2) :
      1 + curvNorm S B' (fun r => curvature S (B' r)) 0 v j ≤
        (1 + curvNorm S B' (fun r => curvature S (B' r)) 0 v 2) ^ (2 : ℕ) :=
    (add_le_add_right (curvNorm_mono_k S B' _ 0 v hj) 1).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ le_self_add (by decide : 1 ≤ 2))
  have hCurv : curvNorm S B F 0 t 0 ≤ ENNReal.ofReal (t ^ (-α)) := by
    refine le_add_self.trans ((hJ B t (Nat.zero_le _)).trans (?_ : _ ≤ _))
    exact (le_mul_of_one_le_left' (one_le_gronwallFactor hC F 0 t)).trans hOut
  refine ⟨?_, ?_⟩
  · intro y
    have hFlow : IsYMFlowOn S (Ioc 0 t) B := IsYMFlowOn.mono hB.1 fun _ hr => hr.1.le
    rw [← twoFormNorm_curvature_eq_norm]
    apply (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg ht.1.le _)).mp
    calc
      _ ≤ ⨆ x, ENNReal.ofReal (twoFormNorm (curvature S (B t) x)) := le_iSup _ y
      _ ≤ ENNReal.ofReal t⁻¹ * ENNReal.ofReal (t ^ (-α)) :=
        (iSup_twoFormNorm_curvature_le_inv_mul_curvNorm S hFlow ⟨ht.1, le_rfl⟩).trans
          (mul_le_mul' le_rfl hCurv)
      _ = ENNReal.ofReal (t ^ (-1 - α)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht.1.le), ← Real.rpow_neg_one,
          ← Real.rpow_add ht.1, sub_eq_add_neg]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith))
  intro s hs
  let v₁ := Real.exp (c * ∫ r in s..T, ⨆ y : Torus2, ‖curvature S (d.B r) y 0 1‖)
  let v₂ := Real.exp (c * ∫ r in 0..t, ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖)
  let W := weightedCurvatureGradient01L1 S S.bracket B (t / 2) t
  have hW : 0 ≤ W := by
    apply intervalIntegral.integral_nonneg_of_forall (half_le_self ht.1.le)
    intro r
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
      (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hOutFlow : IsYMFlowOn S (Icc (t / 2) t) B :=
    IsYMFlowOn.mono hB.1 (fun _ hr => (half_pos ht.1).le.trans hr.1)
  have hWsq := ofReal_one_add_weightedCurvatureGradient01L1_sq_le_curvNorm S
    (half_le_self ht.1.le) (hOutFlow.1.of_le (by simp))
  have hW' : ENNReal.ofReal (1 + W) ≤
      ENNReal.ofReal M * (1 + curvNorm S B F (t / 2) t 1) := by
    have h := ENNReal.rpow_le_rpow hWsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    change (ENNReal.ofReal ((1 + W) ^ (2 : ℕ))) ^ (1 / 2 : ℝ) ≤
      (ENNReal.ofReal (M ^ (2 : ℕ)) * (1 + curvNorm S B F (t / 2) t 1) ^ (2 : ℕ)) ^
        (1 / 2 : ℝ) at h
    rw [ENNReal.ofReal_pow (add_nonneg zero_le_one hW), ENNReal.ofReal_pow hM, ← mul_pow]
      at h
    simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h
    exact h
  have hO : ENNReal.ofReal v₂ * ENNReal.ofReal (1 + W) ≤
      ENNReal.ofReal M * ENNReal.ofReal (t ^ (-α)) := by
    have hE : ENNReal.ofReal v₂ ≤ gronwallFactor C₀ F 0 t :=
      (ofReal_exp_curvature01_le_gronwallFactor S B hc ht.1.le).trans
        (gronwallFactor_mono_const hC₀ F 0 t)
    have hQ := (add_le_add_right (curvNorm_mono_interval S B F (half_pos ht.1).le le_rfl 1) 1).trans
      (hJ B t (by decide : 1 ≤ 2))
    calc
      _ ≤ gronwallFactor C₀ F 0 t * (ENNReal.ofReal M *
          (1 + curvNorm S B F 0 t 2) ^ (2 : ℕ)) :=
        mul_le_mul' hE (hW'.trans (mul_le_mul_right hQ _))
      _ = ENNReal.ofReal M * gronwallPertLoss S C₀ t B 2 := by
        change _ = ENNReal.ofReal M *
          (gronwallFactor C₀ F 0 t * (1 + curvNorm S B F 0 t 2) ^ (2 : ℕ))
        ac_rfl
      _ ≤ _ := mul_le_mul_right hOut _
  have hI : ENNReal.ofReal v₁ ≤ ENNReal.ofReal (T ^ (-α)) :=
    (ofReal_exp_curvature01_le_gronwallFactor S d.B hc hs.2).trans
      ((gronwallFactor_mono_const hC₀ _ s T).trans
        ((gronwallFactor_mono_interval hC _ hs.1 le_rfl).trans
          ((gronwallFactor_le_gronwallPertLoss S C₀ T d.B 2).trans hIn)))
  change Real.exp (c * (_ + _)) * (1 + W) ≤ M * T ^ (-α) * t ^ (-α)
  rw [mul_add c, Real.exp_add]
  change v₁ * v₂ * (1 + W) ≤ _
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg hM (Real.rpow_nonneg hT.1.le _)) (Real.rpow_nonneg ht.1.le _))).mp
  rw [mul_assoc v₁, ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_mul (mul_nonneg hM (Real.rpow_nonneg hT.1.le _)), ENNReal.ofReal_mul hM]
  exact (mul_le_mul' hI hO).trans_eq (by ac_rfl)

/-- Internal (#98; J11/E). The two-star cap bounds the deterministic Higgs
coefficient in the absolute forecast row, using scalar heat smoothing. -/
theorem firstForecast_higgsCoefficient_le_internal (S : YMHSetting n 𝔤 V)
    {K γ : ℝ} (hK : 0 ≤ K) (hγ : γ ∈ Icc 4 (9 / 2)) :
    ∃ M > (0 : ℝ), ∀ {ε δ r γ₀ κ t : ℝ} {A : Torus2 → Conn} {H : Torus2 → V}
        {B : ℝ → Torus2 → Conn} {H₀ : TestDual V} {u : ℝ → Torus2 → V},
      4 ≤ r → 0 < γ₀ → γ₀⁻¹ + r⁻¹ ≤ 1 / 2 → 0 < κ → κ < 1 / 2 →
      t ∈ Ioc 0 1 → t ≤ (timeScale1 S ε δ r γ₀ A H).toReal →
      IsSmoothYMFlowFrom S A B → Continuous H → IsRepresentedBy H₀ H →
      IsCovHeatPropagation (higgsAct S) κ t B H₀ u → ∀ x,
        K * (eLpNorm H 4 volume).toReal ^ (γ - 4) * ‖u t x‖ ^ 3 ≤ M * t ^ (-7 / 4 : ℝ) := by
  obtain ⟨C, hC, hFlat⟩ := exists_integral_torusHeatKernel_smul_norm_le_rpow
  let F := max 1 ((volume : Measure Torus2) univ).toReal
  have hF : 0 < F := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨1 + K * F ^ (γ - 4) * C ^ 3, by positivity, ?_⟩
  intro ε δ r γ₀ κ t A H B H₀ u hr hγ₀ hSum hκ hκ₁ ht hScale hB hH hRep hu x
  have hr₀ : 0 < r := by linarith
  have h₄ : (4 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hr
  have hR : eLpNorm H (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (t ^ (-γ₀⁻¹)) :=
    AdmissibleRestart.eLpNorm_le_of_le_timeScale1 S hγ₀ ht.1 hScale
  have hQ : eLpNorm H 4 volume ≤ ENNReal.ofReal (F * t ^ (-1 / 2 : ℝ)) := by
    let v := (volume : Measure Torus2) univ
    have hv : v ≠ ⊤ := measure_ne_top _ _
    have hExp₀ : 0 ≤ (1 / 4 : ℝ) - 1 / r := by
      linarith [one_div_le_one_div_of_le (show (0 : ℝ) < 4 by norm_num) hr]
    have hExp₁ : (1 / 4 : ℝ) - 1 / r ≤ 1 := by linarith [one_div_nonneg.mpr hr₀.le]
    have hvF : v ^ (1 / 4 - 1 / r : ℝ) ≤ ENNReal.ofReal F := by
      rw [show ENNReal.ofReal F = max 1 v by
        rw [ENNReal.ofReal_max, ENNReal.ofReal_one, ENNReal.ofReal_toReal hv]]
      refine (ENNReal.rpow_le_rpow (le_max_right 1 v) hExp₀).trans ?_
      simpa only [ENNReal.rpow_one] using
        ENNReal.rpow_le_rpow_of_exponent_le (le_max_left 1 v) hExp₁
    have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume)
      h₄ hH.aestronglyMeasurable
    rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hr₀.le] at hb
    calc
      _ ≤ ENNReal.ofReal (t ^ (-γ₀⁻¹)) * ENNReal.ofReal F := hb.trans (mul_le_mul' hR hvF)
      _ = ENNReal.ofReal (F * t ^ (-γ₀⁻¹)) := by
        rw [mul_comm, ← ENNReal.ofReal_mul hF.le]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith [inv_nonneg.mpr hr₀.le])) hF.le)
  have hQ' : (eLpNorm H 4 volume).toReal ≤ F * t ^ (-1 / 2 : ℝ) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hF.le (Real.rpow_nonneg ht.1.le _)))
  have hDf : ∃ C' : ℝ, ∀ s ∈ Ioc 0 t, ∀ y : Torus2,
      s ^ ((2 + κ) / 2) * ‖covDivCurvature S (B s) y‖ ≤ C' := by
    let : CompactSpace (Icc (0 : ℝ) t) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hFlow : IsYMFlowOn S (Icc 0 t) B := IsYMFlowOn.mono hB.1 fun _ hs => hs.1
    have hCompact : IsCompact (univ : Set (Icc (0 : ℝ) t × Torus2)) := isCompact_univ
    obtain ⟨R, hR⟩ := hCompact.exists_bound_of_continuousOn
      (hFlow.continuous_energy_densities S ht.1).2.continuousOn
    refine ⟨Real.sqrt R, fun s hs y => ?_⟩
    have hP : s ^ ((2 + κ) / 2) ≤ 1 :=
      Real.rpow_le_one hs.1.le (hs.2.trans ht.2) (by linarith)
    have hy := hR (⟨s, hs.1.le, hs.2⟩, y) (mem_univ _)
    rw [Real.norm_of_nonneg (sq_nonneg _)] at hy
    exact (mul_le_of_le_one_left (norm_nonneg _) hP).trans
      ((Real.le_sqrt (norm_nonneg _) (by linarith [sq_nonneg ‖covDivCurvature S (B s) y‖])).2 hy)
  have hCL : IsYMFlowOn S (Ioc 0 t) B := IsYMFlowOn.mono hB.1 fun _ hs => hs.1.le
  have hMem : MemLp H (ENNReal.ofReal r) := hR.trans_lt ENNReal.ofReal_lt_top
  have hPow : (∫ y, ‖H y‖ ^ r) ^ (1 / r) ≤ t ^ (-γ₀⁻¹) := by
    rw [one_div, ← ENNReal.toReal_ofReal hr₀.le, ← lpNorm_eq_integral_norm_rpow_toReal
      (ENNReal.ofReal_pos.mpr hr₀).ne' ENNReal.ofReal_ne_top hH.aestronglyMeasurable,
      ← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hR).trans_eq
      (ENNReal.toReal_ofReal (Real.rpow_nonneg ht.1.le _))
  have hU : ‖u t x‖ ≤ C * t ^ (-1 / 2 : ℝ) := by
    refine (norm_le_torusHeatKernel_convolution_of_isCovHeatPropagation_of_integrable
      S hκ hκ₁ ht.1 hCL hDf (hMem.integrable ((by norm_num : (1 : ℝ≥0∞) ≤ 4).trans h₄))
      hRep hu ⟨ht.1, le_rfl⟩ x).trans ((hFlat (show 1 ≤ r by linarith) ht.1 ht.2 hMem x).trans ?_)
    calc
      _ ≤ (C * t ^ (-(1 / r))) * t ^ (-γ₀⁻¹) :=
        mul_le_mul_of_nonneg_left hPow (mul_nonneg (zero_le_one.trans hC)
          (Real.rpow_nonneg ht.1.le _))
      _ ≤ _ := by
        rw [mul_assoc, ← Real.rpow_add ht.1]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2
          (by rw [one_div]; linarith)) (zero_le_one.trans hC)
  have hg : 0 ≤ γ - 4 := sub_nonneg.mpr hγ.1
  have hL : 0 ≤ F * t ^ (-1 / 2 : ℝ) := mul_nonneg hF.le (Real.rpow_nonneg ht.1.le _)
  calc
    _ ≤ K * (F * t ^ (-1 / 2 : ℝ)) ^ (γ - 4) * (C * t ^ (-1 / 2 : ℝ)) ^ 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ENNReal.toReal_nonneg hQ' hg) hK)
        (pow_le_pow_left₀ (norm_nonneg _) hU 3) (pow_nonneg (norm_nonneg _) _)
        (mul_nonneg hK (Real.rpow_nonneg hL _))
    _ = (K * F ^ (γ - 4) * C ^ 3) * t ^ ((-1 / 2 : ℝ) * (γ - 4) - 3 / 2) := by
      rw [Real.mul_rpow hF.le (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le, mul_pow]
      rw [← Real.rpow_natCast (t ^ (-1 / 2 : ℝ)), ← Real.rpow_mul ht.1.le]
      rw [show ((-1 / 2 : ℝ) * (γ - 4) - 3 / 2) =
        (-1 / 2 : ℝ) * (γ - 4) + (-1 / 2) * (3 : ℕ) by push_cast; ring, Real.rpow_add ht.1]
      ring
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith [hγ.2]))
      (Real.rpow_nonneg ht.1.le _) (by positivity)

/-- Internal (#98; J11/E). The first forecast's fixed-history moment suffices to
assemble the unrestricted conclusion on the common interval. -/
theorem unrestrictedForecastGoal_of_first_fresh_moments_internal (S : YMHSetting n 𝔤 V)
    (hFirst : ForModifiedRuns.{uLaw} S (ℝ → ℝ → ℝ)
      fun _ _ _ C _ _ {_ _ _ δ _ _} [_] _ D k R P W => ForecastFirstFreshAt D k R P W (C δ)) :
    unrestrictedForecastGoal.{uLaw, _, _} S := by
  classical
  apply unrestrictedForecastGoal_of_branch_and_fresh_moments_internal S
  unfold ForModifiedRuns at hFirst ⊢
  intro χ hχ
  filter_upwards [hFirst χ hχ, activeForecastEnergy_moments_internal.{uLaw} S χ hχ]
    with C₀ hFirst hActive
  filter_upwards [hFirst, hActive] with γ₀ hFirst hActive
  filter_upwards [hFirst, hActive] with γ₁ hFirst hActive
  filter_upwards [hFirst, hActive] with a hFirst hActive
  filter_upwards [hFirst, hActive] with ϰ hFirst hActive
  obtain ⟨e, he, hActive⟩ := hActive
  obtain ⟨c₄max, cᵣmax, hc₄max, hcᵣmax, hFirst⟩ := hFirst
  refine ⟨c₄max, cᵣmax, hc₄max, hcᵣmax, ?_⟩
  intro c₄ hc₄ cᵣ hcᵣ Krough hKrough
  obtain ⟨Kmin, hKmin, hFirst⟩ := hFirst c₄ hc₄ cᵣ hcᵣ Krough hKrough
  refine ⟨Kmin, hKmin, ?_⟩
  intro Kmid hKmid
  obtain ⟨e', he', hFirst⟩ := hFirst Kmid hKmid
  refine ⟨min e e', ⟨lt_min he he'.1, (min_le_right _ _).trans he'.2⟩, ?_⟩
  intro ε hε
  obtain ⟨Cmin, hCmin, hFirst⟩ := hFirst ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  refine ⟨Cmin, hCmin, ?_⟩
  intro Cchange hCchange
  obtain ⟨δ₀, hδ₀, Cp, hFirst⟩ := hFirst Cchange hCchange
  let Cₐ (p : ℝ) := if hp : 1 ≤ p then (hActive p hp).choose else 1
  refine ⟨δ₀, hδ₀, fun δ p => max (Cₐ p) (Cp δ p), ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hProb 𝓕 hRC W hW hNull L₀ hL₀ z hz hA hH R hRun
  have hFirst := hFirst ρ hρ δ hδ D E hOrd P 𝓕 W hW hNull L₀ hL₀ z hz hA hH R hRun
  intro p hp m
  refine ⟨?_, ?_⟩
  · have hBound := (hActive p hp).choose_spec.2 ρ hρ
      ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ rfl hOrd hW hRun.1 m
    refine hBound.trans (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ R.active D ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩ (m + 1)
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
      dsimp only [Cₐ]
      rw [dite_eq_left hp]
      exact le_max_left _ _
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  · obtain ⟨K, hK, hEq, hBound⟩ := hFirst p hp m
    exact ⟨K, hK, hEq, hBound.trans (Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (NNReal.coe_nonneg _) _)))⟩

end YangMillsGlobal.Modified

end
