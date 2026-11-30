/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedForecastMoments
public import YangMillsGlobal.Global.OneStepEstimates

import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import YangMillsGlobal.Deterministic.SystemShortTimeRegularity
import YangMillsGlobal.Frozen.Section5.DeterministicSystemExistence
import YangMillsGlobal.Frozen.Section5.DeterministicSystemUniqueness
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.ModifiedIterationWindowMaps
import YangMillsGlobal.Global.OrdinaryCertificateSize
import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo
import YangMillsGlobal.Global.OrdinaryForecastMajorant
import YangMillsGlobal.Global.RoughRestartMomentsBox
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Noise.PartialHistory
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon

/-! # Derivative and conditional estimates for the unrestricted forecasts -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

open Proofs

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#98; J11/E). The normalized rough-restart test controls the midpoint jet
over the planned window. The test is evaluated at the full cap with the selected continuation. -/
theorem midpointTransfer_weightedJet_le_internal (S : YMHSetting n 𝔤 V)
    {ϰ T : ℝ} (hT : T ∈ Ioc 0 1) (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    {B Bext : ℝ → Torus2 → Conn} (hBext : IsYMFlowOn S (Ioc 0 (2 * T)) Bext)
    (hAgree : EqOn Bext B (Ioc 0 T))
    {U : ℝ → TestDual Conn} {v : ℝ → Torus2 → Conn}
    (hv : IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) (T - T / 2)
      (fun r => B (T / 2 + r)) (U (T / 2)) v) :
    ∀ (i : Fin 2) (x : Torus2),
      ENNReal.ofReal ((T / 2) ^ (kappaOf ϰ / 2)) * ‖v (T - T / 2) x‖ₑ ≤
        linearConnTest S ϰ T T Bext U ∧
      ENNReal.ofReal ((T / 2) ^ ((1 + kappaOf ϰ) / 2)) *
        ‖covDOneForm S.bracket (B T) i (v (T - T / 2)) x‖ₑ ≤
        linearConnTest S ϰ T T Bext U := by
  let b := T / 2
  have hb : b ∈ Ioc 0 T := ⟨half_pos hT.1, half_le_self hT.1.le⟩
  have hbSum : b + b = T := by dsimp [b]; ring
  have hLag : T - b = b := by dsimp [b]; ring
  have hBase (r : ℝ) (hr : r ∈ Icc 0 b) : Bext (b + r) = B (b + r) :=
    hAgree ⟨add_pos_of_pos_of_nonneg hb.1 hr.1, (add_le_add_right hr.2 b).trans_eq hbSum⟩
  have hLong : IsYMFlowOn S (Icc 0 T) (fun r => Bext (b + r)) :=
    (hBext.comp_const_add b).mono fun r hr =>
      ⟨add_pos_of_pos_of_nonneg hb.1 hr.1, by linarith [hb.2, hr.2]⟩
  have hShort := hLong.mono (Icc_subset_Icc_right hb.2)
  change IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) (T - b)
    (fun r => B (b + r)) (U b) v at hv
  rw [hLag] at hv
  have hv' : IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) b
      (fun r => Bext (b + r)) (U b) v := by
    refine ⟨⟨hv.1.1, fun r hr x => ?_⟩, hv.2⟩
    change HasDerivAt (fun t => v t x) (covLapCurv S S.bracket (Bext (b + r)) (v r) x) r
    rw [hBase r (Ioc_subset_Icc_self (interior_subset hr))]
    exact hv.1.2 r hr x
  obtain ⟨u, hu, hu0, _⟩ := hv.2.1
  have hU : U b ∈ negHolderSpace (-kappaOf ϰ) := hu0 ▸ hu.1 0 ⟨le_rfl, hb.1.le⟩
  obtain ⟨f, hf⟩ := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S
    hκ hκ' hT.1 hT.2 hLong hU).1
  have hfShort : IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) b
      (fun r => Bext (b + r)) (U b) f := isPropagationFrom_of_horizon_le hb.2 hf
  have hEq : v b = f b :=
    (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ' hb.1 (hb.2.trans hT.2)
      hShort hU).2 v f hv' hfShort b ⟨hb.1, le_rfl⟩
  obtain ⟨_, _, hInit⟩ := hLong.exists_isInitialClassFlow_of_Icc hκ hT.1 hT.2
  obtain ⟨_, hYM, A, hA, _, hRep⟩ := hInit.1
  let D r i := covDOneForm S.bracket (Bext (b + r)) i
  have hNorm : covHolderNormOf D (-kappaOf ϰ) T f ≤ linearConnTest S ϰ T T Bext U := by
    rw [← covHolderNormCurv_eq_covHolderNormOf_of_isCovHeatPropagationCurv
      S hκ hκ' hT.1 hYM ⟨A, hA, hRep⟩ hInit.2.1 hInit.2.2 hU hf]
    unfold linearConnTest
    exact le_iSup_of_le b (le_iSup_of_le hb le_rfl)
  have hb₁ : b ≤ 1 := hb.2.trans hT.2
  intro i x
  change ENNReal.ofReal (b ^ (kappaOf ϰ / 2)) * ‖v (T - b) x‖ₑ ≤ _ ∧
    ENNReal.ofReal (b ^ ((1 + kappaOf ϰ) / 2)) * ‖covDOneForm S.bracket (B T) i (v (T - b)) x‖ₑ ≤ _
  rw [hLag, hEq]
  constructor
  · refine le_trans ?_ hNorm
    unfold covHolderNormOf
    refine le_sup_of_le_left (le_iSup_of_le b (le_iSup_of_le hb ?_))
    rw [neg_neg, min_eq_left (Real.rpow_le_one hb.1.le hb₁ (by positivity))]
    exact mul_le_mul_right (le_iSup (fun y : Torus2 => ‖f b y‖ₑ) x) _
  · have hDB : D b i = covDOneForm S.bracket (B T) i := by
      dsimp [D]
      rw [hbSum, hAgree ⟨hT.1, le_rfl⟩]
    rw [← hDB]
    refine le_trans ?_ hNorm
    unfold covHolderNormOf
    refine le_sup_of_le_right (le_iSup_of_le b (le_iSup_of_le hb ?_))
    rw [neg_neg, add_comm (kappaOf ϰ), min_eq_left (Real.rpow_le_one hb.1.le hb₁ (by positivity))]
    apply mul_le_mul_right
    exact (le_iSup (fun y : Torus2 => ‖D b i (f b) y‖ₑ) x).trans
      (Finset.single_le_sum (f := fun j => ⨆ y : Torus2, ‖D b j (f b) y‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ i))

private theorem forecast_linearLimit_conn_eq (S : YMHSetting n 𝔤 V) {ϰ T : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ₂ : kappaOf ϰ ≤ 2)
    {χ ρ : ℝ → ℝ} {d : Prepared S} {w : ℝ → TestDual Noise}
    {U U' : ℝ → TestDual Conn} {Z Z' : ℝ → TestDual V}
    (h : IsLinearLimit ϰ T χ ρ d.q d.p w U Z)
    (h' : IsLinearLimit ϰ T χ ρ d.q d.p w U' Z') {s : ℝ} (hs : s ∈ Ioc 0 T) :
    U s = U' s := by
  obtain ⟨_, _, _, _, A, _, hRep, hA, _⟩ := h
  obtain ⟨_, _, _, _, A', _, hRep', hA', _⟩ := h'
  apply LinearMap.ext
  intro φ
  have hs' : s ∈ Icc 0 T := Ioc_subset_Icc_self hs
  refine tendsto_nhds_unique (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ hs' hA φ)
    ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ hs' hA' φ).congr fun m => ?_)
  exact congrArg (fun a => a φ)
    ((hRep' m).2.2.2.2 s hs |>.1.testDual_eq ((hRep m).2.2.2.2 s hs).1)

/-- Internal (#98; J11/E). One random bound on a fixed prepared slab controls every
midpoint transfer and its covariant first derivative. Its normalized moments are uniform
over the slab and cylindrical Wiener space. -/
theorem midpointTransfer_weightedJet_moments_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ M > (0 : ℝ),
    ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
      IsCylindricalWiener 𝓕 P W →
      ∀ {T : ℝ≥0} {χ ρ : ℝ → ℝ} {z : Split 𝔤 V} {d : Prepared S}
        {Bext : ℝ → Torus2 → Conn},
        (T : ℝ) ∈ Ioc 0 T₀ → χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
        IsPrepared S ϰ T z d → EqOn Bext d.B (Ioc 0 (T : ℝ)) →
        IsInitialClassFlow S (kappaOf ϰ) (2 * T) d.A₀ Bext →
        lossFactor S C₀ ϰ T d.B ≤ ENNReal.ofReal ((T : ℝ) ^ (-deltaLossOf ϰ)) →
        ∃ X : Ω → ℝ≥0∞, AEMeasurable X P ∧
          (∀ p ≥ (2 : ℝ),
            eLpNorm (fun x => ENNReal.ofReal ((T : ℝ) ^ (-(kappaOf ϰ / 5))) * X x)
              (ENNReal.ofReal p) P ≤ ENNReal.ofReal (M * Real.sqrt p)) ∧
          ∀ᵐ x ∂P, ∀ {U : ℝ → TestDual Conn} {Z : ℝ → TestDual V},
            IsLinearLimit ϰ T χ ρ d.q d.p (W x) U Z →
            ∀ {v : ℝ → Torus2 → Conn},
              IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) (T - (T : ℝ) / 2)
                (fun r => d.B ((T : ℝ) / 2 + r)) (U ((T : ℝ) / 2)) v →
              ∀ (i : Fin 2) (y : Torus2),
                ENNReal.ofReal (((T : ℝ) / 2) ^ (kappaOf ϰ / 2)) *
                  ‖v (T - (T : ℝ) / 2) y‖ₑ ≤ X x ∧
                ENNReal.ofReal (((T : ℝ) / 2) ^ ((1 + kappaOf ϰ) / 2)) *
                  ‖covDOneForm S.bracket (d.B T) i (v (T - (T : ℝ) / 2)) y‖ₑ ≤ X x := by
  filter_upwards [normalized_rough_restart_moments_internal_thm.{_, _, uLaw} S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hMom hC₀
  filter_upwards [hMom, eventually_rough_restart_continuation_loss_internal S,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hMom hLoss hϰ
  obtain ⟨T₁, hT₁, M, hM, hMom⟩ := hMom
  obtain ⟨T₂, hT₂, hLoss⟩ := hLoss
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ' : kappaOf ϰ < 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide : (64 : ℕ) ≠ 0)).trans_lt
      hϰ.2
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, M, hM, ?_⟩
  intro Ω mΩ P hP 𝓕 W hW T χ ρ z d Bext hT hχ hρ hd hAgree hFlow hShort
  have hLong := hLoss hC₀ ⟨hT.1, hT.2.trans (min_le_right _ _)⟩ hFlow.1.2.1 hAgree hShort
  obtain ⟨U, Z, hLim, hTests⟩ := hMom hW ⟨hT.1, hT.2.trans (min_le_left _ _)⟩
    hχ hρ hd hAgree hFlow hLong
  obtain ⟨hX, _, hBound⟩ := hTests T ⟨hT.1, le_rfl⟩
  refine ⟨_, hX, fun p hp => (le_max_left _ _).trans (hBound p hp), ?_⟩
  filter_upwards [hLim] with x hLim U' Z' hLim' v hv i y
  have hb : (T : ℝ) / 2 ∈ Ioc 0 (T : ℝ) := ⟨half_pos hT.1, half_le_self hT.1.le⟩
  rw [← forecast_linearLimit_conn_eq S hκ (hκ'.le.trans (by norm_num)) hLim hLim' hb] at hv
  have hTsmall : (T : ℝ) ∈ Ioc 0 1 :=
    ⟨hT.1, hT.2.trans ((min_le_left _ _).trans (hT₁.2.trans (by norm_num)))⟩
  exact midpointTransfer_weightedJet_le_internal S hTsmall hκ hκ' hFlow.1.2.1 hAgree hv i y

/-- Internal (#98; J11/E). The absolute forecast row costs the ordinary signed
majorant plus the squared full covariant gradient. -/
theorem abs_iterationTerms_le_majorant_add_gradient_internal (S : YMHSetting n 𝔤 V)
    {γ₁ K t : ℝ} (hK : 0 ≤ K) {B : ℝ → Torus2 → Conn} {H : Torus2 → V}
    {v : TransferRows 𝔤 V} (hB : ContDiff ℝ 2 (B t ∘ torusProj))
    (hv : ContDiff ℝ 2 (v.a t ∘ torusProj)) :
    |iterationTerms S γ₁ K t B H v| ≤ forecastMajorant S γ₁ K t B H v +
      ∑ i : Fin 2, ∑ j : Fin 2,
        ∫ x, ‖covD S.bracket (B t) j (fun y => v.a t y i) x‖ ^ 2 := by
  let J := covariantCurl S (B t) (v.a t)
  let F (x : Torus2) := curvature S (B t) x 0 1
  let q := ∫ x, ‖J x‖ ^ 2
  let d := ∫ x, ‖covCodiff S.bracket (B t) (v.a t) x‖ ^ 2
  let c := 2 * ∫ x, inner ℝ (F x) (J x)
  let b := 2 * ∫ x, inner ℝ (F x) (S.bracket (v.a t x 0) (v.a t x 1))
  let h := K * (eLpNorm H 4 volume).toReal ^ (γ₁ - 4) *
    |∫ x, ‖v.hplus t x‖ ^ 2 * inner ℝ (v.hplus t x) (v.hminus t x)|
  let g := ∑ i : Fin 2, ∑ j : Fin 2,
    ∫ x, ‖covD S.bracket (B t) j (fun y => v.a t y i) x‖ ^ 2
  have he : b = q + d - g :=
    (two_mul_integral_inner_curvature_bracket_eq S (B t) (v.a t) hB hv).1
  have hq : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
  have hd : 0 ≤ d := integral_nonneg fun _ => sq_nonneg _
  have hh : 0 ≤ h :=
    mul_nonneg (mul_nonneg hK (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (abs_nonneg _)
  have hg : 0 ≤ g :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  change |q + c + b + h| ≤ 2 * q + |c| + d + h + g
  apply abs_le.2
  constructor
  · linarith only [he, hq, hd, hh, neg_abs_le c]
  · linarith only [he, hg, le_abs_self c]

/-- Internal (#98; J11/E). At a fixed prepared endpoint, convert the midpoint
value and covariant derivative budgets into the crude absolute second-row bound. -/
theorem abs_transferAddedTerms_le_of_midpoint_jet_internal (S : YMHSetting n 𝔤 V)
    {T M Y : ℝ} (hT : T ∈ Ioc 0 1) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    {B C v : Torus2 → Conn}
    (hC : ∀ x, ‖C x‖ ≤ M * T ^ (-1 / 2 : ℝ))
    (hF : ∀ x, ‖curvature S (B + C) x 0 1‖ ≤ M * T ^ (-5 / 4 : ℝ))
    (hv : ∀ x, ‖v x‖ ≤ Y * T ^ (-1 / 4 : ℝ))
    (hDv : ∀ i : Fin 2, ∀ x, ‖covDOneForm S.bracket B i v x‖ ≤ Y * T ^ (-3 / 4 : ℝ)) :
    let b := ‖S.bracket.toContinuousBilinearMap‖
    let J := 2 * (1 + b * M) * Y
    |transferAddedTerms S (B + C) v| ≤
      (2 * M * (b * Y ^ 2 + J) + J ^ 2) * (volume : Measure Torus2).real univ *
        T ^ (-2 : ℝ) := by
  intro b J
  have hT₀ : 0 ≤ T := hT.1.le
  have hb : 0 ≤ b := norm_nonneg S.bracket.toContinuousBilinearMap
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hComp (x : Torus2) (j : Fin 2) : ‖v x j‖ ≤ Y * T ^ (-1 / 4 : ℝ) :=
    (PiLp.norm_apply_le _ j).trans (hv x)
  have hBracket (x : Torus2) :
      ‖S.bracket (v x 0) (v x 1)‖ ≤ b * Y ^ 2 * T ^ (-1 / 2 : ℝ) := by
    calc
      _ ≤ b * (Y * T ^ (-1 / 4 : ℝ)) * (Y * T ^ (-1 / 4 : ℝ)) := by
        refine (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hComp x 0) hb)
          (hComp x 1) (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show (-1 / 2 : ℝ) = -1 / 4 + -1 / 4 by norm_num, Real.rpow_add hT.1]
        ring
  have hD (i j : Fin 2) (x : Torus2) :
      ‖covD S.bracket (B + C) i (fun y => v y j) x‖ ≤
        (1 + b * M) * Y * T ^ (-3 / 4 : ℝ) := by
    rw [covD_add_connection]
    have hBase := (PiLp.norm_apply_le (covDOneForm S.bracket B i v x) j).trans (hDv i x)
    have hAdd : ‖S.bracket (C x i) (v x j)‖ ≤
        b * (M * T ^ (-1 / 2 : ℝ)) * (Y * T ^ (-1 / 4 : ℝ)) := by
      refine (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ i).trans (hC x)) hb)
        (hComp x j) (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add hBase hAdd).trans_eq ?_)
    rw [show (-3 / 4 : ℝ) = -1 / 2 + -1 / 4 by norm_num, Real.rpow_add hT.1]
    ring
  let R := T ^ (-2 : ℝ)
  let vol := (volume : Measure Torus2).real univ
  have hCurl (x : Torus2) : ‖covariantCurl S (B + C) v x‖ ≤ J * T ^ (-3 / 4 : ℝ) := by
    unfold covariantCurl
    exact (norm_sub_le _ _).trans ((add_le_add (hD 0 1 x) (hD 1 0 x)).trans_eq (by
      dsimp only [J]; ring))
  have hProd {q : ℝ} (hq : (-2 : ℝ) ≤ q) :
      T ^ q ≤ R := Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 hq
  let L (x : Torus2) := curvature S (B + C) x 0 1
  let Z (x : Torus2) := covariantCurl S (B + C) v x
  let Q (x : Torus2) := S.bracket (v x 0) (v x 1)
  have hPairQ : |∫ x, inner ℝ (L x) (Q x)| ≤ M * (b * Y ^ 2) * R * vol := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    refine Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans ?_
    calc
      _ ≤ (M * T ^ (-5 / 4 : ℝ)) * (b * Y ^ 2 * T ^ (-1 / 2 : ℝ)) := by
        exact mul_le_mul (hF x) (hBracket x) (norm_nonneg _) (by positivity)
      _ = M * (b * Y ^ 2) * T ^ (-7 / 4 : ℝ) := by
        rw [show (-7 / 4 : ℝ) = -5 / 4 + -1 / 2 by norm_num, Real.rpow_add hT.1]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hProd (by norm_num)) (by positivity)
  have hPairZ : |∫ x, inner ℝ (L x) (Z x)| ≤ M * J * R * vol := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    refine Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans ?_
    calc
      _ ≤ (M * T ^ (-5 / 4 : ℝ)) * (J * T ^ (-3 / 4 : ℝ)) := by
        exact mul_le_mul (hF x) (hCurl x) (norm_nonneg _)
          (mul_nonneg hM (Real.rpow_nonneg hT.1.le _))
      _ = _ := by
        dsimp only [R]
        rw [show (-2 : ℝ) = -5 / 4 + -3 / 4 by norm_num, Real.rpow_add hT.1]
        ring
  have hSq : |∫ x, ‖Z x‖ ^ 2| ≤ J ^ 2 * R * vol := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (J * T ^ (-3 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hCurl x) 2
      _ = J ^ 2 * T ^ (-3 / 2 : ℝ) := by
        rw [show (-3 / 2 : ℝ) = -3 / 4 + -3 / 4 by norm_num, Real.rpow_add hT.1]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hProd (by norm_num)) (sq_nonneg _)
  change |2 * (∫ x, inner ℝ (L x) (Q x)) + 2 * (∫ x, inner ℝ (L x) (Z x)) +
    ∫ x, ‖Z x‖ ^ 2| ≤ _
  calc
    _ ≤ (2 * (M * (b * Y ^ 2) * R * vol) + 2 * (M * J * R * vol)) + J ^ 2 * R * vol := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) hSq)
      simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      exact add_le_add (mul_le_mul_of_nonneg_left hPairQ (by norm_num))
        (mul_le_mul_of_nonneg_left hPairZ (by norm_num))
    _ = _ := by dsimp only [vol, R]; ring

/-- Internal (#98; J11/E). Remove the half-cap weight from a midpoint jet estimate. -/
theorem forecast_jet_unweight_internal {T z r e : ℝ} (hT : T ∈ Ioc 0 1) (hz : 0 ≤ z)
    (he : r ≤ e) (he₁ : e ≤ 1) {X : ℝ≥0∞} (hX : X ≠ ⊤)
    (h : ENNReal.ofReal ((T / 2) ^ r) * ENNReal.ofReal z ≤ X) :
    z ≤ 2 * X.toReal * T ^ (-e) := by
  have h₂ : 0 < T / 2 := half_pos hT.1
  have hp : (T / 2) ^ e ≤ (T / 2) ^ r :=
    Real.rpow_le_rpow_of_exponent_ge h₂ ((half_le_self hT.1.le).trans hT.2) he
  have hn : (T / 2) ^ r * z ≤ X.toReal := by
    have hh := ENNReal.toReal_mono hX h
    rwa [← ENNReal.ofReal_mul (Real.rpow_nonneg h₂.le _),
      ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg h₂.le _) hz)] at hh
  calc
    z ≤ X.toReal / ((T / 2) ^ e) := (le_div_iff₀ (Real.rpow_pos_of_pos h₂ _)).2
      ((mul_comm z _).le.trans ((mul_le_mul_of_nonneg_right hp hz).trans hn))
    _ = (2 : ℝ) ^ e * X.toReal * T ^ (-e) := by
      rw [Real.div_rpow hT.1.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg hT.1.le]
      rw [div_div_eq_mul_div, div_eq_mul_inv]
      ring
    _ ≤ _ := by
      have hPow : (2 : ℝ) ^ e ≤ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) he₁
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow ENNReal.toReal_nonneg)
        (Real.rpow_nonneg hT.1.le _)

/-- Internal (#98; J11/E). Integrate the crude second-row estimate on a fixed
slab using the higher moment of the weighted midpoint jet. -/
theorem transferAddedTerms_moment_of_midpoint_jet_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T M κ p : ℝ} (hT : T ∈ Ioc 0 1) (hM : 0 ≤ M) (hκ : κ ≤ 1 / 2) (hp : 1 ≤ p)
    {B C : Torus2 → Conn} {v : Ω → Torus2 → Conn}
    (hC : ∀ y, ‖C y‖ ≤ M * T ^ (-1 / 2 : ℝ))
    (hF : ∀ y, ‖curvature S (B + C) y 0 1‖ ≤ M * T ^ (-5 / 4 : ℝ))
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P)
    (hJet : ∀ᵐ x ∂P, ∀ (i : Fin 2) (y : Torus2),
      ENNReal.ofReal ((T / 2) ^ (κ / 2)) * ‖v x y‖ₑ ≤ X x ∧
      ENNReal.ofReal ((T / 2) ^ ((1 + κ) / 2)) * ‖covDOneForm S.bracket B i (v x) y‖ₑ ≤ X x)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (hInt : (∫⁻ x, X x ^ (4 * p) ∂P) ≤ A) :
    let b := ‖S.bracket.toContinuousBilinearMap‖
    let j := 4 * (1 + b * M)
    let K := 1 + (2 * M * (4 * b + j) + j ^ 2) * (volume : Measure Torus2).real univ
    (∫⁻ x, ENNReal.ofReal |transferAddedTerms S (B + C) (v x)| ^ (2 * p) ∂P) ≤
      ENNReal.ofReal ((K * T ^ (-2 : ℝ)) ^ (2 * p)) * (1 + A) := by
  intro b j K
  have hq : 0 < 4 * p := by linarith
  have hp₂ : 0 ≤ 2 * p := by linarith
  have hpow : AEMeasurable (fun x => X x ^ (4 * p)) P :=
    (ENNReal.continuous_rpow_const (y := 4 * p)).measurable.comp_aemeasurable hX
  have hFin : ∀ᵐ x ∂P, X x ≠ ⊤ := by
    filter_upwards [ae_lt_top' hpow (ne_top_of_le_ne_top hA hInt)] with x hx he
    rw [he, ENNReal.top_rpow_of_pos hq] at hx
    exact (lt_irrefl _ hx).elim
  have hb : 0 ≤ b := norm_nonneg S.bracket.toContinuousBilinearMap
  have hj : 0 ≤ j := by dsimp only [j]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let Q := ENNReal.ofReal ((K * T ^ (-2 : ℝ)) ^ (2 * p))
  have hPoint : ∀ᵐ x ∂P, ENNReal.ofReal |transferAddedTerms S (B + C) (v x)| ^ (2 * p) ≤
      Q * (1 + X x ^ (4 * p)) := by
    filter_upwards [hJet, hFin] with x hJet hx
    let Y := max 1 (X x).toReal
    have hY : 1 ≤ Y := le_max_left _ _
    have hY₀ : 0 ≤ Y := zero_le_one.trans hY
    have hY₂ : Y ≤ Y ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hY₀ hY
    have hYx : (X x).toReal ≤ Y := le_max_right _ _
    have hV (y : Torus2) : ‖v x y‖ ≤ (2 * Y) * T ^ (-1 / 4 : ℝ) := by
      refine (forecast_jet_unweight_internal hT (norm_nonneg (v x y))
        (show κ / 2 ≤ 1 / 4 by linarith)
        (by norm_num) hx (by simpa only [ofReal_norm] using (hJet 0 y).1)).trans ?_
      simpa only [neg_div] using
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hYx (show (0 : ℝ) ≤ 2 by norm_num))
          (Real.rpow_nonneg hT.1.le (-1 / 4 : ℝ))
    have hD (i : Fin 2) (y : Torus2) : ‖covDOneForm S.bracket B i (v x) y‖ ≤
        (2 * Y) * T ^ (-3 / 4 : ℝ) := by
      refine (forecast_jet_unweight_internal hT (norm_nonneg (covDOneForm S.bracket B i (v x) y))
        (show (1 + κ) / 2 ≤ 3 / 4 by linarith) (by norm_num) hx
        (by simpa only [ofReal_norm] using (hJet i y).2)).trans ?_
      simpa only [neg_div] using
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hYx (show (0 : ℝ) ≤ 2 by norm_num))
          (Real.rpow_nonneg hT.1.le (-3 / 4 : ℝ))
    have hBound := abs_transferAddedTerms_le_of_midpoint_jet_internal S hT hM
      (mul_nonneg zero_le_two hY₀) hC hF hV hD
    have hJ : 2 * (1 + b * M) * (2 * Y) = j * Y := by dsimp only [j]; ring
    have hPoly : |transferAddedTerms S (B + C) (v x)| ≤
        (K * T ^ (-2 : ℝ)) * (Y ^ 2) := by
      refine hBound.trans ?_
      change (2 * M * (b * (2 * Y) ^ 2 + 2 * (1 + b * M) * (2 * Y)) +
          (2 * (1 + b * M) * (2 * Y)) ^ 2) * _ * _ ≤ _
      rw [hJ]
      have hnon := Real.rpow_nonneg hT.1.le (-2)
      have hVol : 0 ≤ (volume : Measure Torus2).real univ := ENNReal.toReal_nonneg
      dsimp only [K]
      nlinarith only [mul_nonneg hnon (sq_nonneg Y),
        mul_nonneg (show 0 ≤ 2 * M * j * (volume : Measure Torus2).real univ *
          T ^ (-2 : ℝ) by positivity) (sub_nonneg.mpr hY₂)]
    have hYT : ENNReal.ofReal Y ^ (4 * p) ≤ 1 + X x ^ (4 * p) := by
      dsimp only [Y]
      rw [ENNReal.ofReal_max, ENNReal.ofReal_one, ENNReal.ofReal_toReal hx]
      rcases le_total 1 (X x) with h | h
      · rw [max_eq_right h]
        exact le_add_self
      · rw [max_eq_left h, ENNReal.one_rpow]
        exact le_self_add
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hPoly) hp₂).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hK (Real.rpow_nonneg hT.1.le _)),
      ENNReal.mul_rpow_of_nonneg _ _ hp₂, ENNReal.ofReal_pow hY₀,
      ← ENNReal.rpow_natCast_mul, show (↑(2 : ℕ) : ℝ) * (2 * p) = 4 * p by norm_num; ring,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK (Real.rpow_nonneg hT.1.le _)) hp₂]
    exact mul_le_mul_right hYT _
  refine (lintegral_mono_ae hPoint).trans ?_
  have hSum : AEMeasurable (fun x => 1 + X x ^ (4 * p)) P := aemeasurable_const.add hpow
  rw [lintegral_const_mul'' Q hSum,
    lintegral_add_left (f := fun _ : Ω => (1 : ℝ≥0∞)) measurable_const,
    lintegral_const, measure_univ, mul_one]
  exact mul_le_mul_right (add_le_add_right hInt 1) _

omit [FiniteDimensional ℝ 𝔤] in
private theorem forecast_componentContDiff {A : Torus2 → Conn} {k : ℕ∞}
    (hA : ContDiff ℝ k (A ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ k ((fun x => A x j) ∘ torusProj) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA

private theorem forecast_covD_oneFormAct_apply (S : YMHSetting n 𝔤 V)
    (B : Torus2 → Conn) {v : Torus2 → Conn} (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (i j : Fin 2) (x : Torus2) :
    covD (oneFormAct S.bracket) B i v x j = covD S.bracket B i (fun y => v y j) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hv' := hv.differentiable one_ne_zero y
  have hp := p.hasFDerivAt.comp y hv'.hasFDerivAt
  change HasFDerivAt ((fun z => v z j) ∘ torusProj) _ y at hp
  change torusPartial i v (torusProj y) j + _ =
    torusPartial i (fun z => v z j) (torusProj y) + _
  rw [torusPartial_torusProj hv', torusPartial_torusProj hp.differentiableAt, hp.fderiv]
  rfl

private theorem forecast_background_of_initialClass (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn}
    (hB : IsInitialClassFlow S κ T A₀ B) : IsDeterministicBackground S κ T A₀ B := by
  obtain ⟨hFlow, ⟨M, hM⟩, N, hN⟩ := hB
  refine ⟨hFlow, ?_, ?_⟩
  · apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := M))
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [twoFormNorm_curvature_eq_norm] using hM t ht x
  · apply ENNReal.sum_lt_top.mpr
    intro i _
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := N))
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
      show 1 + κ / 2 = (2 + κ) / 2 by ring]
    apply ENNReal.ofReal_le_ofReal
    have h := hN t ht x
    rw [Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01] at h
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _)
      (Real.rpow_nonneg ht.1.le _)).trans h

/-- Internal (#98; J11/E). Retain the sharper curvature exponent in the ordinary
prepared-endpoint estimate so that the curvature and curl cross term is of order T⁻². -/
theorem forecastCarrier_quarterBounds_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∀ {γ₀ : ℝ},
      0 < 1 / 2 - (rOf ϰ)⁻¹ - γ₀⁻¹ - deltaLossOf ϰ →
      0 < (1 - kappaOf ϰ) / 2 - γ₀⁻¹ - deltaLossOf ϰ →
      2 / rOf ϰ ≤ kappaOf ϰ → deltaLossOf ϰ ∈ Icc 0 (1 / 4) →
      ∃ e > (0 : ℝ), ∃ M > (0 : ℝ),
        ∀ {a : ℝ} {T : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S},
          0 < (T : ℝ) → (T : ℝ) ≤ 1 → (T : ℝ) ≤ e →
          IsPrepared S ϰ T z d → PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
          (∀ x, ‖d.C T x‖ ≤ M * (T : ℝ) ^ (-1 / 2 : ℝ)) ∧
          (∀ x, ‖curvature S (d.B T + d.C T) x 0 1‖ ≤ M * (T : ℝ) ^ (-5 / 4 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), exists_deterministicSystemSol_with_estimates S]
    with C₀ hC₀ hExist
  filter_upwards [hExist, deterministicSystemSol_eqOn_of_continuityNorm_lt_top S]
    with ϰ hExist hUnique
  intro γ₀ hSmallA hSmallR hr hδ
  obtain ⟨c, hc, K, hK, hExist⟩ := hExist
  obtain ⟨e, he, hSmall⟩ := AdmissibleRestart.exists_higgs_smallness_threshold
    hc.1 hSmallA hSmallR
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let M := 1 + 4 * K + b * (2 * K) ^ 2
  have hM : 0 < M := by dsimp [M, b]; positivity
  refine ⟨e, he, M, hM, ?_⟩
  intro a T z d hT hT₁ hTe hP hSlab
  let t : ℝ := T
  have ht : t ∈ Ioc 0 t := ⟨hT, le_rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, hB, _, _, _, hSol, hNC, hNH, _⟩ := hP
  obtain ⟨_, hLoss, hSplit, hData, _⟩ := hSlab
  have hTen := AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ t d.B
  have hLoss' := hTen.trans hLoss
  have hBg := forecast_background_of_initialClass S hB
  have hA := (le_max_left _ _).trans hData
  have hR := (le_max_right _ _).trans hData
  have hSmallness : deterministicSmallness S C₀ (kappaOf ϰ) (rOf ϰ) t d.B
      (fun x => S.ρ (d.g 0 x) (z.Hplus x)) d.Hrough ≤ ENNReal.ofReal c := by
    simpa only [deterministicSmallness, one_div] using hSmall hT hTe hLoss' hA hR
  obtain ⟨C, H, hSol', _, _, hC, hH, _⟩ := hExist hT hT₁ hBg hSplit hSmallness
  have hCfin := hC.trans_lt (by
    apply ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hLoss'.trans_lt ENNReal.ofReal_lt_top))
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.pow_lt_top (hA.trans_lt ENNReal.ofReal_lt_top)),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.pow_lt_top (hR.trans_lt ENNReal.ofReal_lt_top))⟩)
  let F := fun s => curvature S (d.B s)
  have hCurv (j : ℕ) (hj : j ≤ 2) (k : ℕ) (hk : k ≤ 10) :
      (1 + curvNorm S d.B F 0 t j) ^ k ≤ gronwallPertLoss S C₀ t d.B 10 :=
    (pow_le_pow_left' (add_le_add_right (curvNorm_mono_k S d.B F 0 t hj) 1) k).trans
      ((pow_le_pow_right₀ le_self_add hk).trans
        (le_mul_of_one_le_left' (one_le_gronwallFactor hC₀ F 0 t)))
  have hHfin := hH.trans_lt (by
    apply ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (((hCurv 1 (by decide) 2 (by decide)).trans hLoss').trans_lt ENNReal.ofReal_lt_top))
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hA.trans_lt ENNReal.ofReal_lt_top),
        hR.trans_lt ENNReal.ofReal_lt_top⟩)
  have hEq := hUnique hT hT₁ hBg hSol hSol' hNC hCfin hNH hHfin t ht
  have hN : deterministicContinuityNorm (oneFormAct S.bracket) d.B t 0 C ≤
      ENNReal.ofReal (2 * K * t ^ (-1 / 2 : ℝ)) := by
    have hpow : ENNReal.ofReal (t ^ (1 / 2 - 2 / rOf ϰ)) ≤
        ENNReal.ofReal (t ^ (1 / 2 - kappaOf ϰ)) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith))
    have hMul (p q : ℝ) :
        ENNReal.ofReal (t ^ p) * ENNReal.ofReal (t ^ q) = ENNReal.ofReal (t ^ (p + q)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]
    have hSq : ENNReal.ofReal (t ^ (-γ₀⁻¹)) ^ (2 : ℕ) =
        ENNReal.ofReal (t ^ (-2 * γ₀⁻¹)) := by
      rw [pow_two, hMul]
      congr 2
      ring
    refine hC.trans ((mul_le_mul' (mul_le_mul' le_rfl hLoss') (add_le_add
      (mul_le_mul' hpow ((pow_le_pow_left' hA 2).trans_eq hSq))
      (mul_le_mul' le_rfl ((pow_le_pow_left' hR 2).trans_eq hSq)))).trans ?_)
    rw [hMul, ← two_mul, show ∀ x y z : ℝ≥0∞, x * y * (2 * z) = (2 * x) * (y * z) by
      intros; ac_rfl, hMul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith [hδ.1])) (by positivity))
  have hFlow := hB.1.2.1
  have hBs := contDiff_torusLift_slice hFlow.1 ht
  have hCs := contDiff_torusLift_slice hSol'.2.1.1 ht
  have hSize (x : Torus2) : ‖C t x‖ ≤ 2 * K * t ^ (-1 / 2 : ℝ) := by
    have hJet := Proofs.shortTime_weightedForceJet_le_of_continuityNorm (oneFormAct S.bracket) hT
      hFlow.1 hSol'.2.1.1 hCfin t ht x 0
    have hValue := hJet.trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hN)
    simpa (disch := positivity) [deterministicForceJetSize, covariantDerivativeWords,
      covariantDerivativeWord, ENNReal.toReal_ofReal] using hValue
  have hGrad (i j : Fin 2) (x : Torus2) :
      ‖covD S.bracket (d.B t) i (fun y => C t y j) x‖ ≤ 2 * K * t ^ (-1 : ℝ) := by
    have hJet := Proofs.shortTime_weightedForceJet_le_of_continuityNorm (oneFormAct S.bracket) hT
      hFlow.1 hSol'.2.1.1 hCfin t ht x 1
    have hWord : ‖covD (oneFormAct S.bracket) (d.B t) i (C t) x‖ ≤
        deterministicForceJetSize (oneFormAct S.bracket) (d.B t) (C t) x 1 := by
      unfold deterministicForceJetSize
      refine List.single_le_sum (fun _ hm => ?_) _
        (List.mem_map.mpr ⟨[i], mem_covariantDerivativeWords_iff.mpr rfl, rfl⟩)
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
      exact norm_nonneg _
    have hWeighted := (mul_le_mul_of_nonneg_left hWord (Real.rpow_nonneg hT.le (1 / 2))).trans
      (show t ^ (1 / 2 : ℝ) * _ ≤ _ from by
        simpa only [Fin.val_one, Nat.cast_one, add_zero] using hJet)
    rw [← forecast_covD_oneFormAct_apply S (d.B t) (hCs.of_le (by simp))]
    apply (PiLp.norm_apply_le _ j).trans
    rw [← show (-1 / 2 : ℝ) - (1 / 2) = -1 by norm_num, Real.rpow_sub hT, ← mul_div_assoc]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hT _)).mpr
    rw [mul_comm]
    exact hWeighted.trans (hN |> ENNReal.toReal_mono ENNReal.ofReal_ne_top |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity)))
  have hBase (x : Torus2) : twoFormNorm (curvature S (d.B t) x) ≤ t ^ (-5 / 4 : ℝ) := by
    have hZero : 1 + curvNorm S d.B F 0 t 0 ≤ gronwallPertLoss S C₀ t d.B 10 := by
      simpa only [pow_one] using hCurv 0 (by decide) 1 (by decide)
    have hCurv₀ := le_add_self.trans (hZero.trans hLoss')
    refine ((ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hT.le _)).mp ?_)
    calc
      _ ≤ ENNReal.ofReal t⁻¹ * curvNorm S d.B F 0 t 0 :=
        (le_iSup (fun y => ENNReal.ofReal (twoFormNorm (curvature S (d.B t) y))) x).trans
          (iSup_twoFormNorm_curvature_le_inv_mul_curvNorm S hFlow ht)
      _ ≤ ENNReal.ofReal t⁻¹ * ENNReal.ofReal (t ^ (-deltaLossOf ϰ)) :=
        mul_le_mul' le_rfl hCurv₀
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le), ← Real.rpow_neg_one t,
          ← Real.rpow_add hT]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁
          (by linarith [hδ.2]))
  have hone : t ^ (-1 : ℝ) ≤ t ^ (-5 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by norm_num)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [hEq.1]
    have hKM : 2 * K ≤ M := by
      dsimp only [M]
      linarith [mul_nonneg (show 0 ≤ b from norm_nonneg S.bracket.toContinuousBilinearMap)
        (sq_nonneg (2 * K))]
    exact (hSize x).trans (mul_le_mul_of_nonneg_right hKM (by positivity))
  · rw [hEq.1, ← twoFormNorm_curvature_eq_norm]
    refine (twoFormNorm_curvature_add_le S
      (fun j => (forecast_componentContDiff hBs j).differentiable (by simp))
      (fun j => (forecast_componentContDiff hCs j).differentiable (by simp)) (hSize x)
      (fun i j => hGrad i j x)).trans ?_
    rw [mul_pow, ← Real.rpow_natCast (t ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hT.le,
      show (-1 / 2 : ℝ) * (↑(2 : ℕ) : ℝ) = -1 by norm_num]
    calc
      _ ≤ t ^ (-5 / 4 : ℝ) + 2 * (2 * K * t ^ (-5 / 4 : ℝ)) +
          b * ((2 * K) ^ 2 * t ^ (-5 / 4 : ℝ)) :=
        add_le_add (add_le_add (hBase x) (by gcongr))
          (by dsimp [b]; gcongr)
      _ = _ := by dsimp only [M]; ring

/-- Internal (#98; J11/E). Uniform (2p)-moments of the second row on a fixed
prepared slab with active midpoint transfer. -/
theorem fixedWindowSecond_moments_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ∀ {γ₀ : ℝ},
      0 < 1 / 2 - (rOf ϰ)⁻¹ - γ₀⁻¹ - deltaLossOf ϰ →
      0 < (1 - kappaOf ϰ) / 2 - γ₀⁻¹ - deltaLossOf ϰ →
      2 / rOf ϰ ≤ kappaOf ϰ →
      ∃ e > (0 : ℝ), ∀ p : ℝ, 1 ≤ p → ∃ Cp > (0 : ℝ),
        ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
          IsCylindricalWiener 𝓕 P W →
          ∀ {a : ℝ} {T : ℝ≥0} {χ ρ : ℝ → ℝ} {z : Split 𝔤 V} {d : Prepared S}
            {Bext : ℝ → Torus2 → Conn},
            (T : ℝ) ∈ Ioc 0 e → χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
            IsCapPreparation S C₀ ϰ T z d Bext → PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
            ∀ v : Ω → C(Torus2, Conn),
              (∀ᵐ x ∂P, ∃ U Z U₁, ModWindowData S ϰ T ((T : ℝ) / 2) χ ρ d
                (W x) U Z U₁ (v x)) →
              (∫⁻ x, ENNReal.ofReal |transferAddedTerms S (d.B T + d.C T) (v x)| ^ (2 * p) ∂P)
                ≤ ENNReal.ofReal (Cp * (T : ℝ) ^ (-4 * p)) := by
  filter_upwards [forecastCarrier_quarterBounds_internal S,
    midpointTransfer_weightedJet_moments_internal.{uLaw} S] with C₀ hCarrier hJet
  filter_upwards [hCarrier, hJet, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)]
    with ϰ hCarrier hJet hϰ
  have hκ : kappaOf ϰ ≤ 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide : (64 : ℕ) ≠ 0)).trans
      (hϰ.2.le.trans (by norm_num))
  have hδ : deltaLossOf ϰ ∈ Icc 0 (1 / 4) :=
    ⟨pow_nonneg hϰ.1.le _,
      (pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide : (256 : ℕ) ≠ 0)).trans
        hϰ.2.le⟩
  intro γ₀ hReg hRough hr
  obtain ⟨e, he, M, hM, hCarrier⟩ := hCarrier hReg hRough hr hδ
  obtain ⟨e', he', N, hN, hJet⟩ := hJet
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let j := 4 * (1 + b * M)
  let K := 1 + (2 * M * (4 * b + j) + j ^ 2) * (volume : Measure Torus2).real univ
  have hK : 0 < K := by dsimp only [K, j, b]; positivity
  refine ⟨min e e', lt_min he he'.1, fun p hp => ?_⟩
  let q := 4 * p
  let A := (N * Real.sqrt q) ^ q
  have hq : 0 < q := by dsimp only [q]; linarith
  have hB : 0 ≤ N * Real.sqrt q := by positivity
  have hA : 0 ≤ A := Real.rpow_nonneg hB _
  refine ⟨K ^ (2 * p) * (1 + A), by positivity, ?_⟩
  intro Ω mΩ P hP 𝓕 W hW a T χ ρ z d Bext hT hχ hρ hD hSlab v hWin
  have hT₁ : (T : ℝ) ∈ Ioc 0 1 :=
    ⟨hT.1, hT.2.trans ((min_le_right _ _).trans (he'.2.trans (by norm_num)))⟩
  obtain ⟨hC, hF⟩ := hCarrier hT.1 hT₁.2 (hT.2.trans (min_le_left _ _)) hD.1 hSlab
  obtain ⟨X, hX, hBounds, hPoint⟩ := hJet hW ⟨hT.1, hT.2.trans (min_le_right _ _)⟩
    hχ hρ hD.1 hD.2.1 hD.2.2.1 hD.2.2.2
  let w := ENNReal.ofReal ((T : ℝ) ^ (-(kappaOf ϰ / 5)))
  have hw : 1 ≤ w := by
    have hNeg : -(kappaOf ϰ / 5) ≤ 0 :=
      neg_nonpos.mpr (div_nonneg (pow_nonneg hϰ.1.le _) (by norm_num))
    have h := Real.rpow_le_rpow_of_exponent_ge hT.1 hT₁.2 hNeg
    simpa only [Real.rpow_zero, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h
  let Y (x : Ω) := w * X x
  have hY : AEMeasurable Y P := aemeasurable_const.mul hX
  have hJ : ∀ᵐ x ∂P, ∀ (i : Fin 2) (y : Torus2),
      ENNReal.ofReal (((T : ℝ) / 2) ^ (kappaOf ϰ / 2)) * ‖v x y‖ₑ ≤ Y x ∧
      ENNReal.ofReal (((T : ℝ) / 2) ^ ((1 + kappaOf ϰ) / 2)) *
        ‖covDOneForm S.bracket (d.B T) i (v x) y‖ₑ ≤ Y x := by
    filter_upwards [hPoint, hWin] with x hx ⟨U, Z, U₁, hWin⟩ i y
    obtain ⟨_, f, hf, hEq⟩ := hWin.2.2 (half_pos hT.1)
    have h := hx hWin.1 hf i y
    rw [hEq] at h
    have hX' : X x ≤ Y x := le_mul_of_one_le_left' hw
    exact ⟨h.1.trans hX', h.2.trans hX'⟩
  have hInt : (∫⁻ x, Y x ^ q ∂P) ≤ ENNReal.ofReal A := by
    have hNorm : eLpNorm Y (ENNReal.ofReal q) P ≤ ENNReal.ofReal (N * Real.sqrt q) :=
      hBounds q (by dsimp only [q]; linarith)
    have hEq : (∫⁻ x, Y x ^ q ∂P) = eLpNorm Y (ENNReal.ofReal q) P ^ q := by
      rw [eLpNorm_eq_eLpNorm' (by simpa using hq) ENNReal.ofReal_ne_top
        hY.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
      simpa only [enorm_eq_self] using
        (lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := Y) (μ := P) hq)
    rw [hEq]
    exact (ENNReal.rpow_le_rpow hNorm hq.le).trans_eq (ENNReal.ofReal_rpow_of_nonneg hB hq.le)
  refine (transferAddedTerms_moment_of_midpoint_jet_internal S hT₁ hM.le hκ hp
    hC hF hY hJ ENNReal.ofReal_ne_top hInt).trans_eq ?_
  change ENNReal.ofReal ((K * (T : ℝ) ^ (-2 : ℝ)) ^ (2 * p)) * (1 + ENNReal.ofReal A) = _
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hA,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hK.le (Real.rpow_nonneg hT.1.le _)) _),
    Real.mul_rpow hK.le (Real.rpow_nonneg hT.1.le _), ← Real.rpow_mul hT.1.le,
    show (-2 : ℝ) * (2 * p) = -4 * p by ring]
  congr 1
  ring

private theorem forecast_windowTransfer_eq (S : YMHSetting n 𝔤 V) {ϰ T h : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2) (hT : T ≤ 1)
    (hh : 0 ≤ h) (hhT : h < T) {χ ρ : ℝ → ℝ} {d : Prepared S}
    (hB : IsYMFlowOn S (Ioc 0 T) d.B) {w : ℝ → TestDual Noise}
    {U U' U₁ U₁' : ℝ → TestDual Conn} {Z Z' : ℝ → TestDual V}
    {v v' : C(Torus2, Conn)}
    (hWin : ModWindowData S ϰ T h χ ρ d w U Z U₁ v)
    (hWin' : ModWindowData S ϰ T h χ ρ d w U' Z' U₁' v') : v = v' := by
  rcases hh.eq_or_lt with hZero | hPos
  · exact (hWin.2.1 hZero.symm).trans (hWin'.2.1 hZero.symm).symm
  obtain ⟨_, f, hf, hv⟩ := hWin.2.2 hPos
  obtain ⟨_, f', hf', hv'⟩ := hWin'.2.2 hPos
  rw [← forecast_linearLimit_conn_eq S hκ (hκ'.le.trans (by norm_num))
    hWin.1 hWin'.1 ⟨hPos, hhT.le⟩] at hf'
  have hLag : T - h ∈ Ioc 0 (1 : ℝ) := ⟨sub_pos.mpr hhT, (sub_le_self T hh).trans hT⟩
  have hShift : IsYMFlowOn S (Icc 0 (T - h)) (fun s => d.B (h + s)) :=
    (hB.comp_const_add h).mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨u, hu, hu0, _⟩ := hf.2.1
  have hU : U h ∈ negHolderSpace (-kappaOf ϰ) := hu0 ▸ hu.1 0 ⟨le_rfl, hLag.1.le⟩
  have he := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ'
    hLag.1 hLag.2 hShift hU).2 f f' hf hf' (T - h) ⟨hLag.1, le_rfl⟩
  exact DFunLike.ext' (hv.symm.trans (he.trans hv'))

section WindowKernels

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "Path" => TestedWienerPath Noise

private theorem forecast_plannedHalf_le (D : ModifiedData S ϰ a ε δ γ₀)
    (k : Coefficients) (b : RestartState S ϰ a ε δ γ₀) :
    plannedHalf D k b ≤ stateCap S ϰ a ε δ γ₀ b / 2 := by
  dsimp only [plannedHalf, halfDelay]
  split_ifs
  · exact le_rfl
  · exact zero_le

/-- Internal (#98; J11/E). Select a jointly measurable incoming transfer for every
state and delay, clamped at the midpoint. Its sections satisfy the window law on each
fixed state and it agrees with the actual transfer at every incoming history. -/
theorem exists_forecastTransfer_kernel_internal (S : YMHSetting n 𝔤 V) :
    ∀ χ ∈ dyadicCutoffClass, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ e ∈ Ioc (0 : ℝ) (1 / 128), ∀ ρ ∈ mollifierClass,
    ∀ {a ε δ γ₀ C₀ Krough : ℝ} {D : ModifiedData S ϰ a ε δ γ₀}
      {k : Coefficients} {E : Set (Input S ϰ a ε δ γ₀)}, ε ∈ Ioc 0 e →
      OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
      let State := RestartState S ϰ a ε δ γ₀
      let Cap := stateCap S ϰ a ε δ γ₀
      ∃ v : (State × ℝ≥0) × Path → C(Torus2, Conn),
        Measurable[_, borel C(Torus2, Conn)] v ∧
        ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
          IsCylindricalWiener 𝓕 P W →
          (∀ b : State, ∀ s : ℝ≥0, ∀ᵐ x ∂P, ∃ U Z U₁,
            ModWindowData S ϰ (Cap b) (min s (Cap b / 2) : ℝ≥0) χ ρ (D.base.plan b)
              (W x) U Z U₁ (v ((b, s), testedWienerPath W x))) ∧
          ∀ {b₀ : State} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}, RunData D k χ ρ P 𝓕 W b₀ R →
            ∀ m : ℕ, (fun x => D.transfer (R.runInput W m x)) =ᵐ[P]
              fun x => v ((R.state m x, plannedHalf D k (R.state m x)),
                testedWienerPath (shiftNoise W (R.t m)) x) := by
  intro χ hχ
  filter_upwards [exists_modifiedWindowMaps_internal.{uLaw} S χ hχ,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hMap hϰ
  obtain ⟨e, he, hMap⟩ := hMap
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ' : kappaOf ϰ < 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide : (64 : ℕ) ≠ 0)).trans_lt
      hϰ.2
  refine ⟨e, he, ?_⟩
  intro ρ hρ a ε δ γ₀ C₀ Krough D k E hε hOrd State Cap
  let X := State × ℝ≥0
  let cap (x : X) := Cap x.1
  let delay (x : X) := min x.2 (cap x / 2)
  let d (x : X) := D.base.plan x.1
  let Bext (x : X) := D.base.continuation x.1
  have hData (b : State) := hOrd.2.2.2.1 b
  have hPrep (b : State) : IsPrepared S ϰ (Cap b) b.val.1 (D.base.plan b) := (hData b).1.1
  have hCap : Measurable cap :=
    (ordinaryRestart_measurableCap_internal hOrd.1 hPrep).comp measurable_fst
  have hDelay : Measurable delay := measurable_snd.min (hCap.div_const _)
  have hPrepM : MeasurablePreparation S d Bext := by
    obtain ⟨hg, hF, hH, hU, hGauge, hQ, hP⟩ := hOrd.1
    refine ⟨fun φ => ⟨(hg φ).1.comp measurable_fst, (hg φ).2.comp measurable_fst⟩,
      fun f hf => (hF f hf).comp (measurable_fst.fst.prodMk measurable_snd),
      hH.comp (measurable_fst.fst.prodMk measurable_snd),
      hU.comp (measurable_fst.fst.prodMk measurable_snd),
      hGauge.comp (measurable_fst.fst.prodMk measurable_snd),
      fun f hf => (hQ f hf).comp (measurable_fst.fst.prodMk measurable_snd),
      hP.comp (measurable_fst.fst.prodMk measurable_snd)⟩
  have hGeometry (x : X) : (cap x : ℝ) ∈ Ioc 0 e ∧ delay x < cap x ∧
      IsInitialClassFlow S (kappaOf ϰ) (cap x) (d x).A₀ (d x).B ∧
      IsCovHeatKernelCurv S S.bracket (cap x) (d x).B (d x).q ∧
      IsCovHeatKernel (higgsAct S) (cap x) (d x).B (d x).p := by
    have hCapPos := ordinaryRestart_preparedCap_range_internal hε x.1 (hPrep x.1)
    have hLt : delay x < cap x :=
      (min_le_right _ _).trans_lt (half_lt_self (NNReal.coe_pos.mp hCapPos.1))
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, _, hp⟩ := hPrep x.1
    exact ⟨hCapPos, hLt, (hData x.1).2.2.2.2, hq, hp⟩
  obtain ⟨U, Z, U₁, v, _, G, hG, hFull, hv, _, _, hPath⟩ :=
    hMap ρ hρ cap delay d Bext hCap hDelay hPrepM hGeometry
  refine ⟨v, hv, ?_⟩
  intro Ω mΩ P hP 𝓕 W hW
  constructor
  · intro b s
    filter_upwards [hFull P 𝓕 W hW (b, s)] with x hx
    have hReg : RegularNoisePath (W x) := ⟨hW.isDistribution_apply x, hW.continuous x⟩
    exact ⟨_, _, _, (hPath (b, s) (W x) hReg hx).1⟩
  · intro b₀ R hR m
    let θ (x : Ω) : X := (R.state m x, plannedHalf D k (R.state m x))
    have hθ : Measurable[R.G m] θ :=
      ((hR.2.2.2.1 m).1).prodMk (hR.2.2.2.1 m).2.2.1
    let N := testedWienerPath (shiftNoise W (R.clock m))
    let ν := P.map (testedWienerPath W)
    have hN : Measurable N := hW.measurable_testedWienerPath_shiftNoise (R.stop m)
    have hθ' := hθ.mono (R.G.le m) le_rfl
    have hLaw : P.map (fun x => (θ x, N x)) = (P.map θ).prod ν := by
      have h := map_restrict_historyKernel (M := ⟨R.G m, R.G.le m⟩) hN hθ
        (fun hB => hW.map_restrict_testedWienerPath_shiftNoise (R.stop m) (clock_ne_top hR m) hB)
        (K := id) measurable_id (A := univ) MeasurableSet.univ
      simpa only [N, ν, Measure.restrict_univ, id_eq, Measure.map_id] using h
    have hHit : ∀ᵐ x ∂P, (θ x, N x) ∈ G := by
      apply (ae_map_iff (hθ'.prodMk hN).aemeasurable hG).1
      change ∀ᵐ y ∂P.map (fun x => (θ x, N x)), y ∈ G
      rw [hLaw]
      exact (Measure.ae_prod_iff_ae_ae hG).2 (Eventually.of_forall fun q =>
        (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
          (hG.preimage measurable_prodMk_left)).2 (hFull P 𝓕 W hW q))
    filter_upwards [hHit, hR.2.2.2.2 m] with x hx hxRun
    let w := shiftNoise W (R.t m) x
    have hReg : RegularNoisePath w := ⟨hW.isDistribution_shiftNoise (R.t m) x,
      hW.continuous_shiftNoise (R.t m) x⟩
    have hWin := (hPath (θ x) w hReg hx).1
    have hClamp : delay (θ x) = plannedHalf D k (R.state m x) :=
      min_eq_left (forecast_plannedHalf_le D k (R.state m x))
    rw [hClamp] at hWin
    let hT := (hGeometry (θ x)).1
    have hHalf := forecast_plannedHalf_le D k (R.state m x)
    have hGap : (plannedHalf D k (R.state m x) : ℝ) < Cap (R.state m x) :=
      (NNReal.coe_le_coe.mpr hHalf |>.trans_eq (NNReal.coe_div _ _)).trans_lt (half_lt_self hT.1)
    exact forecast_windowTransfer_eq S hκ hκ' (hT.2.trans (he.2.trans (by norm_num)))
      (NNReal.coe_nonneg _) hGap (hData (R.state m x)).2.2.2.2.1.2.1
      hxRun.2.2.2.2.2.1 hWin

end WindowKernels

section ConditionalRows

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
  {χ ρ : ℝ → ℝ} {b₀ : RestartState S ϰ a ε δ γ₀}

local notation "Fresh" => (TestedWienerPath Conn × TestedWienerPath V)

/-- Internal (#98; J11/E). An incoming-history parameter can be held fixed when
integrating a measurable nonnegative functional of the restarted tested path. -/
theorem forecast_condLExp_eq_incoming_integral_internal {W : Ω → ℝ → TestDual Noise}
    [IsProbabilityMeasure P]
    (hW : IsCylindricalWiener 𝓕 P W) (hR : RunData D k χ ρ P 𝓕 W b₀ R)
    (m : ℕ) {X : Type*} [MeasurableSpace X] {θ : Ω → X} (hθ : Measurable[R.G m] θ)
    {J : X × TestedWienerPath Noise → ℝ≥0∞} (hJ : Measurable J) :
    condLExp (R.G m) P (fun x => J (θ x, testedWienerPath (shiftNoise W (R.t m)) x)) =ᵐ[P]
      fun x => ∫⁻ y, J (θ x, y) ∂(P.map (testedWienerPath W)) := by
  let G : Set.Iic mΩ := ⟨R.G m, R.G.le m⟩
  let N := testedWienerPath (shiftNoise W (R.t m))
  let ν := P.map (testedWienerPath W)
  let g (x : Ω) := ∫⁻ y, J (θ x, y) ∂ν
  have hN := hW.measurable_testedWienerPath_shiftNoise (R.stop m)
  have hθ' := hθ.mono G.property le_rfl
  have hg : Measurable[G.1] g := (hJ.lintegral_prod_right' (ν := ν)).comp hθ
  have hTrim : IsFiniteMeasure (P.trim G.property) := isFiniteMeasure_trim G.property
  refine (ae_eq_condLExp G.property P (fun x => J (θ x, N x)) hg ?_).symm
  intro A hA
  let μ := P.restrict A
  have hLaw := map_restrict_historyKernel (M := G) hN hθ
    (fun hB => hW.map_restrict_testedWienerPath_shiftNoise (R.stop m) (clock_ne_top hR m) hB)
    hJ hA
  calc
    _ = ∫⁻ q, (∫⁻ y, J (q, y) ∂ν) ∂(μ.map θ) :=
      (lintegral_map (hJ.lintegral_prod_right' (ν := ν)) hθ').symm
    _ = ∫⁻ z, J z ∂((μ.map θ).prod ν) := (lintegral_prod J hJ.aemeasurable).symm
    _ = ∫⁻ r, r ∂(((μ.map θ).prod ν).map J) := (lintegral_map measurable_id hJ).symm
    _ = _ := by
      rw [← hLaw]
      exact lintegral_map measurable_id (hJ.comp (hθ'.prodMk hN))

private theorem exists_measurable_transferAddedTerms (S : YMHSetting n 𝔤 V)
    {X : Type*} [MeasurableSpace X] {A v : X → Torus2 → Conn}
    (hA : Measurable[_, borel Conn] (Function.uncurry A))
    (hv : Measurable[_, borel Conn] (Function.uncurry v)) :
    ∃ K : X → ℝ, Measurable K ∧ ∀ x,
      ContDiff ℝ 1 (A x ∘ torusProj) → ContDiff ℝ 1 (v x ∘ torusProj) →
      K x = transferAddedTerms S (A x) (v x) := by
  borelize 𝔤 Conn
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  let A' := CertificateSize.Field.deterministic (Y := Unit) (fun x (_ : ℝ) => A x)
    (hA.comp (measurable_fst.prodMk measurable_snd.snd))
  let v' := CertificateSize.Field.deterministic (Y := Unit) (fun x (_ : ℝ) => v x)
    (hv.comp (measurable_fst.prodMk measurable_snd.snd))
  let pr (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  let cA i := A'.mapContinuous (pr i) (pr i).continuous
  let cv i := v'.mapContinuous (pr i) (pr i).continuous
  let ix (x : X) : X × TestedWienerPath Unit := (x, fun _ => 0)
  let atZero (p : X × Torus2) := (ix p.1, (0 : ℝ), p.2)
  have hAt : Measurable atZero :=
    (measurable_fst.prodMk measurable_const).prodMk (measurable_const.prodMk measurable_snd)
  let Db (i j : Fin 2) (p : X × Torus2) := ((cA j).partial i).value (ix p.1) 0 p.2
  let Dv (i j : Fin 2) (p : X × Torus2) :=
    (CertificateSize.Field.covariant S.bracket A' i (cv j)).value (ix p.1) 0 p.2
  have hDb (i j : Fin 2) : Measurable (Db i j) := ((cA j).partial i).measured.comp hAt
  have hDv (i j : Fin 2) : Measurable (Dv i j) :=
    (CertificateSize.Field.covariant S.bracket A' i (cv j)).measured.comp hAt
  let bracket (B : X → Torus2 → Conn) (p : X × Torus2) := S.bracket (B p.1 p.2 0) (B p.1 p.2 1)
  have hBr {B : X → Torus2 → Conn}
      (hB : Measurable (Function.uncurry B)) : Measurable (bracket B) :=
    ((S.bracket.toContinuousBilinearMap.continuous.comp (pr 0).continuous).clm_apply
      (pr 1).continuous).measurable.comp hB
  let F (p : X × Torus2) := Db 0 1 p - Db 1 0 p + bracket A p
  let J (p : X × Torus2) := Dv 0 1 p - Dv 1 0 p
  have hF : Measurable F := ((hDb 0 1).sub (hDb 1 0)).add (hBr hA)
  have hJ : Measurable J := (hDv 0 1).sub (hDv 1 0)
  let K (x : X) := 2 * (∫ y, inner ℝ (F (x, y)) (bracket v (x, y))) +
    2 * (∫ y, inner ℝ (F (x, y)) (J (x, y))) + (∫ y, ‖J (x, y)‖ ^ 2)
  have hI {f : X × Torus2 → ℝ} (hf : Measurable f) :
      Measurable (fun x => ∫ y, f (x, y)) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  refine ⟨K, (((hI (hF.inner (hBr hv))).const_mul 2).add
    ((hI (hF.inner hJ)).const_mul 2)).add (hI (hJ.norm.pow_const 2)), ?_⟩
  intro x hAs hvs
  have hDbEq (i j : Fin 2) (y : Torus2) :
      Db i j (x, y) = torusPartial i (fun z => A x z j) y :=
    (cA j).partial_eq rfl i y
      (CertificateSize.differentiableAt_torusLine (forecast_componentContDiff hAs j) i y)
  have hDvEq (i j : Fin 2) (y : Torus2) :
      Dv i j (x, y) = covD S.bracket (A x) i (fun z => v x z j) y :=
    CertificateSize.Field.covariant_eq S.bracket A' (cv j) rfl rfl i y
      (CertificateSize.differentiableAt_torusLine (forecast_componentContDiff hvs j) i y)
  have hFEq (y : Torus2) : F (x, y) = curvature S (A x) y 0 1 := by
    simp only [F, hDbEq, curvature, bracket]
  have hJEq (y : Torus2) : J (x, y) = covariantCurl S (A x) (v x) y := by
    simp only [J, hDvEq, covariantCurl]
  simp only [K, hFEq, hJEq, bracket, transferAddedTerms]

/-- Internal (#98; J11/E). The active transfer is differentiable at the positive lag. -/
theorem forecast_transfer_smooth_internal {ϰ T s : ℝ}
    {χ ρ : ℝ → ℝ} {d : Prepared S} {w : ℝ → TestDual Noise}
    {U U₁ : ℝ → TestDual Conn} {Z : ℝ → TestDual V} {v : C(Torus2, Conn)}
    (hWin : ModWindowData S ϰ T s χ ρ d w U Z U₁ v) (hs : 0 < s) (hsT : s < T) :
    ContDiff ℝ 1 (⇑v ∘ torusProj) := by
  obtain ⟨_, f, hf, hEnd⟩ := hWin.2.2 hs
  rw [← hEnd]
  exact (contDiff_torusLift_slice hf.1.1 ⟨sub_pos.mpr hsT, le_rfl⟩).of_le (by simp)

/-- Internal (#98; J11/E). The unrestricted second-row absolute moment at the
incoming history follows from the fixed-state Gaussian estimate. -/
theorem secondForecast_moments_internal (S : YMHSetting n 𝔤 V) :
    ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ∀ {γ₀ : ℝ},
      0 < 1 / 2 - (rOf ϰ)⁻¹ - γ₀⁻¹ - deltaLossOf ϰ →
      0 < (1 - kappaOf ϰ) / 2 - γ₀⁻¹ - deltaLossOf ϰ →
      2 / rOf ϰ ≤ kappaOf ϰ →
      ∃ e > (0 : ℝ), ∀ p : ℝ, 1 ≤ p → ∃ Cp > (0 : ℝ), ∀ ρ ∈ mollifierClass,
        ∀ {a ε δ Krough : ℝ} {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
          {E : Set (Input S ϰ a ε δ γ₀)}, ε ∈ Ioc 0 e →
          OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
          ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
            IsCylindricalWiener 𝓕 P W →
            ∀ {b₀ : RestartState S ϰ a ε δ γ₀} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕},
              RunData D k χ ρ P 𝓕 W b₀ R → ∀ m : ℕ,
              condLExp (R.G m) P (absMomentIntegrand (2 * p) (R.second D k W (m + 1))) ≤ᵐ[P]
                fun x => ENNReal.ofReal (Cp * R.T (m + 1) x ^ (-4 * p)) := by
  classical
  intro χ hχ
  filter_upwards [fixedWindowSecond_moments_internal.{uLaw} S] with C₀ hMoment
  filter_upwards [hMoment, exists_forecastTransfer_kernel_internal.{uLaw} S χ hχ]
    with ϰ hMoment hKernel
  obtain ⟨e₀, he₀, hKernel⟩ := hKernel
  intro γ₀ hReg hRough hr
  obtain ⟨e₁, he₁, hMoment⟩ := hMoment hReg hRough hr
  refine ⟨min e₀ e₁, lt_min he₀.1 he₁, ?_⟩
  intro p hp
  obtain ⟨Cp, hCp, hMoment⟩ := hMoment p hp
  refine ⟨Cp, hCp, ?_⟩
  intro ρ hρ a ε δ Krough D k E hε hOrd Ω mΩ P hP 𝓕 W hW b₀ R hR m
  borelize Conn C(Torus2, Conn)
  obtain ⟨v, hvM, hvLaw⟩ := hKernel ρ hρ ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ hOrd
  obtain ⟨hSections, hDiag⟩ := hvLaw hW
  let B := RestartState S ϰ a ε δ γ₀
  let T := stateCap S ϰ a ε δ γ₀
  let X := (B × ℝ≥0) × TestedWienerPath Noise
  let A (b : B) := (D.base.plan b).B (T b) + (D.base.plan b).C (T b)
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
  have hvM' : Measurable (Function.uncurry (fun x : X => ⇑(v x))) := by
    refine (measurable_uncurry_of_continuous_of_measurable
      (u := fun y x => v x y) (fun x => (v x).continuous) ?_).comp measurable_swap
    intro y
    exact (continuous_eval_const y).measurable.comp hvM
  obtain ⟨K, hK, hKval⟩ := exists_measurable_transferAddedTerms S hAM hvM'
  let J (x : X) := if x.1.2 = 0 then 0 else ENNReal.ofReal |K x| ^ (2 * p)
  have hJ : Measurable J :=
    Measurable.ite (measurableSet_eq_fun measurable_fst.snd measurable_const) measurable_const
      ((ENNReal.continuous_rpow_const (y := 2 * p)).measurable.comp
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hK)))
  let θ (x : Ω) := (R.state m x, plannedHalf D k (R.state m x))
  have hθ : Measurable[R.G m] θ := ((hR.2.2.2.1 m).1).prodMk (hR.2.2.2.1 m).2.2.1
  have hp₀ : 0 < 2 * p := by linarith
  have hEq : absMomentIntegrand (2 * p) (R.second D k W (m + 1)) =ᵐ[P] fun x =>
      J (θ x, testedWienerPath (shiftNoise W (R.t m)) x) := by
    filter_upwards [hDiag hR m, hR.2.2.2.2 m] with x hd hx
    let b := R.state m x
    let s := plannedHalf D k b
    let i : X := (θ x, testedWienerPath (shiftNoise W (R.t m)) x)
    by_cases hs : s = 0
    · simp [absMomentIntegrand, ModifiedRun.second, ModifiedRun.active, J, θ, b, s, hs,
        ENNReal.zero_rpow_of_pos hp₀]
    · have hPos : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
      have hle : (s : ℝ) ≤ T b / 2 := by
        exact_mod_cast forecast_plannedHalf_le D k b
      have hLt : (s : ℝ) < T b := hle.trans_lt (half_lt_self (hCap b).1)
      have hvs : ContDiff ℝ 1 (⇑(v i) ∘ torusProj) := by
        rw [← hd]
        exact forecast_transfer_smooth_internal hx.2.2.2.2.2.1 hPos hLt
      have hKx := hKval i (hAS b) hvs
      have hActive : x ∈ R.active D k (m + 1) := hs
      simp only [absMomentIntegrand, ModifiedRun.second, ite_eq_left hActive]
      change ENNReal.ofReal |transferAddedTerms S (A b) (D.transfer (R.runInput W m x))| ^
        (2 * p) = J i
      rw [hd]
      change _ = if s = 0 then 0 else ENNReal.ofReal |K i| ^ (2 * p)
      rw [ite_eq_right hs, hKx]
  refine (condLExp_congr_ae (mΩ := R.G m) hEq).le.trans
    ((forecast_condLExp_eq_incoming_integral_internal hW hR m hθ hJ).le.trans ?_)
  exact Eventually.of_forall fun x => by
    let b := R.state m x
    let s := plannedHalf D k b
    let g (y : TestedWienerPath Noise) := J (θ x, y)
    have hg : Measurable g := hJ.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ y, g y ∂P.map (testedWienerPath W)) ≤ ENNReal.ofReal (Cp * (T b : ℝ) ^ (-4 * p))
    rw [lintegral_map hg hW.measurable_testedWienerPath]
    by_cases hs : s = 0
    · change (∫⁻ y, (if s = 0 then 0 else ENNReal.ofReal
        |K ((b, s), testedWienerPath W y)| ^ (2 * p)) ∂P) ≤ _
      simp only [ite_eq_left hs, lintegral_zero, zero_le]
    have hHalf : s = T b / 2 := by
      dsimp only [s, plannedHalf, halfDelay] at hs ⊢
      split_ifs at hs ⊢
      · rfl
      · exact (hs rfl).elim
    let v₀ (y : Ω) := v ((b, s), testedWienerPath W y)
    have hDelay : ((min s (T b / 2) : ℝ≥0) : ℝ) = (T b : ℝ) / 2 := by
      rw [hHalf, min_self, NNReal.coe_div, NNReal.coe_two]
    have hSection := hSections b s
    change ∀ᵐ y ∂P, ∃ U Z U₁, ModWindowData S ϰ (T b) (min s (T b / 2) : ℝ≥0)
      χ ρ (D.base.plan b) (W y) U Z U₁ (v₀ y) at hSection
    have hAt : ∀ᵐ y ∂P, ∃ U Z U₁, ModWindowData S ϰ (T b) ((T b : ℝ) / 2)
        χ ρ (D.base.plan b) (W y) U Z U₁ (v₀ y) := by
      simpa only [hDelay] using hSection
    have hInt : (fun y => J (θ x, testedWienerPath W y)) =ᵐ[P] fun y =>
        ENNReal.ofReal |transferAddedTerms S (A b) (v₀ y)| ^ (2 * p) := by
      filter_upwards [hAt] with y ⟨U, Z, U₁, hWin⟩
      have hts := (hCap b).1
      have hvs := forecast_transfer_smooth_internal hWin (half_pos hts) (half_lt_self hts)
      have hK' := hKval ((b, s), testedWienerPath W y) (hAS b) hvs
      change (if s = 0 then 0 else ENNReal.ofReal |K ((b, s), testedWienerPath W y)| ^ (2 * p)) = _
      rw [ite_eq_right hs, hK']
    change (∫⁻ y, J (θ x, testedWienerPath W y) ∂P) ≤ _
    rw [lintegral_congr_ae hInt]
    exact hMoment hW (hCap b) hχ hρ (hData b).1 (hData b).2.1 v₀ hAt

/-- Internal (#98; J11/E). A measurable relation on the mixed history and the
observed component paths holds almost surely on the observations exactly when almost
every history section satisfies it under the product of the fresh component laws. -/
theorem firstForecast_freshSections_iff_internal {W : Ω → ℝ → TestDual Noise}
    [IsProbabilityMeasure P]
    (hW : IsCylindricalWiener 𝓕 P W) (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    (m : ℕ) {A : Set (Ω × Fresh)}
    (hA : MeasurableSet[(R.H D k W (m + 1)).prod inferInstance] A) :
    (∀ᵐ x ∂P, (x, testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
      testedHiggsPath (shiftNoise W (R.t m)) x) ∈ A) ↔
    ∀ᵐ x ∂P, ∀ᵐ y ∂((P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W))),
      (x, y) ∈ A := by
  let H : Set.Iic mΩ := ⟨R.H D k W (m + 1), (hRun.2.1 m).2.1⟩
  let ν := (P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W))
  let N (x : Ω) : Fresh :=
    (testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
      testedHiggsPath (shiftNoise W (R.t m)) x)
  have hId : Measurable[mΩ, H.1] (id : Ω → Ω) := measurable_id'' H.property
  have hd := (hRun.1.2.2.2.1 m).2.2.1
  have hπeq : R.plannedMidpoint D k m =
      (fun x => R.t m x + ((plannedHalf D k ∘ R.state m) x : WithTop ℝ≥0)) := rfl
  have hπ : IsStoppingTime 𝓕 (R.plannedMidpoint D k m) :=
    stoppingTime_add_stoppedDelay (R.stop m) hd
  have hN : Measurable N := by
    borelize Conn V Noise
    apply Measurable.prodMk
    · exact Measurable.of_eval fun j =>
        ((WithLp.continuous_fst 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
          (hW.measurable_shiftNoise hπ j.1 j.2.1)
    · exact Measurable.of_eval fun j =>
        ((WithLp.continuous_snd 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
          (hW.measurable_shiftNoise (R.stop m) j.1 j.2.1)
  have hLaw := @IsCylindricalWiener.map_restrict_historyKernel_partialHistory
    Ω 𝔤 V mΩ _ _ _ _ _ _ 𝓕 P W hW inferInstance (R.t m) (R.stop m)
    (clock_ne_top hRun.1 m) (plannedHalf D k ∘ R.state m) hd
    Ω (Ω × Fresh) H.1 (H.1.prod inferInstance) id (@measurable_id Ω H.1) id
    (@measurable_id (Ω × Fresh) (H.1.prod inferInstance)) univ MeasurableSet.univ
  have hMap : @Measure.map Ω (Ω × Fresh) mΩ (H.1.prod inferInstance)
      (fun x => (x, N x)) P =
      @Measure.prod Ω Fresh H.1 inferInstance (@Measure.map Ω Ω mΩ H.1 id P) ν := by
    simpa only [N, ν, hπeq,
      Measure.restrict_univ, id_eq, Measure.map_id] using hLaw
  let μ := @Measure.map Ω Ω mΩ H.1 id P
  have hStep : (∀ᵐ x ∂P, (x, N x) ∈ A) ↔ ∀ᵐ z ∂(@Measure.prod Ω Fresh H.1 _ μ ν), z ∈ A := by
    rw [← hMap]
    exact (@mem_ae_map_iff Ω (Ω × Fresh) mΩ (H.1.prod inferInstance) P
      (fun x => (x, N x)) ⟨_, hId.prodMk hN, Filter.EventuallyEq.rfl⟩ A hA).symm
  have hProd : (∀ᵐ z ∂(@Measure.prod Ω Fresh H.1 _ μ ν), z ∈ A) ↔
      ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (x, y) ∈ A := by
    let : MeasurableSpace Ω := H.1
    exact Measure.ae_prod_iff_ae_ae hA
  have hMeas : MeasurableSet[H.1] {x | ∀ᵐ y ∂ν, (x, y) ∈ A} := by
    let : MeasurableSpace Ω := H.1
    simp only [ae_iff]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := ν) hA.compl) measurable_const
  exact hStep.trans (hProd.trans
    (@ae_map_iff Ω Ω mΩ H.1 P id ⟨_, hId, Filter.EventuallyEq.rfl⟩ _ hMeas))

/-- Internal (#98; J11/E). Measurable kernels agreeing along the stopped
observations agree in almost every fresh-law section. -/
theorem firstForecast_freshKernels_eq_internal {W : Ω → ℝ → TestDual Noise}
    [IsProbabilityMeasure P]
    (hW : IsCylindricalWiener 𝓕 P W) (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    (m : ℕ) {K K' : Ω × Fresh → ℝ}
    (hK : Measurable[(R.H D k W (m + 1)).prod inferInstance, borel ℝ] K)
    (hK' : Measurable[(R.H D k W (m + 1)).prod inferInstance, borel ℝ] K')
    (hEq : ∀ᵐ x ∂P,
      let y := (testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
        testedHiggsPath (shiftNoise W (R.t m)) x)
      K (x, y) = K' (x, y)) :
    ∀ᵐ x ∂P,∀ᵐ y ∂((P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W))),
      K (x, y) = K' (x, y) := by
  have hA : MeasurableSet[(R.H D k W (m + 1)).prod inferInstance]
      {z : Ω × Fresh | K z = K' z} := by
    let : MeasurableSpace (Ω × Fresh) := (R.H D k W (m + 1)).prod inferInstance
    exact measurableSet_eq_fun hK hK'
  exact (firstForecast_freshSections_iff_internal hW hRun m hA).1 hEq

/-- Internal (#98; J11/E). The active energy estimate at the incoming history
and the first-row bound under the fresh component laws. -/
@[expose] def ForecastBranchMomentsAt
    (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients) (R : ModifiedRun S ϰ a ε δ γ₀ 𝓕)
    (P : Measure Ω) (W : Ω → ℝ → TestDual Noise) (Cp : ℝ → ℝ) : Prop :=
  ∀ p ≥ 1, ∀ m : ℕ,
    let j := m + 1
    (condLExp (R.G m) P ((R.active D k j).indicator (fun x => R.XstarENN D k W j x ^ p))
      ≤ᵐ[P] (R.active D k j).indicator
        (fun x => ENNReal.ofReal (Cp p * R.T j x ^ (-10 * p)))) ∧
    ∃ K : Ω × Fresh → ℝ,
      Measurable[(R.H D k W j).prod inferInstance, borel ℝ] K ∧
      (R.firstForecast D k W (j + 1) =ᵐ[P] fun x => K (x,
        testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
        testedHiggsPath (shiftNoise W (R.t m)) x)) ∧
      (fun x => ∫⁻ y, ENNReal.ofReal |K (x, y)| ^ (2 * p)
        ∂((P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W)))) ≤ᵐ[P]
          fun x => ENNReal.ofReal (Cp p * R.T₂ D k W j x ^ (-4 * p))

/-- Internal (#98; J11/E). Assemble the unrestricted moment conclusions from
the two energy branches, a crude second-row estimate, and a fresh-law first-row estimate. -/
theorem unrestrictedAt_of_branch_and_fresh_moments_internal {W : Ω → ℝ → TestDual Noise}
    [IsProbabilityMeasure P]
    (hW : IsCylindricalWiener 𝓕 P W) (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    {C : ℝ} (hC : 0 < C) {Cp Cs : ℝ → ℝ}
    (hInactive : ∀ (m : ℕ) (p : ℝ), 0 ≤ p →
      condLExp (R.G m) P ((R.active D k (m + 1))ᶜ.indicator
        (fun x => R.XstarENN D k W (m + 1) x ^ p)) ≤ᵐ[P]
        (R.active D k (m + 1))ᶜ.indicator
          (fun x => ENNReal.ofReal (C ^ p * R.T (m + 1) x ^ (-10 * p))))
    (hSecond : ∀ p ≥ 1, ∀ m : ℕ,
      condLExp (R.G m) P (absMomentIntegrand (2 * p) (R.second D k W (m + 1))) ≤ᵐ[P]
        fun x => ENNReal.ofReal (Cs p * R.T (m + 1) x ^ (-4 * p)))
    (hMoments : ForecastBranchMomentsAt D k R P W Cp) :
    UnrestrictedAt D k R P W (fun p => max (max (C ^ p) (Cp p)) (Cs p)) := by
  classical
  intro p hp
  have hMaxC : C ^ p ≤ max (max (C ^ p) (Cp p)) (Cs p) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hMaxP : Cp p ≤ max (max (C ^ p) (Cp p)) (Cs p) :=
    (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨(Real.rpow_pos_of_pos hC p).trans_le hMaxC, ?_⟩
  intro m
  let j := m + 1
  let A := R.active D k j
  let X (x : Ω) := R.XstarENN D k W j x ^ p
  have hT (x : Ω) : 0 ≤ R.T j x := NNReal.coe_nonneg _
  have hT₂ (x : Ω) : 0 ≤ R.T₂ D k W j x := NNReal.coe_nonneg _
  obtain ⟨hActive, K, hK, hEq, hIntegral⟩ := hMoments p hp m
  obtain ⟨hX, hS, hF⟩ := unrestrictedForecast_measurable_internal hW hRun m
  refine ⟨hX, hS, hF, ?_, ?_, ?_⟩
  · have hmA : MeasurableSet A :=
      R.G.le m A (((hRun.1.2.2.2.1 m).2.2.1 (measurableSet_singleton 0)).compl)
    have hmX : AEMeasurable X P :=
      (ENNReal.continuous_rpow_const (y := p)).measurable.comp_aemeasurable hX
    have hSplit : A.indicator X + Aᶜ.indicator X = X := by
      funext x
      by_cases hx : x ∈ A <;> simp [hx]
    have hAdd := condLExp_add_left (mΩ := R.G m) (Aᶜ.indicator X) (hmX.indicator hmA)
    rw [hSplit] at hAdd
    filter_upwards [hAdd, hActive, hInactive m p (zero_le_one.trans hp)] with x hAdd hA hI
    calc
      _ ≤ A.indicator (fun x => ENNReal.ofReal (Cp p * R.T j x ^ (-10 * p))) x +
          Aᶜ.indicator (fun x => ENNReal.ofReal (C ^ p * R.T j x ^ (-10 * p))) x :=
        hAdd.le.trans (add_le_add hA hI)
      _ ≤ _ := by
        by_cases hx : x ∈ A
        · have hxc : x ∉ Aᶜ := fun hc => hc hx
          simp only [indicator_of_mem hx, indicator_of_notMem hxc, add_zero]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hMaxP (Real.rpow_nonneg (hT x) _))
        · simp only [indicator_of_notMem hx, indicator_of_mem (show x ∈ Aᶜ from hx), zero_add]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hMaxC (Real.rpow_nonneg (hT x) _))
  · have hSupport := secondForecast_condLExp_indicator_internal hRun m
      (show 0 < 2 * p by linarith)
    filter_upwards [hSupport, hSecond p hp m] with x hEq hS
    rw [hEq]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      exact hS.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (hT x) _)))
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  · refine (firstForecast_condLExp_eq_component_integral_internal hW hRun m (2 * p) hK hEq).le.trans
      (hIntegral.trans ?_)
    exact Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hMaxP (Real.rpow_nonneg (hT₂ x) _))

end ConditionalRows

/-- Internal (#98; J11/E). The deterministic endpoint inequalities hold in the small range. -/
theorem eventually_forecastMoment_parameters_internal :
    ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      0 < 1 / 2 - (rOf ϰ)⁻¹ - γ₀⁻¹ - deltaLossOf ϰ ∧
      0 < (1 - kappaOf ϰ) / 2 - γ₀⁻¹ - deltaLossOf ϰ ∧
      2 / rOf ϰ ≤ kappaOf ϰ := by
  filter_upwards [self_mem_nhdsWithin (s := Ioi (2 : ℝ))] with γ₀ hγ₀
  have hγ : (2 : ℝ) < γ₀ := hγ₀
  have hInv : γ₀⁻¹ < 1 / 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ
  let g := 1 / 2 - γ₀⁻¹
  have hg : 0 < g := sub_pos.mpr hInv
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
    (show 0 < g / 4 by positivity))] with ϰ hϰ
  have hϰ₁ := hϰ.2.trans_le (min_le_left _ _)
  have hϰg : ϰ < g / 4 := hϰ.2.trans_le (min_le_right _ _)
  have hPow (n : ℕ) (hn : n ≠ 0) : ϰ ^ n ≤ ϰ :=
    pow_le_of_le_one hϰ.1.le (hϰ₁.le.trans (by norm_num)) hn
  have hκ : kappaOf ϰ ≤ ϰ := hPow 64 (by decide)
  have hδ : deltaLossOf ϰ ≤ ϰ := hPow 256 (by decide)
  have hrInv : (rOf ϰ)⁻¹ = ϰ ^ (128 : ℕ) := by
    unfold rOf
    rw [zpow_neg, inv_inv]
    rfl
  have hr : (rOf ϰ)⁻¹ ≤ ϰ := hrInv.le.trans (hPow 128 (by decide))
  dsimp only [g] at hϰg
  refine ⟨by linarith, by linarith, ?_⟩
  rw [div_eq_mul_inv, hrInv, show (128 : ℕ) = 64 + 64 by decide, pow_add]
  change 2 * (kappaOf ϰ * kappaOf ϰ) ≤ kappaOf ϰ
  have h : 2 * kappaOf ϰ ≤ 1 := by linarith
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg hϰ.1.le _) h

/-- Internal (#98; J11/E). Intersect the uniform intervals and use the same
coefficient record to combine the inactive energy estimate with the branch moments. -/
theorem unrestrictedForecastGoal_of_branch_and_fresh_moments_internal (S : YMHSetting n 𝔤 V)
    (hMoments : ForModifiedRuns.{uLaw} S (ℝ → ℝ → ℝ)
      fun _ _ _ C _ _ {_ _ _ δ _ _} [_] _ D k R P W =>
        ForecastBranchMomentsAt D k R P W (C δ)) :
    unrestrictedForecastGoal.{uLaw, _, _} S := by
  unfold unrestrictedForecastGoal
  unfold ForModifiedRuns at hMoments ⊢
  intro χ hχ
  classical
  filter_upwards [inactiveForecastEnergy_moment_internal.{uLaw} S, hMoments χ hχ,
    secondForecast_moments_internal.{uLaw} S χ hχ] with C₀ hInactive hMoments hSecond
  filter_upwards [hInactive, hMoments, eventually_forecastMoment_parameters_internal]
    with γ₀ hInactive hMoments hParams
  filter_upwards [hInactive, hMoments] with γ₁ hInactive hMoments
  filter_upwards [hInactive, hMoments] with a hInactive hMoments
  filter_upwards [hInactive, hMoments, hSecond, hParams] with ϰ hInactive hMoments hSecond hParams
  obtain ⟨e, he, C, hC, hInactive⟩ := hInactive
  obtain ⟨e', he', hSecond⟩ := hSecond hParams.1 hParams.2.1 hParams.2.2
  obtain ⟨c₄max, cᵣmax, hc₄max, hcᵣmax, hMoments⟩ := hMoments
  refine ⟨c₄max, cᵣmax, hc₄max, hcᵣmax, ?_⟩
  intro c₄ hc₄ cᵣ hcᵣ Krough hKrough
  obtain ⟨Kmin, hKmin, hMoments⟩ := hMoments c₄ hc₄ cᵣ hcᵣ Krough hKrough
  refine ⟨Kmin, hKmin, ?_⟩
  intro Kmid hKmid
  obtain ⟨ε₀, hε₀, hMoments⟩ := hMoments Kmid hKmid
  refine ⟨min (min e e') ε₀, ⟨lt_min (lt_min he he') hε₀.1, (min_le_right _ _).trans hε₀.2⟩, ?_⟩
  intro ε hε
  obtain ⟨Cmin, hCmin, hMoments⟩ := hMoments ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  refine ⟨Cmin, hCmin, ?_⟩
  intro Cchange hCchange
  obtain ⟨δ₀, hδ₀, Cp, hMoments⟩ := hMoments Cchange hCchange
  let Cs (p : ℝ) := if hp : 1 ≤ p then (hSecond p hp).choose else 1
  refine ⟨δ₀, hδ₀, fun δ p => max (max (C ^ p) (Cp δ p)) (Cs p), ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hProb 𝓕 hRC W hW hNull L₀ hL₀ z hz hA hH R hRun
  refine unrestrictedAt_of_branch_and_fresh_moments_internal hW hRun hC
    (hInactive ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩ rfl hOrd hRun.1)
    ?_ (hMoments ρ hρ δ hδ D E hOrd P 𝓕 W hW hNull L₀ hL₀ z hz hA hH R hRun)
  intro p hp m
  dsimp only [Cs]
  rw [dite_eq_left hp]
  exact (hSecond p hp).choose_spec.2 ρ hρ
    ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩ hOrd hW hRun.1 m

end YangMillsGlobal.Modified

end
