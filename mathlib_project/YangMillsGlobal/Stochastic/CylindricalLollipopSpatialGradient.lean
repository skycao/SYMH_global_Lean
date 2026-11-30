/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Heat.BackwardKernelEquation
public import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
public import YangMillsGlobal.Heat.RayTransportSpatialIncrement
public import YangMillsGlobal.Stochastic.DerivativeCurvatureBandMoments
public import YangMillsGlobal.YMFlow.Bracket

import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.ParametrixGaussianConvolution
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Stochastic.FluctuationGradientBounds
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The covariant terminal gradient on a lollipop window -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The squared first covariant spatial derivative of the actual kernel, over
the full lollipop lag range. Composition at `t - (t - s) / 4` keeps the
broadened heat-kernel time within the available Gaussian bound.
This supports the spatial supremum in the short-lag estimate of TeX L11593–11605. -/
theorem eventually_exists_norm_sq_lollipop_terminalGradient_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {s t : ℝ}, 0 < s → s < t → t ≤ U → t - s ≤ 2 →
        ∀ (j : Fin 2) (y x : Torus2),
        ‖curvatureTerminalGradientKernel S B q j s y t x‖ ^ 2 ≤
          C * M.toReal * ((t - s)⁻¹ ^ 3 * Real.exp (-(dist x y ^ 2 / (22 * (t - s)))) ^ 2) := by
  obtain ⟨A, hA, hGrad⟩ := exists_norm_curvatureTerminalGradientKernel_le_comp
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨D, hD, hHeat⟩ := exists_torusHeatKernel_eight_mul_le_gaussian
  let K := ‖S.bracket.toContinuousBilinearMap‖
  let C := (A * D) ^ 2 * (4096 / 121) * max 1 (2 * K) ^ 2
  have hC : 0 < C := by dsimp only [C]; positivity
  filter_upwards [eventually_ge_atTop (8 * K)] with C₀ hC₀
  have hC₀₀ : 0 ≤ C₀ := (by dsimp only [K]; positivity : 0 ≤ 8 * K).trans hC₀
  refine ⟨hC₀₀, C, hC, ?_⟩
  intro U B hB q hq M hM s t hs hst ht hlag j y x
  let d := t - s
  let r := t - d / 4
  let b := d / 4
  let τ := 11 * d / 32
  have hd : 0 < d := sub_pos.mpr hst
  have hb : 0 < b := by dsimp only [b]; positivity
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hτ₁ : τ ≤ 1 := by dsimp only [τ, d]; linarith
  have hsr : s < r := by dsimp only [r, d]; linarith
  have hrt : r < t := sub_lt_self _ hb
  have htb : t - r = b := by dsimp only [r, b]; ring
  have hLag : t - r ≤ 1 := by dsimp only [r, d]; linarith
  have hTime : 8 * (t - r) + (r - s) = 8 * τ := by dsimp only [r, τ, d]; ring
  let J := ∫ u in s..t, ⨆ z : Torus2, ‖curvature S (B u) z 0 1‖
  let W := weightedCurvatureGradient01L1 S S.bracket B r t
  let E := Real.exp (-(dist x y ^ 2 / (22 * d)))
  let L := d⁻¹ ^ 3 * E ^ 2
  have hW : 0 ≤ W := by
    dsimp only [W, weightedCurvatureGradient01L1]
    apply intervalIntegral.integral_nonneg_of_forall hrt.le
    intro u
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
      (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hHeat' : torusHeatKernel (8 * τ) (x - y) ≤ D * E / τ := by
    simpa only [E, ← dist_eq_norm, ← neg_div, show 64 * τ = 22 * d by dsimp only [τ]; ring] using
      hHeat hτ hτ₁ (x - y)
  have hRaw : ‖curvatureTerminalGradientKernel S B q j s y t x‖ ≤
      (A * D * Real.exp (4 * K * J) * (1 + W)) * (1 / Real.sqrt b * (1 / τ) * E) := by
    have h := hGrad S hB hq hs hsr hrt ht hLag j y x
    rw [hTime, htb] at h
    change _ ≤ A * Real.exp (4 * K * J) * (1 + W) / Real.sqrt b *
      torusHeatKernel (8 * τ) (x - y) at h
    have hWeight : 0 ≤ A * Real.exp (4 * K * J) * (1 + W) / Real.sqrt b := by positivity
    refine h.trans ((mul_le_mul_of_nonneg_left hHeat' hWeight).trans_eq ?_)
    ring
  have hScale : (1 / Real.sqrt b * (1 / τ) * E) ^ 2 = (4096 / 121) * L := by
    simp only [L, mul_pow, div_pow, one_pow, Real.sq_sqrt hb.le]
    dsimp only [b, τ]
    field_simp [hd.ne']
    ring
  have hSquared : ‖curvatureTerminalGradientKernel S B q j s y t x‖ ^ 2 ≤
      ((A * D) ^ 2 * (4096 / 121)) * Real.exp (4 * K * J) ^ 2 * (1 + W) ^ 2 * L := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hRaw 2).trans_eq ?_
    rw [mul_pow, hScale]
    ring
  let F := fun u => curvature S (B u)
  let G := gronwallFactor C₀ F 0 U
  let P := 1 + curvNorm S B F 0 U 2
  have hExp : ENNReal.ofReal (Real.exp (4 * K * J) ^ 2) ≤ G := by
    rw [pow_two, ← Real.exp_add, show 4 * K * J + 4 * K * J = 8 * K * J by ring]
    exact (ofReal_exp_curvature01_le_gronwallFactor S B (by positivity) hst.le).trans
      ((gronwallFactor_mono_const hC₀ F s t).trans
        (gronwallFactor_mono_interval hC₀₀ F hs.le ht))
  have hSmooth : ContDiffOn ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc r t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (prod_mono
      (fun _ hu => ⟨(hs.trans hsr).trans_le hu.1, hu.2.trans ht⟩) Subset.rfl)
  have hP : 1 + curvNorm S B F r t 1 ≤ P := by
    exact add_le_add le_rfl ((curvNorm_mono_interval S B F (hs.trans hsr).le ht 1).trans
      (curvNorm_mono_k S B F 0 U (by decide : 1 ≤ 2)))
  have hWeighted : ENNReal.ofReal ((1 + W) ^ 2) ≤ ENNReal.ofReal (max 1 (2 * K) ^ 2) * P ^ 2 :=
    (ofReal_one_add_weightedCurvatureGradient01L1_sq_le_curvNorm S hrt.le hSmooth).trans
      (mul_le_mul_right (pow_le_pow_left' hP 2) _)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC.le ENNReal.toReal_nonneg) hL)).1
  refine (ENNReal.ofReal_le_ofReal hSquared).trans ?_
  have hM₀ : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  simp only [ENNReal.ofReal_mul' hL, ENNReal.ofReal_mul' (sq_nonneg (1 + W)),
    ENNReal.ofReal_mul' (sq_nonneg (Real.exp (4 * K * J))),
    ENNReal.ofReal_mul' hM₀, ENNReal.ofReal_toReal hM]
  refine (mul_le_mul_left (mul_le_mul' (mul_le_mul_right hExp _) hWeighted) _).trans_eq ?_
  change _ = ENNReal.ofReal C * (G * P ^ 2) * ENNReal.ofReal L
  rw [show C = ((A * D) ^ 2 * (4096 / 121)) * max 1 (2 * K) ^ 2 by rfl,
    ENNReal.ofReal_mul' (sq_nonneg (max 1 (2 * K)))]
  ac_rfl

/-- Integrating over the source position reduces the squared gradient's
lag singularity to order two, uniformly in the terminal position
for the short-lag estimate of TeX L11593–11605. -/
theorem eventually_exists_integral_norm_sq_lollipop_terminalGradient_le
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {s t : ℝ}, 0 < s → s < t → t ≤ U → t - s ≤ 2 →
        ∀ (j : Fin 2) (x : Torus2),
        (∫ y, ‖curvatureTerminalGradientKernel S B q j s y t x‖ ^ 2) ≤
          C * M.toReal * (t - s)⁻¹ ^ 2 := by
  filter_upwards [eventually_exists_norm_sq_lollipop_terminalGradient_le S] with C₀ h
  obtain ⟨hC₀, C, hC, hPoint⟩ := h
  refine ⟨hC₀, (22 * Real.pi) * C, by positivity, ?_⟩
  intro U B hB q hq M hM s t hs hst ht hlag j x
  let d := t - s
  let τ := 11 * d / 2
  have hd : 0 < d := sub_pos.mpr hst
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  let A := (22 * Real.pi) * C * M.toReal * d⁻¹ ^ 2
  have hBt : Continuous (B t) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hB.1 (show t ∈ Ioc 0 U from ⟨hs.trans hst, ht⟩)).continuous
  let s₀ : Ioo (0 : ℝ) t := ⟨s, hs, hst⟩
  have hCont : Continuous (fun y => curvatureTerminalGradientKernel S B q j s y t x) :=
    (fluctuation_continuous_terminalGradient S ht hBt hq j).comp
      ((continuous_const (y := s₀)).prodMk (continuous_id.prodMk (continuous_const (y := x))))
  have hInt : Integrable (fun y => ‖curvatureTerminalGradientKernel S B q j s y t x‖ ^ 2) :=
    (hCont.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hHeatCont : Continuous (fun y => torusHeatKernel τ (y - x)) :=
    (continuous_torusHeatKernel hτ).comp (continuous_id.sub continuous_const)
  have hLe (y : Torus2) : ‖curvatureTerminalGradientKernel S B q j s y t x‖ ^ 2 ≤
      A * torusHeatKernel τ (y - x) := by
    have hExp : Real.exp (-(dist x y ^ 2 / (22 * d))) ^ 2 =
        Real.exp (-(‖y - x‖ ^ 2) / (2 * τ)) := by
      rw [pow_two, ← Real.exp_add, dist_comm x y, dist_eq_norm]
      congr 1
      dsimp only [τ]
      ring
    have hHeat := gaussian_le_torusHeatKernel hτ (y - x)
    rw [inv_mul_le_iff₀ (by positivity : 0 < 4 * Real.pi * τ)] at hHeat
    calc
      _ ≤ (C * M.toReal * d⁻¹ ^ 3) * Real.exp (-(‖y - x‖ ^ 2) / (2 * τ)) := by
        rw [← hExp, mul_assoc]
        exact hPoint hB hq hM hs hst ht hlag j y x
      _ ≤ (C * M.toReal * d⁻¹ ^ 3) * ((4 * Real.pi * τ) * torusHeatKernel τ (y - x)) :=
        mul_le_mul_of_nonneg_left hHeat (by positivity)
      _ = _ := by
        dsimp only [A, τ]
        field_simp [hd.ne']
        ring
  calc
    _ ≤ ∫ y, A * torusHeatKernel τ (y - x) :=
      integral_mono hInt ((hHeatCont.const_mul A).integrable_of_hasCompactSupport
        (.of_compactSpace _)) hLe
    _ = A := by
      rw [integral_const_mul, integral_sub_right_eq_self, integral_torusHeatKernel hτ, mul_one]

private theorem oneFormKernelConnection_eq_oneFormAct_apply
    (act : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤) (B : Torus2 → OneFormVal 𝔤)
    (j : Fin 2) (x : Torus2) (v : OneFormVal 𝔤) :
    oneFormKernelConnection act B j x v = oneFormAct act (B x j) v := by
  classical
  apply PiLp.ext
  intro i
  change (∑ l : Fin 2, act (if l = i then B x j else 0) (v l)) = act (B x j) (v i)
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    simp [hli]
  · simp

/-- Differentiate the applied terminal column along a lifted linear ray. -/
theorem hasDerivAt_terminalKernel_column_ray {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U s t : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hq : Proofs.IsPositiveGapSmooth q U) (hs : 0 < s) (hst : s < t) (ht : t ≤ U)
    (y : Torus2) (x δ : Fin 2 → ℝ) (v : E) (r : ℝ) :
    HasDerivAt (fun a : ℝ => q s y t (torusProj (x + a • δ)) v)
      (∑ j, δ j • torusPartial j (q s y t) (torusProj (x + r • δ)) v) r := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let F := q s (torusProj η) t ∘ torusProj
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hq.comp_contDiff
    (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
    (fun _ => ⟨hs, hst, ht⟩)
  have h₁ := hF.differentiable (by simp) (x + r • δ)
  have hLine : HasDerivAt (fun a : ℝ => x + a • δ) δ r := by
    simpa using ((hasDerivAt_id r).smul_const δ).const_add x
  have h := (h₁.hasFDerivAt.comp_hasDerivAt r hLine).clm_apply (hasDerivAt_const r v)
  refine h.congr_deriv ?_
  let L := fderiv ℝ F (x + r • δ)
  have hδ : (∑ j, δ j • (Pi.single j (1 : ℝ) : Fin 2 → ℝ)) = δ := by
    funext i
    fin_cases i <;> simp [Pi.single_apply]
  calc
    _ = (L δ) v := by simp only [L, map_zero, add_zero]
    _ = (L (∑ j, δ j • Pi.single j (1 : ℝ))) v := by rw [hδ]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply, smul_apply]
      simp only [L, F, torusPartial_torusProj h₁]

/-- The actual kernel column changes along the terminal spatial ray by the
integral of its directional covariant derivative, using the fixed-time
parallel transport for the terminal connection, for the short-lag spatial
supremum in TeX L11593–11605. -/
theorem norm_lollipop_terminalColumn_sub_transportAlongRay_le
    (S : YMHSetting n 𝔤 V) {U s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 U) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket U B q) (hs : 0 < s) (hst : s < t) (ht : t ≤ U)
    (y : Torus2) (x δ : Fin 2 → ℝ) (v : OneFormVal 𝔤) :
    let hSlice : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
        (Icc t t ×ˢ univ) := hB.1.continuousOn.mono (prod_mono
          (fun _ hz => ⟨(hs.trans hst).trans_le hz.1, hz.2.trans ht⟩) Subset.rfl)
    let P := transportAlongRay (oneFormAct S.bracket)
      (Proofs.oneFormAct_skew S.bracket S.inner_bracket_left) hSlice x 0 δ 1
    ‖q s y t (torusProj (x + δ)) v - P (q s y t (torusProj x) v)‖ ≤
      ∫ r in (0 : ℝ)..1,
        ‖∑ j, δ j • curvatureTerminalGradientKernel S B q j s y t (torusProj (x + r • δ)) v‖ := by
  intro hSlice P
  let z (r : ℝ) := torusProj (x + r • δ)
  let F (r : ℝ) := q s y t (z r) v
  let D (r : ℝ) := ∑ j, δ j • torusPartial j (q s y t) (z r) v
  let G (r : ℝ) := ∑ j, δ j • curvatureTerminalGradientKernel S B q j s y t (z r) v
  have hZ : Continuous z := torusProj_isOpenQuotientMap.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hBt : Continuous (B t) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hB.1 (show t ∈ Ioc 0 U from ⟨hs.trans hst, ht⟩)).continuous
  let s₀ : Ioo (0 : ℝ) t := ⟨s, hs, hst⟩
  have hG : Continuous G := by
    refine continuous_finsetSum _ (fun j _ => ?_)
    have hj : Continuous (fun r => curvatureTerminalGradientKernel S B q j s y t (z r)) :=
      (fluctuation_continuous_terminalGradient S ht hBt hq j).comp
      ((continuous_const (y := s₀)).prodMk ((continuous_const (y := y)).prodMk hZ))
    exact (hj.clm_apply (continuous_const (y := v))).const_smul (δ j)
  have hID (r : ℝ) : D r + oneFormAct S.bracket (connectionAlongRay B t x 0 δ r) (F r) = G r := by
    simp only [D, F, G, z, curvatureTerminalGradientKernel, covDTerminalKernel,
      add_apply, ContinuousLinearMap.comp_apply, smul_add,
      Finset.sum_add_distrib, oneFormKernelConnection_eq_oneFormAct_apply, connectionAlongRay,
      mul_zero, add_zero, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h := norm_sub_transportAlongRay_zero_apply_le_integral (oneFormAct S.bracket)
    (Proofs.oneFormAct_skew S.bracket S.inner_bracket_left) hSlice le_rfl x δ hG.norm
    (f := F) (f' := D) (fun r _ =>
      (hasDerivAt_terminalKernel_column_ray hq.1 hs hst ht y x δ v r).hasDerivWithinAt)
    (fun r _ => by rw [hID r])
  simpa only [F, z, zero_smul, one_smul, add_zero] using h

end YangMillsGlobal

end
