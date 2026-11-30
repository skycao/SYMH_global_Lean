/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.CovHolderNormCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv

import YangMillsGlobal.Heat.CovariantHolderNormBounds
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Outgoing midpoint smoothing for the curvature lollipop -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem curvatureHeatGradientFactor_le_sqrt_gronwallPertLoss
    (S : YMHSetting n 𝔤 V) {C₀ U a b : ℝ}
    (hC₀ : 8 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 U) B)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ U) (hM : gronwallPertLoss S C₀ U B 2 ≠ ⊤) :
    curvatureHeatGradientFactor S S.bracket B a b ≤
      max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖) *
        Real.sqrt (gronwallPertLoss S C₀ U B 2).toReal := by
  let K := max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)
  let F := fun r => curvature S (B r)
  let G := gronwallFactor C₀ F 0 U
  let P := 1 + curvNorm S B F 0 U 2
  let M := gronwallPertLoss S C₀ U B 2
  let W := weightedCurvatureGradient01L1 S S.bracket B a b
  let J := ∫ r in a..b, ⨆ x : Torus2, ‖Proofs.curvatureHeatPotential S S.bracket (B r) x‖
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hC₀₀ : 0 ≤ C₀ := (by positivity : 0 ≤ 8 * ‖S.bracket.toContinuousBilinearMap‖).trans hC₀
  have hE : ENNReal.ofReal (Real.exp (2 * J) ^ 2) ≤ G := by
    rw [pow_two, ← Real.exp_add, show 2 * J + 2 * J = 4 * J by ring]
    refine (ofReal_exp_curvatureHeatPotential_le_gronwallFactor S B (by norm_num : (0 : ℝ) ≤ 4)
      hab).trans ((gronwallFactor_mono_const ?_ F a b).trans
      (gronwallFactor_mono_interval hC₀₀ F ha.le hb))
    convert hC₀ using 1
    ring
  have hSmooth : ContDiffOn ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a b ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (prod_mono
      (fun _ hr => ⟨ha.trans_le hr.1, hr.2.trans hb⟩) Subset.rfl)
  have hP : 1 + curvNorm S B F a b 1 ≤ P :=
    add_le_add le_rfl ((curvNorm_mono_interval S B F ha.le hb 1).trans
      (curvNorm_mono_k S B F 0 U (by decide : 1 ≤ 2)))
  have hW : ENNReal.ofReal ((1 + W) ^ 2) ≤ ENNReal.ofReal (K ^ 2) * P ^ 2 :=
    (ofReal_one_add_weightedCurvatureGradient01L1_sq_le_curvNorm S hab hSmooth).trans
      (mul_le_mul_right (pow_le_pow_left' hP 2) _)
  have hSquared : ENNReal.ofReal (curvatureHeatGradientFactor S S.bracket B a b ^ 2) ≤
      ENNReal.ofReal (K ^ 2) * M := by
    change ENNReal.ofReal ((Real.exp (2 * J) * (1 + W)) ^ 2) ≤
      ENNReal.ofReal (K ^ 2) * (G * P ^ 2)
    rw [mul_pow, ENNReal.ofReal_mul' (sq_nonneg _)]
    exact (mul_le_mul' hE hW).trans_eq (by ac_rfl)
  apply (le_abs_self _).trans
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)).mp
  rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM]
  exact hSquared

omit [FiniteDimensional ℝ 𝔤] in
private theorem norm_covDOneForm_le_covariantGradient
    (act : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤) (A : Torus2 → OneFormVal 𝔤)
    (v : Torus2 → OneFormVal 𝔤) (i : Fin 2) (x : Torus2) :
    ‖covDOneForm act A i v x‖ ≤ ‖covariantGradientOneForm act A v x‖ := by
  have h (j : Fin 2) :
      ‖covDOneForm act A i v x j‖ ≤ ‖covariantGradientOneForm act A v x j‖ := by
    change ‖covariantGradientOneForm act A v x j i‖ ≤ _
    exact PiLp.norm_apply_le _ i
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2

/-- Splitting the outgoing propagation at its time midpoint controls the
first covariant derivative by the weighted value bound, with a square-root
curvature loss. This is the deterministic reduction in TeX lines 11589–11599. -/
theorem eventually_exists_covHolderNormCurv_le_of_lollipop_value_bound (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {b H κ A : ℝ}, 0 ≤ b → b + H ≤ U → H ≤ 1 → 0 ≤ A →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)} {v : ℝ → Torus2 → OneFormVal 𝔤},
        IsCovHeatPropagationCurv S S.bracket κ H (fun t => B (b + t)) u₀ v →
        (∀ t ∈ Ioc 0 H, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ A) →
        covHolderNormCurv S S.bracket κ (-κ) H (fun t => B (b + t)) u₀ ≤
          max (ENNReal.ofReal A)
            (ENNReal.ofReal (2 * (C * (2 : ℝ) ^ (κ / 2) * Real.sqrt M.toReal * A))) := by
  obtain ⟨Cgrad, hCgrad, hGrad⟩ :=
    exists_norm_covariantCurvatureHeatGradientIntegral_le (n := n) (𝔨 := 𝔤) (V := V) (E := 𝔤)
  let K := max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let C := Real.sqrt 2 * Cgrad * K
  filter_upwards [eventually_ge_atTop (8 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ hC₀
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro U B hB q hq M hM b H κ A hb hHU hH hA u₀ v hv hval
  let L := C * (2 : ℝ) ^ (κ / 2) * Real.sqrt M.toReal * A
  have hL : 0 ≤ L := by dsimp only [L, C]; positivity
  have hShift : IsYMFlowOn S (Ioc 0 H) (fun r => B (b + r)) :=
    (hB.comp_const_add b).mono fun r hr =>
      show b + r ∈ Ioc 0 U from
        ⟨add_pos_of_nonneg_of_pos hb hr.1, (add_le_add_right hr.2 b).trans hHU⟩
  have hHH : H ≤ U - b := by linarith
  have hqShift := IsCovHeatKernelCurv.mono_horizon S S.bracket hHH
    (IsCovHeatKernelCurv.comp_const_add S S.bracket hb hq)
  have hgrad (t : ℝ) (ht : t ∈ Ioc 0 H) (x : Torus2) (i : Fin 2) :
      t ^ ((1 + κ) / 2) * ‖covDOneForm S.bracket (B (b + t)) i (v t) x‖ ≤ L := by
    let s := t / 2
    have hs : 0 < s := half_pos ht.1
    have hst : s < t := by dsimp only [s]; linarith only [ht.1]
    have hsH : s ∈ Ioc 0 H := ⟨hs, hst.le.trans ht.2⟩
    let g : C(Torus2, OneFormVal 𝔤) :=
      ⟨v s, continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice hv.1.1 hsH).continuous⟩
    have hpow : 0 < s ^ (κ / 2) := Real.rpow_pos_of_pos hs _
    have hgn : ‖g‖ ≤ A / s ^ (κ / 2) := by
      apply (ContinuousMap.norm_le g (div_nonneg hA hpow.le)).mpr
      intro y
      change ‖v s y‖ ≤ A / s ^ (κ / 2)
      rw [le_div_iff₀ hpow, mul_comm]
      exact hval s hsH y
    have hData : s ^ (κ / 2) * ‖g‖ ≤ A := by
      rw [mul_comm]
      exact (le_div_iff₀ hpow).mp hgn
    have hbs : 0 < b + s := add_pos_of_nonneg_of_pos hb hs
    have hbst : b + s < b + t := add_lt_add_right hst b
    have hbt : b + t ≤ U := (add_le_add_right ht.2 b).trans hHU
    have hLag : b + t - (b + s) = s := by dsimp only [s]; ring
    obtain ⟨J, hJ, hJ'⟩ := exists_covariantCurvatureHeatJet S S.bracket hq hbs hbst hbt g
    have hRestart : v t = J.1.1 := funext fun y =>
      (hv.eq_kernelIntegral_of_pos hShift hqShift hs hst ht.2 y).trans (hJ y).symm
    have hLag₁ : b + t - (b + s) ≤ 1 := by rw [hLag]; exact hst.le.trans (ht.2.trans hH)
    have hActual := hGrad S S.bracket S.bracket_act S.inner_bracket_left
      hB hq hbs hbst hbt hLag₁ g x
    have hLoss := curvatureHeatGradientFactor_le_sqrt_gronwallPertLoss S hC₀ hB
      hbs hbst.le hbt hM
    have htPow : t ^ ((1 + κ) / 2) = t ^ (κ / 2) * Real.sqrt t := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht.1]
      congr 1
      ring
    have hSplit : t ^ (κ / 2) = (2 : ℝ) ^ (κ / 2) * s ^ (κ / 2) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs.le]
      congr 1
      dsimp only [s]
      ring
    have hSqrt : Real.sqrt t = Real.sqrt 2 * Real.sqrt s := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      dsimp only [s]
      ring
    calc
      _ ≤ t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B (b + t)) (v t) x‖ :=
        mul_le_mul_of_nonneg_left (norm_covDOneForm_le_covariantGradient _ _ _ _ _)
          (Real.rpow_nonneg ht.1.le _)
      _ ≤ t ^ ((1 + κ) / 2) * (Cgrad * (K * Real.sqrt M.toReal) * ‖g‖ / Real.sqrt s) := by
        rw [hRestart, hJ' x]
        apply mul_le_mul_of_nonneg_left (hActual.trans _) (Real.rpow_nonneg ht.1.le _)
        rw [hLag]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLoss hCgrad.le) (norm_nonneg _))
          (Real.sqrt_nonneg _)
      _ = (C * (2 : ℝ) ^ (κ / 2) * Real.sqrt M.toReal) * (s ^ (κ / 2) * ‖g‖) := by
        rw [htPow, hSplit, hSqrt]
        dsimp only [C]
        field_simp [(Real.sqrt_pos.2 hs).ne']
      _ ≤ L := mul_le_mul_of_nonneg_left hData (by dsimp only [C]; positivity)
  unfold covHolderNormCurv
  calc
    _ ≤ covHolderNormOf (fun t i => covDOneForm S.bracket (B (b + t)) i) (-κ) H v :=
      iInf_le_of_le v (iInf_le_of_le hv le_rfl)
    _ ≤ max (ENNReal.ofReal A) (ENNReal.ofReal L + ENNReal.ofReal L) :=
      covHolderNormOf_le_of_weighted_value_derivative hval hgrad
    _ = _ := by rw [← ENNReal.ofReal_add hL hL, two_mul]

end YangMillsGlobal
