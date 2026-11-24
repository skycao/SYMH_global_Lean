module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelSpaceTimeWords
import YangMillsGlobal.Heat.ParametrixGaussianConvolution
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Terminal variation of a covariant lollipop kernel

The terminal time letter gives a derivative bound at a fixed positive
source time. On comparable positive lags its Gaussian remains integrable
after taking a difference between terminal slices. -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The time derivative of the actual curvature heat kernel on an interior
terminal slice, with the order-two Gaussian loss. -/
theorem eventually_exists_norm_deriv_terminal_isCovHeatKernelCurv_le_gaussian
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {u t : ℝ}, 0 < u → u < t → t < U → t - u ≤ 1 → ∀ y x : Torus2,
        ‖deriv (fun r => q u y r x) t‖ ≤
          (C * M.toReal) * ((t - u)⁻¹ ^ 2 * Real.exp (-(c * dist x y ^ 2 / (t - u)))) := by
  filter_upwards [Proofs.exists_isCovHeatKernelCurv_terminalSpaceTimeWord_gaussian S] with C₀ h
  obtain ⟨hC₀, c, hc, hWord⟩ := h
  obtain ⟨C, hC, hWord⟩ := hWord 2
  refine ⟨hC₀, c, C, hc, hC, ?_⟩
  intro U B hB q hq M hM u t hu hut htU hlag y x
  have hGen : deriv (fun r => q u y r x) t =
      Proofs.mixedKernelRow (oneFormAct S.bracket) B q U [none] [] 0 u y t x := by
    change deriv (fun r => q u y r x) t = derivWithin (fun r => q u y r x) (Ioc 0 U) t
    rw [derivWithin_of_mem_nhds (Ioc_mem_nhds (hu.trans hut) htU)]
  have h := hWord hB hq hu hut htU.le hlag [none] rfl y x
  simp only [Proofs.mixedLagGaussianBound, max_zero, Nat.add_zero, Nat.cast_zero, neg_zero,
    zero_div, Real.rpow_zero, one_mul] at h
  let d := t - u
  have hd : 0 < d := sub_pos.mpr hut
  let G := d⁻¹ ^ 2 * Real.exp (-(c * dist x y ^ 2 / d))
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hProfile : d ^ (-(((2 : ℕ) : ℝ) + 2) / 2) * Real.exp (-(c * dist x y ^ 2 / d)) = G := by
    dsimp only [G]
    rw [show (-(((2 : ℕ) : ℝ) + 2) / 2) = -(2 : ℝ) by norm_num,
      Real.rpow_neg hd.le, Real.rpow_two, inv_pow]
  let F := fun r => curvature S (B r)
  have hLoss : gronwallFactor C₀ F u t * (1 + curvNorm S B F 0 U 2) ^ 2 ≤ M :=
    mul_le_mul' (gronwallFactor_mono_interval hC₀ F hu.le htU.le) le_rfl
  change ‖deriv (fun r => q u y r x) t‖ ≤ C * M.toReal * G
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC.le ENNReal.toReal_nonneg) hG)).1
  rw [ofReal_norm, hGen, ENNReal.ofReal_mul (mul_nonneg hC.le ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hM]
  refine h.trans ?_
  change ENNReal.ofReal C * gronwallFactor C₀ F u t * (1 + curvNorm S B F 0 U 2) ^ 2 *
    ENNReal.ofReal (d ^ (-(((2 : ℕ) : ℝ) + 2) / 2) * Real.exp (-(c * dist x y ^ 2 / d))) ≤ _
  rw [hProfile, mul_assoc (ENNReal.ofReal C)]
  exact mul_le_mul' (mul_le_mul' le_rfl hLoss) le_rfl

/-- The horizontal kernel difference on comparable positive lags. The
estimate includes a terminal slice at the closed upper time of the slab. -/
theorem eventually_exists_norm_sub_terminal_isCovHeatKernelCurv_le_gaussian
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {u a b : ℝ}, 0 < u → u < a → a ≤ b → b ≤ U → b - u ≤ 1 →
        b - u ≤ 2 * (a - u) → ∀ y x : Torus2,
        ‖q u y b x - q u y a x‖ ≤ (C * M.toReal) *
          ((a - u)⁻¹ ^ 2 * Real.exp (-(c * dist x y ^ 2 / (a - u)))) * (b - a) := by
  filter_upwards [eventually_exists_norm_deriv_terminal_isCovHeatKernelCurv_le_gaussian S]
    with C₀ h
  obtain ⟨hC₀, c, C, hc, hC, hDeriv⟩ := h
  refine ⟨hC₀, c / 2, C, half_pos hc, hC, ?_⟩
  intro U B hB q hq M hM u a b hu hua hab hbU hLag hLagComp y x
  let f (r : ℝ) := q u y r x
  let D := (C * M.toReal) *
    ((a - u)⁻¹ ^ 2 * Real.exp (-((c / 2) * dist x y ^ 2 / (a - u))))
  obtain ⟨η, hη⟩ := torusProj_surjective y
  obtain ⟨ξ, hξ⟩ := torusProj_surjective x
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioc u U) := by
    simp only [f, ← hη, ← hξ]
    exact hq.1.comp (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_id.prodMk contDiff_const))).contDiffOn (fun r hr => ⟨hu, hr.1, hr.2⟩)
  have hCont : ContinuousOn f (Icc a b) :=
    hSmooth.continuousOn.mono fun r hr => ⟨hua.trans_le hr.1, hr.2.trans hbU⟩
  have hRight (r : ℝ) (hr : r ∈ Ico a b) : HasDerivWithinAt f (deriv f r) (Ici r) r := by
    have hNear : Ioc u U ∈ 𝓝 r := mem_of_superset
      (isOpen_Ioo.mem_nhds ⟨hua.trans_le hr.1, hr.2.trans_le hbU⟩) Ioo_subset_Ioc_self
    have hd := (hSmooth.differentiableOn (by simp)) r ⟨hua.trans_le hr.1, hr.2.le.trans hbU⟩
    exact (hd.differentiableAt hNear).hasDerivAt.hasDerivWithinAt
  have hBound (r : ℝ) (hr : r ∈ Ico a b) : ‖deriv f r‖ ≤ D := by
    have ha₀ : 0 < a - u := sub_pos.mpr hua
    have hLag₀ : a - u ≤ r - u := sub_le_sub_right hr.1 u
    have hr₀ : 0 < r - u := ha₀.trans_le hLag₀
    have hInv : (r - u)⁻¹ ^ 2 ≤ (a - u)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hr₀.le) (inv_anti₀ ha₀ hLag₀) 2
    have hExp : Real.exp (-(c * dist x y ^ 2 / (r - u))) ≤
        Real.exp (-((c / 2) * dist x y ^ 2 / (a - u))) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      rw [show (c / 2) * dist x y ^ 2 / (a - u) = c * dist x y ^ 2 / (2 * (a - u)) by
        field_simp [ha₀.ne']]
      exact div_le_div_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _)) hr₀
        ((sub_le_sub_right hr.2.le u).trans hLagComp)
    refine (hDeriv hB hq hM hu (hua.trans_le hr.1) (hr.2.trans_le hbU)
      ((sub_le_sub_right hr.2.le u).trans hLag) y x).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hInv hExp (Real.exp_nonneg _) (sq_nonneg _))
      (mul_nonneg hC.le ENNReal.toReal_nonneg)
  exact norm_image_sub_le_of_norm_deriv_right_le_segment hCont hRight hBound b ⟨hab, le_rfl⟩

/-- Square integration in the source position removes one inverse power of
the lag from the horizontal Gaussian difference. -/
theorem eventually_exists_integral_norm_sq_sub_terminal_isCovHeatKernelCurv_le
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {u a b : ℝ}, 0 < u → u < a → a ≤ b → b ≤ U → b - u ≤ 1 →
        b - u ≤ 2 * (a - u) → ∀ x : Torus2,
        (∫ y, ‖q u y b x - q u y a x‖ ^ 2) ≤ C * M.toReal ^ 2 * (b - a) ^ 2 * (a - u)⁻¹ ^ 3 := by
  filter_upwards [eventually_exists_norm_sub_terminal_isCovHeatKernelCurv_le_gaussian S]
    with C₀ h
  obtain ⟨hC₀, c, C, hc, hC, hSub⟩ := h
  let A := (4 * c)⁻¹
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨hC₀, (4 * Real.pi * A) * C ^ 2, by positivity, ?_⟩
  intro U B hB q hq M hM u a b hu hua hab hbU hLag hComp x
  let d := a - u
  have hd : 0 < d := sub_pos.mpr hua
  have hk : 0 < A * d := mul_pos hA hd
  let L := (C * M.toReal) ^ 2 * (b - a) ^ 2 * d⁻¹ ^ 4
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hconst : 0 < 4 * Real.pi * (A * d) := by positivity
  have hPoint (y : Torus2) : ‖q u y b x - q u y a x‖ ^ 2 ≤
      (L * (4 * Real.pi * (A * d))) * torusHeatKernel (A * d) (x - y) := by
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (hSub hB hq hM hu hua hab hbU hLag hComp y x) 2
    have hExp : Real.exp (-(c * dist x y ^ 2 / d)) ^ 2 =
        Real.exp (-(‖x - y‖ ^ 2) / (2 * (A * d))) := by
      rw [pow_two, ← Real.exp_add, dist_eq_norm]
      congr 1
      dsimp only [A]
      field_simp [hc.ne', hd.ne']
      ring
    have hHeat : Real.exp (-(‖x - y‖ ^ 2) / (2 * (A * d))) ≤
        (4 * Real.pi * (A * d)) * torusHeatKernel (A * d) (x - y) := by
      rw [← inv_mul_le_iff₀ hconst]
      exact gaussian_le_torusHeatKernel hk (x - y)
    calc
      _ ≤ ((C * M.toReal) * (d⁻¹ ^ 2 * Real.exp (-(c * dist x y ^ 2 / d))) * (b - a)) ^ 2 := h
      _ = L * Real.exp (-(‖x - y‖ ^ 2) / (2 * (A * d))) := by
        dsimp only [L]
        rw [← hExp]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hHeat hL).trans_eq (mul_assoc _ _ _).symm
  have hCont {r : ℝ} (hur : u < r) (hr : r ≤ U) : Continuous (fun y => q u y r x) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    apply continuous_of_continuous_comp_torusProj
    have hMap : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 2 → ℝ => (u, y, r, ξ)) :=
      contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
    exact (hq.1.comp_contDiff hMap (fun _ => ⟨hu, hur, hr⟩)).continuous
  have hI : Integrable (fun y => ‖q u y b x - q u y a x‖ ^ 2) := by
    have h := ((hCont (hua.trans_le hab) hbU).sub (hCont hua (hab.trans hbU))).norm.pow 2
    exact h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hK : Integrable (fun y => torusHeatKernel (A * d) (x - y)) := by
    have h := (continuous_torusHeatKernel hk).comp
      (continuous_const.sub continuous_id : Continuous (fun y => x - y))
    exact h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hPow : d⁻¹ ^ 4 * d = d⁻¹ ^ 3 := by
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
  calc
    _ ≤ ∫ y, (L * (4 * Real.pi * (A * d))) * torusHeatKernel (A * d) (x - y) :=
      integral_mono hI (hK.const_mul _) hPoint
    _ = L * (4 * Real.pi * (A * d)) := by
      rw [integral_const_mul, integral_sub_left_eq_self, integral_torusHeatKernel hk, mul_one]
    _ = _ := by
      change L * (4 * Real.pi * (A * d)) = _ * d⁻¹ ^ 3
      rw [← hPow]
      dsimp only [L]
      ring

end YangMillsGlobal

end
