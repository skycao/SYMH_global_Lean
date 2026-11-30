/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.CurvatureDifferenceAllOrders
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvedKernelTerminalGaussianInternal
import YangMillsGlobal.Heat.IteratedCovariantKernelComparison
import YangMillsGlobal.Heat.MixedFirstKernelGradients
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Terminal Gaussian bounds for the curvature-kernel difference

The positive-source difference estimate in `Yang-Mills_Global.tex` (L4333–4335,
L4350–4351, L4355–4359) uses the curvature and curvature-free kernels on the same
one-form fibre. Split according to whether the curvature norm on `[s, t]` is at
most one, as in L4636–4645.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem covariantDerivativeKernelWord_terminal_sub
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) {K L : Torus2 → E →L[ℝ] E}
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj))
    (hL : ContDiff ℝ (⊤ : ℕ∞) (L ∘ torusProj)) (w : List (Fin 2)) :
    covariantDerivativeKernelWord act A (fun z => K z - L z) w =
      fun z => covariantDerivativeKernelWord act A K w z -
        covariantDerivativeKernelWord act A L w z := by
  have smoothWord {U : Torus2 → E →L[ℝ] E}
      (hU : ContDiff ℝ (⊤ : ℕ∞) (U ∘ torusProj)) (v : List (Fin 2)) :
      ContDiff ℝ (⊤ : ℕ∞) (covariantDerivativeKernelWord act A U v ∘ torusProj) := by
    induction v with
    | nil => exact hU
    | cons i v ih =>
      let Q := covariantDerivativeKernelWord act A U v
      let D := ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (Pi.single i 1 : Fin 2 → ℝ)
      have hQ : ContDiff ℝ ((⊤ : ℕ∞) + 1) (Q ∘ torusProj) := by simpa using ih
      have hPart : ContDiff ℝ (⊤ : ℕ∞) (torusPartial i Q ∘ torusProj) := by
        rw [show torusPartial i Q ∘ torusProj = D ∘ fderiv ℝ (Q ∘ torusProj) from
          funext (fun ξ => torusPartial_torusProj (ih.differentiable (by simp) ξ) i)]
        exact D.contDiff.comp (hQ.fderiv_right le_rfl)
      have hCoeff : ContDiff ℝ (⊤ : ℕ∞) (kernelConnection act A i ∘ torusProj) :=
        act.toContinuousBilinearMap.contDiff.comp
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp hA)
      exact hPart.add (hCoeff.clm_comp ih)
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [covariantDerivativeKernelWord, ih]
    let U := covariantDerivativeKernelWord act A K w
    let R := covariantDerivativeKernelWord act A L w
    funext z
    obtain ⟨ξ, rfl⟩ := torusProj_surjective z
    have hu := (smoothWord hK w).differentiable (by simp) ξ
    have hv := (smoothWord hL w).differentiable (by simp) ξ
    have huv := hu.hasFDerivAt.sub hv.hasFDerivAt
    change HasFDerivAt ((fun z => U z - R z) ∘ torusProj) _ ξ at huv
    have hSub : torusPartial i (fun z => U z - R z) (torusProj ξ) =
        torusPartial i U (torusProj ξ) - torusPartial i R (torusProj ξ) := by
      rw [torusPartial_torusProj huv.differentiableAt, torusPartial_torusProj hu,
        torusPartial_torusProj hv, huv.fderiv, sub_apply]
    let C := kernelConnection act A i (torusProj ξ)
    change torusPartial i (fun z => U z - R z) (torusProj ξ) +
        C.comp (U (torusProj ξ) - R (torusProj ξ)) =
      (torusPartial i U (torusProj ξ) + C.comp (U (torusProj ξ))) -
        (torusPartial i R (torusProj ξ) + C.comp (R (torusProj ξ)))
    rw [hSub, ContinuousLinearMap.comp_sub]
    abel

private theorem one_add_pow_le_curvatureFactor {M : ℝ≥0∞} (hM : 1 ≤ M) (k : ℕ) :
    1 + M ^ k ≤ M * (1 + M ^ (k - 1)) := by
  cases k with
  | zero =>
    simpa only [Nat.zero_sub, pow_zero, one_mul] using
      (mul_le_mul_left hM (1 + 1))
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ', mul_add, mul_one]
    exact add_le_add hM le_rfl

/-- Internal (B4). TeX L4333–4335, L4350–4351 and L4355–4359. Same type as the frozen anchor. -/
theorem curved_kernel_difference_gaussian_posSource_internal
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Ioc 0 T) B →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
          IsCovHeatKernelCurv S act T B q →
        0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (y x : Torus2) (w : List (Fin 2)), w.length = k →
          let F := fun r => curvature S (B r)
          let M := curvNorm S B F s t k
          let W := ENNReal.ofReal C * gronwallFactor C₀ F s t
          let g := ENNReal.ofReal ((t - s) ^ (-((k : ℝ) + 2) / 2) *
            Real.exp (-c * (dist x y) ^ 2 / (t - s)))
          ∀ {p : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
            IsCovHeatKernel (oneFormAct act) T B p →
            ENNReal.ofReal ‖spaceTimeDerivativeWord
              (((ContinuousLinearMap.coeLM ℝ).comp
                (ContinuousLinearMap.compL ℝ (OneFormVal E) (OneFormVal E)
                  (OneFormVal E)).toLinearMap).comp
                ((LinearMap.toContinuousLinearMap).toLinearMap.comp (oneFormAct act))) B T
              (fun r z => q s y r z - p s y r z) (w.map some) t x‖ ≤
                W * M * (1 + M ^ (k - 1)) * g := by
  obtain ⟨cSmall, hcSmall, hSmall⟩ :=
    exists_eventually_norm_curvatureKernelDifference_word_le_gaussian_of_le_one S act hLie hSkew
  obtain ⟨D, hD, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  filter_upwards [hSmall, curved_kernel_terminal_gaussian_posSource_internal S act hLie hSkew]
    with C₀ hSmallAt hCurvedAt
  obtain ⟨hC₀, cCurved, hcCurved, hCurved⟩ := hCurvedAt
  obtain ⟨_, hSmallOrder⟩ := hSmallAt
  let c := min cSmall (min cCurved (1 / 16))
  have hc₁ : c ≤ cSmall := min_le_left _ _
  have hc₂ : c ≤ cCurved := (min_le_right _ _).trans (min_le_left _ _)
  have hc₃ : c ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hC₀, c, lt_min hcSmall (lt_min hcCurved (by norm_num)), fun k => ?_⟩
  obtain ⟨Csmall, hCsmall, hSmallBound⟩ := hSmallOrder k
  obtain ⟨Cq, hCq, hqBound⟩ := hCurved k
  obtain ⟨Cp, hCp, hpBound⟩ :=
    exists_ofReal_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_curvNorm_gaussian
      S (oneFormAct act) k
  let P := max Cp D
  let C := max Csmall (Cq + P)
  have hP : 0 < P := hCp.trans_le (le_max_left _ _)
  refine ⟨C, hCsmall.trans_le (le_max_left _ _), ?_⟩
  intro T s t B hB q hq hs hst ht hlag y x w hw F M W g p hp
  let Gr := gronwallFactor C₀ F s t
  let d := t - s
  have hd : 0 < d := sub_pos.mpr hst
  let gaussian (a : ℝ) := ENNReal.ofReal
    (d ^ (-((k : ℝ) + 2) / 2) * Real.exp (-a * dist x y ^ 2 / d))
  have hGaussian : Antitone gaussian := by
    intro a b hab
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hd.le _)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg hab) (sq_nonneg _)) hd.le
  rw [← covariantDerivativeKernelWord_eq_spaceTimeDerivativeWord_inline
    (oneFormAct act) B T t (fun r z => q s y r z - p s y r z) w]
  by_cases hM : M ≤ 1
  · have h := hSmallBound hB hq hp hs hst ht hlag y x w hw hM
    calc
      _ ≤ ENNReal.ofReal Csmall * Gr * M * gaussian cSmall := by
        simpa only [gaussian, Gr, M, F, d, neg_div, neg_mul] using h
      _ ≤ W * M * g := by
        exact mul_le_mul' (mul_le_mul' (mul_le_mul'
          (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl) le_rfl) (hGaussian hc₁)
      _ ≤ _ := mul_le_mul_left
        (le_mul_of_one_le_right' (le_self_add : (1 : ℝ≥0∞) ≤ 1 + M ^ (k - 1))) _
  · have hA : ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj) :=
      contDiff_torusLift_slice (f := B) hB.1 ⟨hs.trans hst, ht⟩
    have smoothSlice {K : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
        {L : ℝ → (Torus2 → OneFormVal E) → Torus2 → OneFormVal E}
        (hK : IsFundamentalSolOn L T K) : ContDiff ℝ (⊤ : ℕ∞) (K s y t ∘ torusProj) := by
      obtain ⟨ξ, rfl⟩ := torusProj_surjective y
      exact hK.1.comp_contDiff
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
        (fun _ => ⟨hs, hst, ht⟩)
    rw [covariantDerivativeKernelWord_terminal_sub (oneFormAct act) hA
      (smoothSlice (show IsFundamentalSolOn _ _ _ from hq))
      (smoothSlice (show IsFundamentalSolOn _ _ _ from hp))]
    have hqGaussian := hqBound hB hq hs hst ht hlag y x w hw
    rw [← covariantDerivativeKernelWord_eq_spaceTimeDerivativeWord_inline
      (oneFormAct act) B T t (q s y) w] at hqGaussian
    have hq' : ENNReal.ofReal ‖covariantDerivativeKernelWord
        (oneFormAct act) (B t) (q s y t) w x‖ ≤
        ENNReal.ofReal Cq * Gr * (1 + M ^ k) * g :=
      hqGaussian.trans (mul_le_mul_right (hGaussian hc₂) _)
    have hp' : ENNReal.ofReal ‖covariantDerivativeKernelWord
        (oneFormAct act) (B t) (p s y t) w x‖ ≤ ENNReal.ofReal P * (1 + M ^ k) * g := by
      by_cases hk : k = 0
      · have hw₀ : w = [] := List.length_eq_zero_iff.mp (hw.trans hk)
        have hDom := norm_isCovHeatKernel_le_torusHeatKernel_of_skew
          (oneFormAct act) (oneFormAct_skew act hSkew) hp hs hst ht
          (fun r hr => (contDiff_torusLift_slice (f := B) hB.1
            ⟨hs.trans hr.1, hr.2.le.trans ht⟩).of_le (by simp)) y x
        have hFlatEq : gaussian (1 / 8) =
            ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (8 * d)) / d) := by
          have hExp : -(1 / 8 : ℝ) * dist x y ^ 2 / d =
              -‖x - y‖ ^ 2 / (8 * d) := by
            rw [dist_eq_norm]
            ring_nf
          dsimp only [gaussian]
          rw [show -((k : ℝ) + 2) / 2 = -1 by norm_num [hk],
            Real.rpow_neg_one, hExp, div_eq_inv_mul (Real.exp _) d]
        rw [hw₀, covariantDerivativeKernelWord]
        calc
          _ ≤ ENNReal.ofReal (D * Real.exp (-‖x - y‖ ^ 2 / (8 * d)) / d) :=
            ENNReal.ofReal_le_ofReal (hDom.trans (hFlat hd hlag (x - y)))
          _ = ENNReal.ofReal D * gaussian (1 / 8) := by
            rw [hFlatEq, mul_div_assoc, ENNReal.ofReal_mul hD.le]
          _ ≤ _ := mul_le_mul'
            (le_mul_of_le_of_one_le (ENNReal.ofReal_le_ofReal (le_max_right Cp D))
              (le_self_add : (1 : ℝ≥0∞) ≤ 1 + M ^ k))
            (hGaussian (hc₃.trans (by norm_num)))
      · have h := hpBound (oneFormAct_bracket S act hLie) (oneFormAct_skew act hSkew)
          hB hp hs hst ht hlag y x w hw
        have hSqrt : Real.sqrt d ^ (k + 2) = d ^ (((k : ℝ) + 2) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd.le]
          push_cast
          ring_nf
        have hExp : -(1 / 16 : ℝ) * dist x y ^ 2 / d =
            -(dist x y) ^ 2 / (16 * d) := by ring_nf
        have hScalarEq : gaussian (1 / 16) =
            ENNReal.ofReal (Real.exp (-(dist x y) ^ 2 / (16 * d)) /
              Real.sqrt d ^ (k + 2)) := by
          rw [hSqrt]
          dsimp only [gaussian]
          rw [hExp, neg_div, Real.rpow_neg hd.le, div_eq_inv_mul (Real.exp _) (d ^ _)]
        have hOrder : curvNorm S B F s t (k - 1) ≤ M :=
          curvNorm_mono_k S B F s t (Nat.sub_le _ _)
        refine h.trans ?_
        rw [← hScalarEq]
        exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left Cp D))
          (add_le_add le_rfl (pow_le_pow_left' hOrder k))) (hGaussian hc₃)
    have hpGr : ENNReal.ofReal ‖covariantDerivativeKernelWord
        (oneFormAct act) (B t) (p s y t) w x‖ ≤
        ENNReal.ofReal P * Gr * (1 + M ^ k) * g :=
      hp'.trans (mul_le_mul_left (mul_le_mul_left
        (le_mul_of_one_le_right' (one_le_gronwallFactor hC₀ F s t)) _) _)
    calc
      _ ≤ ENNReal.ofReal ‖covariantDerivativeKernelWord (oneFormAct act) (B t) (q s y t) w x‖ +
          ENNReal.ofReal ‖covariantDerivativeKernelWord (oneFormAct act) (B t) (p s y t) w x‖ := by
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le
          (covariantDerivativeKernelWord (oneFormAct act) (B t) (q s y t) w x)
          (covariantDerivativeKernelWord (oneFormAct act) (B t) (p s y t) w x))
      _ ≤ (ENNReal.ofReal Cq * Gr * (1 + M ^ k) * g) +
          (ENNReal.ofReal P * Gr * (1 + M ^ k) * g) := add_le_add hq' hpGr
      _ = ENNReal.ofReal (Cq + P) * Gr * (1 + M ^ k) * g := by
        rw [ENNReal.ofReal_add hCq.le hP.le, add_mul, add_mul, add_mul]
      _ ≤ W * (M * (1 + M ^ (k - 1))) * g :=
        mul_le_mul' (mul_le_mul' (mul_le_mul'
          (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)
          (one_add_pow_le_curvatureFactor (le_of_not_ge hM) k)) le_rfl
      _ = _ := by rw [mul_assoc W M]

end YangMillsGlobal.Proofs

end
