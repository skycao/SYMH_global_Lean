/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerSmallnessTerminal
public import YangMillsGlobal.Heat.RayTransport

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import YangMillsGlobal.Heat.OperatorColumnLaplacian
import YangMillsGlobal.Heat.StationaryMehlerClosedSourceTransport
import YangMillsGlobal.Heat.StationaryMehlerResidualGaussian
import YangMillsGlobal.Prelim.CovariantCommutators

/-! # Applying the quantitative Mehler bound with the source cutoff -/

public section

open Filter Set
open scoped Topology

namespace YangMillsGlobal.Proofs

private theorem planeSq_le_twice_norm_sq (z : Fin 2 → ℝ) :
    planeSq z ≤ 2 * ‖z‖ ^ 2 := by
  have hz (j : Fin 2) : z j ^ 2 ≤ ‖z‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg (z j)) (norm_le_pi_norm z j) 2
  unfold planeSq
  linarith only [hz 0, hz 1]

/-- The Euclidean support and plateau of the fixed cutoff in TeX lines
5126–5127 give a smaller plateau in the coordinate norm. The enclosing
transport cutoff can be fixed independently of the flow and of the pole. -/
theorem exists_stationaryMehler_nestedCutoff
    {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2})
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1) :
    tsupport χ ⊆ Metric.closedBall 0 (1 / 10) ∧
      (∀ z, ‖z‖ < (1 / 40 : ℝ) → χ z = 1) ∧
      ∃ (ψ : (Fin 2 → ℝ) → ℝ) (M : ℝ), 0 ≤ M ∧
        ContDiff ℝ (⊤ : ℕ∞) ψ ∧
        tsupport ψ ⊆ {z | ∀ j, |z j| ≤ (1 / 4 : ℝ)} ∧
        (∀ z ∈ tsupport χ, ∀ᶠ w in 𝓝 z, ψ w = 1) ∧
        ∀ z ∈ tsupport χ, |χ z| ≤ M ∧ (∀ j, |planePartial j χ z| ≤ M) ∧
          |planeLap χ z| ≤ M ∧ |planeAngularV χ z| ≤ M := by
  have hSupp : tsupport χ ⊆ Metric.closedBall 0 (1 / 10) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
      ((norm_sq_le_planeSq z).trans (hχs hz))
  have hNear (z : Fin 2 → ℝ) (hz : ‖z‖ < (1 / 40 : ℝ)) : χ z = 1 := by
    apply hχ₁
    calc
      _ ≤ 2 * ‖z‖ ^ 2 := planeSq_le_twice_norm_sq z
      _ ≤ 2 * (1 / 40 : ℝ) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le 2) zero_le_two
      _ ≤ _ := by norm_num
  have hχ₂ : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hK : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Fin 2 → ℝ) (1 / 10)).of_isClosed_subset
      (isClosed_tsupport χ) hSupp
  obtain ⟨M, hM, hBounds⟩ := exists_uniform_norm_cutoff_partials_and_lap hχ₂ hK
  let ψ : ContDiffBump (0 : Fin 2 → ℝ) := ⟨1 / 5, 1 / 4, by norm_num, by norm_num⟩
  refine ⟨hSupp, hNear, ψ, M, hM, ψ.contDiff, ?_, ?_, ?_⟩
  · rw [ψ.tsupport_eq]
    intro z hz j
    have hz₁ : ‖z‖ ≤ (1 / 4 : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_zero_right, ψ] using hz
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm z j).trans hz₁
  · intro z hz
    have hz₁ : ‖z‖ ≤ (1 / 10 : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hSupp hz
    have hz₂ : ‖z‖ < (1 / 5 : ℝ) := hz₁.trans_lt (by norm_num)
    filter_upwards [continuous_norm.continuousAt.tendsto.eventually (Iio_mem_nhds hz₂)] with w hw
    apply ψ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_lt hw
  · simpa only [Real.norm_eq_abs] using hBounds

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section SkewAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The quantitative near–Yang–Mills bound for the actual time-zero
kernel after inverse ray transport, in the operator norm and with the
fixed source cutoff. The two flow seminorm bounds are the terms of TeX
5495–5502 used by the proof, and the curvature bound covers the closed
slab. The same constant controls the exponential losses in TeX 5521. -/
theorem exists_norm_stationaryMehler_rayRemainder_le_smallness_gaussian_of_skewAction
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2})
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q → T ≤ 1 →
        ∀ {Υ Φ c₀ : ℝ}, 0 ≤ Υ → 0 ≤ Φ →
        (∀ r ∈ Ioo 0 T, ∀ x, Real.sqrt T *
          ‖covariantGradient S.bracket (B r) (fun u => curvature S (B r) u 0 1) x‖ ≤ Υ) →
        (∀ r ∈ Icc 0 T, ∀ x, ‖curvature S (B r) x 0 1‖ ≤ Φ) →
        (∀ r ∈ Ioo 0 T, ∀ x, T * ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ Υ) →
        T * (1 + T * Φ) ^ 5 * Υ * (1 + T * Υ) ^ 5 ≤ c₀ →
        ∀ b ∈ Ioc 0 T, ∀ y z : Fin 2 → ℝ,
          let _ : CompleteSpace (OneFormVal E) :=
            FiniteDimensional.complete ℝ (OneFormVal E)
          let X := curvature S (B 0) (torusProj y) 0 1
          let D := oneFormDiagonalAction act
          let P := transportAlongRay D
            (oneFormDiagonalAction_inner_skew act hskew)
            hB.1.continuousOn y b z 1
          let K := curvatureKernelTimeZeroTrace q b (torusProj y) (torusProj (y + z))
          ‖χ z • (P.adjoint.comp K -
            stationaryMehlerF (act X) (hskew X) b z)‖ ≤
              C * (c₀ + b ^ (10 : ℕ)) * Real.exp (C₀ * T * Φ) *
                b ^ (-1 : ℝ) * Real.exp (-(C₀⁻¹ * planeSq z / b)) := by
  obtain ⟨hSupp, hNear, ψ, M, hM, hψ, hψs, hPlat, hBounds⟩ :=
    exists_stationaryMehler_nestedCutoff hχ hχs hχ₁
  obtain ⟨C', c, C, hc, hC, hBd⟩ :=
    (eventually_exists_norm_localizedMehlerTimeZeroRemainderSkew_le_smallness_gaussian_Ioc
      S act hskew hLie (by norm_num : 0 < (1 / 40 : ℝ)) hM).exists
  let L := ‖act.toContinuousBilinearMap‖
  let A := max (C' + 3 + 6 * L) c⁻¹
  have hA : 0 < A := (inv_pos.mpr hc).trans_le (le_max_right _ _)
  refine ⟨A, C, hA, hC, ?_⟩
  intro T B hB q hq hT₁ Υ Φ c₀ hΥ hΦ hGrad hCurv hTime hSmall b hb y z _ X D P K
  have hT : 0 < T := hb.1.trans_le hb.2
  have hc₀ : 0 ≤ c₀ := (by positivity :
    0 ≤ T * (1 + T * Φ) ^ 5 * Υ * (1 + T * Υ) ^ 5).trans hSmall
  have hχ₂ : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hRadius : (1 / 4 : ℝ) < Real.pi := by linarith only [Real.pi_gt_three]
  have hΦ₀ := hCurv 0 ⟨le_rfl, hT.le⟩ (torusProj y)
  have hBound := hBd hB hq hT₁ hΥ hΦ hGrad
    (fun r hr => hCurv r (Ioo_subset_Icc_self hr)) hTime hSmall y hΦ₀
    hψ hRadius hψs hχ₂ hSupp hNear hPlat hBounds b hb z
  let m := C * (c₀ + b ^ (10 : ℕ)) * Real.exp (A * T * Φ) *
    b ^ (-1 : ℝ) * Real.exp (-(A⁻¹ * planeSq z / b))
  have hLag : 0 ≤ b ^ (-1 : ℝ) := Real.rpow_nonneg hb.1.le _
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro e
  by_cases hz : z ∈ tsupport χ
  · have hχz : ‖z‖ ≤ (1 / 10 : ℝ) :=
      mem_closedBall_zero_iff.mp (hSupp hz)
    have hCoord (j : Fin 2) : |z j| < Real.pi := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm z j).trans_lt (hχz.trans_lt (by linarith only [Real.pi_gt_three]))
    have hCell : centredCellLift y (torusProj (y + z)) = y + z :=
      mem_of_mem_nhds (eventually_centredCellLift_torusProj (y := y) hCoord)
    have hψz : ψ z = 1 := mem_of_mem_nhds (hPlat z hz)
    have hP : localizedRayTransportOperator D
        (oneFormDiagonalAction_inner_skew act hskew)
        hB.1.continuousOn ψ y b (torusProj (y + z)) = P := by
      simp only [localizedRayTransportOperator, hCell, add_sub_cancel_left, hψz, one_smul, P]
    have hNorm := hBound e
    have hActual : localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ b z =
        χ z • (P.adjoint (curvatureKernelTimeZeroTrace q b (torusProj y) (torusProj (y + z)) e) -
          stationaryMehlerF (act X) (hskew X) b z e) := by
      change χ z • ((localizedRayTransportOperator D
          (oneFormDiagonalAction_inner_skew act hskew)
          hB.1.continuousOn ψ y b (torusProj (y + z))).adjoint
          (curvatureKernelTimeZeroTrace q b (torusProj y) (torusProj (y + z)) e) -
        stationaryMehlerF (act X) (hskew X) b z e) = _
      rw [hP]
    rw [smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ← hActual]
    refine hNorm.trans ?_
    have hExp : Real.exp ((C' + 3 + 6 * L) * T * Φ) ≤ Real.exp (A * T * Φ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hT.le) hΦ)
    have hInv : A⁻¹ ≤ c := by
      rw [← inv_inv c]
      exact (inv_le_inv₀ hA (inv_pos.mpr hc)).2 (le_max_right _ _)
    have hG : Real.exp (-(c * planeSq z / b)) ≤ Real.exp (-(A⁻¹ * planeSq z / b)) :=
      Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hInv (planeSq_nonneg _)) hb.1.le))
    dsimp only [m]
    gcongr
  · have hχz : χ z = 0 := mem_of_mem_nhds (notMem_tsupport_iff_eventuallyEq.1 hz)
    rw [hχz, zero_smul, zero_apply, norm_zero]
    exact mul_nonneg hm (norm_nonneg _)

end SkewAction

/-- The operator norm comparison for the adjoint action and fixed source cutoff. -/
theorem exists_norm_stationaryMehler_rayRemainder_le_smallness_gaussian
    (S : YMHSetting n 𝔤 V) {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2})
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q → T ≤ 1 →
        ∀ {Υ Φ c₀ : ℝ}, 0 ≤ Υ → 0 ≤ Φ →
        (∀ r ∈ Ioo 0 T, ∀ x, Real.sqrt T *
          ‖covariantGradient S.bracket (B r) (fun u => curvature S (B r) u 0 1) x‖ ≤ Υ) →
        (∀ r ∈ Icc 0 T, ∀ x, ‖curvature S (B r) x 0 1‖ ≤ Φ) →
        (∀ r ∈ Ioo 0 T, ∀ x, T * ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ Υ) →
        T * (1 + T * Φ) ^ 5 * Υ * (1 + T * Υ) ^ 5 ≤ c₀ →
        ∀ b ∈ Ioc 0 T, ∀ y z : Fin 2 → ℝ,
          let _ : CompleteSpace (OneFormVal 𝔤) :=
            FiniteDimensional.complete ℝ (OneFormVal 𝔤)
          let X := curvature S (B 0) (torusProj y) 0 1
          let D := oneFormDiagonalAction S.bracket
          let P := transportAlongRay D
            (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
            hB.1.continuousOn y b z 1
          let K := curvatureKernelTimeZeroTrace q b (torusProj y) (torusProj (y + z))
          ‖χ z • (P.adjoint.comp K -
            stationaryMehlerF (S.bracket X) (S.inner_bracket_left X) b z)‖ ≤
              C * (c₀ + b ^ (10 : ℕ)) * Real.exp (C₀ * T * Φ) *
                b ^ (-1 : ℝ) * Real.exp (-(C₀⁻¹ * planeSq z / b)) := by
  exact exists_norm_stationaryMehler_rayRemainder_le_smallness_gaussian_of_skewAction
    S S.bracket S.inner_bracket_left S.bracket_act hχ hχs hχ₁

end YangMillsGlobal.Proofs

end
