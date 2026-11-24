module

public import YangMillsGlobal.Heat.StationaryMehlerClosedSource

import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.StationaryMehlerClosedSourceTransport
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

/-! # Initial-time Gaussian bound for the actual curvature column

The closed-source kernel estimate descends to the canonical time-zero trace.
The estimate uses one finite real prefactor over all short terminal lags. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Real short-time Gaussian bound for the canonical time-zero trace and its first
covariant terminal derivative, in the centered plane cell. -/
theorem exists_norm_curvatureKernelTimeZeroTrace_terminalWord_le_gaussian
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, t ≤ 1 →
      ∀ y z : Fin 2 → ℝ, (∀ i, |z i| < Real.pi) → ∀ w : List (Fin 2), w.length ≤ 1 →
        ‖covariantDerivativeKernelWord (oneFormAct S.bracket) (B t)
            (Proofs.curvatureKernelTimeZeroTrace q t (torusProj y)) w (torusProj (y + z))‖ ≤
          C * (t ^ (-((w.length : ℝ) + 2) / 2) * Real.exp (-(c * ‖z‖ ^ 2 / t))) := by
  obtain ⟨C₀, c, C₁, hc, _, hKernel⟩ :=
    (Proofs.eventually_exists_timeZeroTrace_curvatureKernel_gaussian S).exists
  let F (r : ℝ) := curvature S (B r)
  let A := ENNReal.ofReal C₁ * gronwallFactor C₀ F 0 T * (1 + curvNorm S B F 0 T 1)
  have hG : gronwallFactor C₀ F 0 T ≠ ⊤ := by
    have hF := twoFormL1LinfNorm_curvature_ne_top S hT hB
    unfold gronwallFactor ennrealExpMul
    rw [ite_eq_right hF]
    exact ENNReal.ofReal_ne_top
  have hF : curvNorm S B F 0 T 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (curvNorm_ne_top_of_isYMFlowOn S hT hB)
      (curvNorm_mono_k S B F 0 T (by norm_num))
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hF⟩)
  refine ⟨c, A.toReal, hc, ENNReal.toReal_nonneg, ?_⟩
  intro t ht ht₁ y z hz w hw
  obtain ⟨K, _, _, hLim, hBound⟩ := hKernel hB hq t ht ht₁
  have hK : Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) = K 0 (torusProj y) :=
    funext fun x => Proofs.curvatureKernelTimeZeroTrace_eq_of_tendsto (hLim (torusProj y) x)
  rw [hK]
  have h := hBound (torusProj y) (torusProj (y + z)) w hw
  rw [Proofs.dist_torusProj_add_eq_norm_of_abs_lt_pi y z hz] at h
  have hN : 0 ≤ t ^ (-((w.length : ℝ) + 2) / 2) * Real.exp (-(c * ‖z‖ ^ 2 / t)) :=
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_nonneg _)
  simpa only [ENNReal.toReal_ofReal hN, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (norm_nonneg _)] using
    (ENNReal.toReal_mono (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) h)

end YangMillsGlobal

end
