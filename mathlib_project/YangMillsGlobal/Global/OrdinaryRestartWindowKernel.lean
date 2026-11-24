module

public import YangMillsGlobal.Global.OrdinaryRestartWindowNoise

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import YangMillsGlobal.Stochastic.CylindricalPathIntegral

/-! # Obtaining the restart window's Fourier coefficients from a kernel family -/

public section

open Filter Set
open scoped ContDiff NNReal Topology

namespace YangMillsGlobal

variable {H Y : Type*} [MeasurableSpace H] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace (Y →L[ℝ] Y)] [BorelSpace (Y →L[ℝ] Y)]

private theorem measurable_pairKernelEntry_apply
    {K : H → Torus2 → Y →L[ℝ] Y} (hK : Measurable fun z : H × Torus2 => K z.1 z.2)
    (hSmooth : ∀ h, ContDiff ℝ (⊤ : ℕ∞) (K h ∘ torusProj))
    (i j : Fin (Module.finrank ℝ Y)) :
    Measurable fun z : H × Torus2 => (pairKernelEntry K i j z.1 : Torus2 → ℝ) z.2 := by
  let e := stdOrthonormalBasis ℝ Y
  have hEntry : Continuous (fun A : Y →L[ℝ] Y => inner ℝ (e j) (A (e i))) :=
    continuous_const.inner (ContinuousLinearMap.apply ℝ Y (e i)).continuous
  convert hEntry.measurable.comp hK using 1
  ext z
  have hm : (fun y => inner ℝ ((stdOrthonormalBasis ℝ Y) j)
      (K z.1 y ((stdOrthonormalBasis ℝ Y) i))) ∈ testFunctions :=
    (pairKernelMatrixTest (K z.1) (hSmooth z.1) i j).2
  simp only [pairKernelEntry, dite_eq_left hm, Function.comp_apply]
  rfl

/-- Joint measurability and smooth spatial slices imply the required Fourier
coefficient measurability for the kernel and its time derivative. -/
theorem measurable_restartWindowNoise_of_jointly_measurable
    [MeasurableSpace Y] [BorelSpace Y]
    {K : H → ℝ → Torus2 → Y →L[ℝ] Y} {d : H → ℝ≥0} (hd : Measurable d) (r : ℝ≥0)
    (hK : Measurable fun z : (H × ℝ) × Torus2 => K z.1.1 z.1.2 z.2)
    (hK' : Measurable fun z : (H × ℝ) × Torus2 => restartWindowKernelDeriv K z.1 z.2)
    (hSmooth : ∀ h s, ContDiff ℝ (⊤ : ℕ∞) (K h s ∘ torusProj))
    (hSmooth' : ∀ z, ContDiff ℝ (⊤ : ℕ∞) (restartWindowKernelDeriv K z ∘ torusProj)) :
    Measurable (restartWindowNoise K d r) :=
  measurable_restartWindowNoise hd r
    (fun i j k => measurable_testCosCoeff_of_measurable
      (measurable_pairKernelEntry_apply (K := fun z : H × ℝ => K z.1 z.2)
        hK (fun z => hSmooth z.1 z.2) i j) k)
    (fun i j k => measurable_testSinCoeff_of_measurable
      (measurable_pairKernelEntry_apply (K := fun z : H × ℝ => K z.1 z.2)
        hK (fun z => hSmooth z.1 z.2) i j) k)
    (fun i j k => measurable_testCosCoeff_of_measurable
      (measurable_pairKernelEntry_apply hK' hSmooth' i j) k)
    (fun i j k => measurable_testSinCoeff_of_measurable
      (measurable_pairKernelEntry_apply hK' hSmooth' i j) k)

/-- A time derivative of a jointly measurable family is jointly measurable
when the time sections are differentiable. The forward difference quotients
use the input and spatial point unchanged. -/
theorem measurable_restartWindowKernelDeriv
    {K : H → ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : Measurable fun z : (H × ℝ) × Torus2 => K z.1.1 z.1.2 z.2)
    (hDiff : ∀ (h : H) (s : ℝ) (y : Torus2), DifferentiableAt ℝ (fun u => K h u y) s) :
    Measurable fun z : (H × ℝ) × Torus2 => restartWindowKernelDeriv K z.1 z.2 := by
  let step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hStep : Tendsto step atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => mem_Ioi.mpr (by dsimp only [step]; positivity)⟩
  let D (n : ℕ) (z : (H × ℝ) × Torus2) :=
    (step n)⁻¹ • (K z.1.1 (z.1.2 + step n) z.2 - K z.1.1 z.1.2 z.2)
  have hD (n : ℕ) : Measurable (D n) := by
    have hShift : Measurable (fun z : (H × ℝ) × Torus2 => ((z.1.1, z.1.2 + step n), z.2)) :=
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).add measurable_const)).prodMk measurable_snd
    have hScalar : Measurable (fun _ : (H × ℝ) × Torus2 => (step n)⁻¹) := measurable_const
    exact hScalar.smul ((hK.comp hShift).sub hK)
  refine measurable_of_tendsto_metrizable hD (tendsto_pi_nhds.2 fun z => ?_)
  exact (hDiff z.1.1 z.1.2 z.2).hasDerivAt.tendsto_slope_zero_right.comp hStep

end YangMillsGlobal

end
