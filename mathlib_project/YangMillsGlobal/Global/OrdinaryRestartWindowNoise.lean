/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryRestartMeasurability
public import YangMillsGlobal.Frozen.SYMHEps.NoisePathIntegral

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod

/-! # Measurable window integrals of the tested restart noise -/

public section

open MeasureTheory Set
open scoped NNReal

namespace YangMillsGlobal

variable {H Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

/-- Recover a matrix pairing from Fourier coordinates at an input-dependent time. -/
@[expose] noncomputable def fourierTimePairKernel (K : H → Torus2 → Y →L[ℝ] Y)
    (d : H → ℝ≥0) (p : H × TestedWienerPath Y) : Y :=
  ∑ a, ∑ b, fourierTimeTestedEval d (pairKernelEntry K a b) (stdOrthonormalBasis ℝ Y a) p •
    stdOrthonormalBasis ℝ Y b

theorem measurable_fourierTimePairKernel [MeasurableSpace H] [MeasurableSpace Y] [BorelSpace Y]
    {K : H → Torus2 → Y →L[ℝ] Y} {d : H → ℝ≥0} (hd : Measurable d)
    (hc : ∀ a b k, Measurable fun h => testCosCoeff (pairKernelEntry K a b h) k)
    (hs : ∀ a b k, Measurable fun h => testSinCoeff (pairKernelEntry K a b h) k) :
    Measurable (fourierTimePairKernel K d) := by
  unfold fourierTimePairKernel
  exact Finset.measurable_sum Finset.univ fun a _ =>
    Finset.measurable_sum Finset.univ fun b _ =>
      (continuous_id.smul (continuous_const (y := stdOrthonormalBasis ℝ Y b))).measurable.comp
        (measurable_fourierTimeTestedEval hd (hc a b) (hs a b) _)

theorem fourierTimePairKernel_eq {K : H → Torus2 → Y →L[ℝ] Y} {d : H → ℝ≥0} {h : H}
    {x : TestedWienerPath Y} {u : TestDual Y} (hu : IsDistribution u)
    (hx : ∀ (ψ : testFunctions) (e : Y), x (d h, ψ, e) = inner ℝ (u ψ) e)
    (hc : ∀ (ψ : testFunctions) (e : Y), Continuous fun t : ℝ≥0 => x (t, ψ, e)) :
    fourierTimePairKernel K d (h, x) = pairKernel u (K h) := by
  rw [pairKernel_eq_sum_pairKernelEntry]
  unfold fourierTimePairKernel
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [fourierTimeTestedEval_eq hu (fun ψ => hx ψ _) (fun ψ => hc ψ _), hx]

private theorem measurable_intervalIntegral_bounds
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [BorelSpace Y]
    {g : Z × ℝ → Y} (hg : Measurable g) {a b : Z → ℝ}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable fun z => ∫ s in a z..b z, g (z, s) := by
  let A : Set (Z × ℝ) := {q | q.2 ∈ uIoc (a q.1) (b q.1)}
  have hA : MeasurableSet A :=
    (measurableSet_lt ((ha.comp measurable_fst).min (hb.comp measurable_fst)) measurable_snd).inter
      (measurableSet_le measurable_snd ((ha.comp measurable_fst).max (hb.comp measurable_fst)))
  have hI : Measurable fun z => ∫ s, A.indicator g (z, s) :=
    (hg.indicator hA).stronglyMeasurable.integral_prod_right'.measurable
  have hSign : Measurable fun z => if a z ≤ b z then (1 : ℝ) else -1 :=
    Measurable.ite (measurableSet_le ha hb) measurable_const measurable_const
  convert hSign.smul hI using 1
  ext z
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  congr 1
  rw [← integral_indicator measurableSet_uIoc]
  rfl

/-- Kernel time derivative with input and integration time as a joint parameter. -/
@[expose] noncomputable def restartWindowKernelDeriv (K : H → ℝ → Torus2 → Y →L[ℝ] Y) :
    H × ℝ → Torus2 → Y →L[ℝ] Y :=
  fun z y => deriv (fun s => K z.1 s y) z.2

/-- The integration-by-parts formula for a positive window as a function of
the input and the tested Wiener path. The terminal time may depend on the input
as in the shifted noise construction of TeX L13650–13664. -/
@[expose] noncomputable def restartWindowNoise (K : H → ℝ → Torus2 → Y →L[ℝ] Y)
    (d : H → ℝ≥0) (r : ℝ≥0) (p : H × TestedWienerPath Y) : Y :=
  fourierTimePairKernel (fun h => K h (d h)) d p - fourierPairKernel (fun h => K h r) r p -
    ∫ s in (r : ℝ)..(d p.1 : ℝ), fourierTimePairKernel (restartWindowKernelDeriv K)
      (fun z => z.2.toNNReal) ((p.1, s), p.2)

theorem measurable_restartWindowNoise [MeasurableSpace H] [MeasurableSpace Y] [BorelSpace Y]
    {K : H → ℝ → Torus2 → Y →L[ℝ] Y} {d : H → ℝ≥0} (hd : Measurable d) (r : ℝ≥0)
    (hc : ∀ a b k, Measurable fun z : H × ℝ =>
      testCosCoeff (pairKernelEntry (fun z : H × ℝ => K z.1 z.2) a b z) k)
    (hs : ∀ a b k, Measurable fun z : H × ℝ =>
      testSinCoeff (pairKernelEntry (fun z : H × ℝ => K z.1 z.2) a b z) k)
    (hc' : ∀ a b k, Measurable fun z : H × ℝ =>
      testCosCoeff (pairKernelEntry (restartWindowKernelDeriv K) a b z) k)
    (hs' : ∀ a b k, Measurable fun z : H × ℝ =>
      testSinCoeff (pairKernelEntry (restartWindowKernelDeriv K) a b z) k) :
    Measurable (restartWindowNoise K d r) := by
  have hEnd : Measurable fun h : H => (h, (d h : ℝ)) :=
    measurable_id.prodMk hd.coe_nnreal_real
  have hStart : Measurable fun h : H => (h, (r : ℝ)) := measurable_id.prodMk measurable_const
  unfold restartWindowNoise
  refine ((measurable_fourierTimePairKernel hd (fun a b k => (hc a b k).comp hEnd)
    (fun a b k => (hs a b k).comp hEnd)).sub (measurable_fourierPairKernel (K := fun h => K h r)
      (fun a b k => (hc a b k).comp hStart) (fun a b k => (hs a b k).comp hStart) r)).sub ?_
  refine measurable_intervalIntegral_bounds
    (g := fun q : (H × TestedWienerPath Y) × ℝ =>
      fourierTimePairKernel (restartWindowKernelDeriv K) (fun z => z.2.toNNReal)
        ((q.1.1, q.2), q.1.2)) ?_ measurable_const (hd.comp measurable_fst).coe_nnreal_real
  exact (measurable_fourierTimePairKernel measurable_snd.real_toNNReal hc' hs').comp
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))

/-- On a continuous tested distribution-valued path, the measurable window formula
evaluates to the actual pathwise noise integral used at the restart (TeX L13650–13664). -/
theorem restartWindowNoise_eq (K : H → ℝ → Torus2 → Y →L[ℝ] Y)
    (d : H → ℝ≥0) (r : ℝ≥0) (h : H) {x : TestedWienerPath Y} {w : ℝ → TestDual Y}
    (hw : ∀ t : ℝ≥0, IsDistribution (w t))
    (hx : ∀ (t : ℝ≥0) (ψ : testFunctions) (e : Y), x (t, ψ, e) = inner ℝ (w t ψ) e)
    (hc : ∀ (ψ : testFunctions) (e : Y), Continuous fun t : ℝ≥0 => x (t, ψ, e)) :
    restartWindowNoise K d r (h, x) = noisePathIntegral w (K h) r (d h) := by
  unfold restartWindowNoise noisePathIntegral
  rw [fourierTimePairKernel_eq (hw (d h)) (hx (d h)) hc, fourierPairKernel_eq (hw r) (hx r)]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hs₀ : 0 ≤ s := (le_min r.coe_nonneg (d h).coe_nonneg).trans hs.1
  rw [fourierTimePairKernel_eq (K := restartWindowKernelDeriv K) (d := fun z => z.2.toNNReal)
    (h := (h, s)) (hw s.toNNReal) (hx s.toNNReal) hc, Real.coe_toNNReal _ hs₀]
  rfl

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : Ω → ℝ → TestDual Y}

theorem IsCylindricalWiener.restartWindowNoise_testedWienerPath
    (hW : IsCylindricalWiener 𝓕 P W) (K : H → ℝ → Torus2 → Y →L[ℝ] Y)
    (d : H → ℝ≥0) (r : ℝ≥0) (h : H) (ω : Ω) :
    restartWindowNoise K d r (h, testedWienerPath W ω) = noisePathIntegral (W ω) (K h) r (d h) :=
  restartWindowNoise_eq K d r h (hW.isDistribution_apply ω) (fun _ _ _ => rfl)
    (fun ψ _ => (hW.continuous ω ψ).inner continuous_const)

theorem IsCylindricalWiener.restartWindowNoise_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) (σ : Ω → WithTop ℝ≥0)
    (K : H → ℝ → Torus2 → Y →L[ℝ] Y) (d : H → ℝ≥0) (r : ℝ≥0) (h : H) (ω : Ω) :
    restartWindowNoise K d r (h, testedWienerPath (shiftNoise W σ) ω) =
      noisePathIntegral (shiftNoise W σ ω) (K h) r (d h) :=
  restartWindowNoise_eq K d r h (hW.isDistribution_shiftNoise σ ω) (fun _ _ _ => rfl)
    (hW.continuous_testedWienerPath_shiftNoise σ ω)

end YangMillsGlobal

end
