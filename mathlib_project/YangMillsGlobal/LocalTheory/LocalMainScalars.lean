/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Renorm.CRho
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.SigmaSq

import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.FlatVarianceRenormalization
import YangMillsGlobal.Stochastic.RhoEpsDyadicCutoffConvolution
import YangMillsGlobal.Stochastic.RhoEpsPrimitiveIntegral

/-!
# Integrability of the local map's renormalisation scalars

The coefficients `sigmaSq` and `cRho` are genuine integrals for every mollifier in
`mollifierClass` and every `ε > 0`. These internal results support author question AQ6
for `local:prop-main`.
-/

public section

open MeasureTheory Set

namespace YangMillsGlobal.Proofs

/-- Internal. The integrand defining `sigmaSq` is interval integrable from `0` to `1`. -/
theorem intervalIntegrable_localMain_sigmaSq_integrand {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε : ℝ} (hε : 0 < ε) :
    IntervalIntegrable (fun t => rhoEps ρ ε t ^ 2 / (8 * Real.pi * t)) volume 0 1 :=
  intervalIntegrable_sigmaSq_integrand hρ hε le_rfl zero_le_one

/-- Internal. The inner integrand of `cRho` is interval integrable from `0` to every `t`. -/
theorem intervalIntegrable_localMain_cRho_inner {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε : ℝ} (_hε : 0 < ε) (t : ℝ) :
    IntervalIntegrable (fun s => rhoEps ρ ε s) volume 0 t :=
  (continuous_rhoEps_of_mem hρ ε).intervalIntegrable 0 t

/-- Internal. The outer integrand of `cRho` is integrable on the positive half-line. -/
theorem integrableOn_localMain_cRho_outer {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t => (∫ s in (0 : ℝ)..t, rhoEps ρ ε s) *
      deriv (rhoEps ρ ε) t / (8 * Real.pi * t)) (Ioi (0 : ℝ)) volume := by
  have hεsq : 0 < ε ^ 2 := pow_pos hε 2
  let g (t : ℝ) := (∫ s in (0 : ℝ)..t, rhoEps ρ ε s) * deriv (rhoEps ρ ε) t / t
  have hnear : IntegrableOn g (Ioc 0 (ε ^ 2)) volume := by
    refine integrableOn_zero.congr_fun (fun t ht => ?_) measurableSet_Ioc
    have hzero : (∫ s in (0 : ℝ)..t, rhoEps ρ ε s) = ∫ s in (0 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1.le] at hs
      exact rhoEps_eq_zero_of_mem_Icc_lag hρ hε ⟨hs.1, hs.2.trans ht.2⟩
    simp [g, hzero]
  have htail : IntegrableOn g (Ioi (ε ^ 2)) volume :=
    (integrableOn_and_abs_integral_Ioi_rhoEps_primitive_mul_deriv_div_le hρ hε hεsq).1
  rw [IntegrableOn, ← Ioc_union_Ioi_eq_Ioi hεsq.le]
  simpa only [g, div_div, mul_comm] using Integrable.div_const (hnear.union htail) (8 * Real.pi)

end YangMillsGlobal.Proofs

end
