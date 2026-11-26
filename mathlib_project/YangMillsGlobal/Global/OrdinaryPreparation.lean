module

public import Mathlib.Analysis.Matrix.Normed
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Gauge.IsHolderGauge
public import YangMillsGlobal.Frozen.Gauge.IsSmoothGauge
public import YangMillsGlobal.Frozen.Gauge.GaugeMatrix
public import YangMillsGlobal.Frozen.Analysis.HolderNormLtOne
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Global.OrdinaryCertificate

/-! # Smooth/rough splits and prepared restart data -/

public section

open Filter Set
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#100; vocabulary). A restart state split into a smooth part and a rough part. -/
structure Split (𝔤 V : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  Aplus : Torus2 → OneFormVal 𝔤
  Hplus : Torus2 → V
  Aminus : TestDual (OneFormVal 𝔤)
  Hminus : TestDual V

/-- Internal (#100; vocabulary). The prepared data of one ordinary step on the planned cap: the
smooth flow, the gauge, the gauged rough data and background, the deterministic system and the
three covariant heat kernels of the background. -/
@[expose] def IsPrepared (S : YMHSetting n 𝔤 V) (ϰ : ℝ) (cap : ℝ≥0)
    (z : Split 𝔤 V) (d : Prepared S) : Prop :=
  ∃ Aplus Hplus, IsRepresentedBy Aplus z.Aplus ∧ IsRepresentedBy Hplus z.Hplus ∧
    IsSmoothYMFlowFrom S z.Aplus d.Bplus ∧
    IsGaugeActionConn S (kappaOf ϰ) (d.g 0) (Aplus + z.Aminus) d.A₀ ∧
    IsGaugeActionHiggs S (kappaOf ϰ) (d.g 0) (Hplus + z.Hminus) d.H₀ ∧
    IsGaugeActionHiggs S (kappaOf ϰ) (d.g 0) z.Hminus d.Hrough ∧
    IsInitialClassFlow S (kappaOf ϰ) cap d.A₀ d.B ∧
    (∀ t ∈ Icc (0 : ℝ) cap, IsHolderGauge S (1 - kappaOf ϰ) (d.g t)) ∧
    (∀ t ∈ Ioc (0 : ℝ) cap, IsSmoothGauge S (d.g t)) ∧
    (∀ t ∈ Icc (0 : ℝ) cap,
      Tendsto (fun s => holderNormLtOne (1 - kappaOf ϰ)
        (gaugeMatrix S (d.g s) - gaugeMatrix S (d.g t))) (𝓝[Icc (0 : ℝ) cap] t) (𝓝 0)) ∧
    IsDeterministicSystemSol S cap d.B d.C d.H d.H₀ ∧
    deterministicContinuityNorm (oneFormAct S.bracket) d.B cap 0 d.C < ⊤ ∧
    deterministicContinuityNorm (higgsAct S) d.B cap (kappaOf ϰ) d.H < ⊤ ∧
    IsCovHeatKernelCurv S S.bracket cap d.B d.q ∧
    IsCovHeatKernel (oneFormAct S.bracket) cap d.B d.p' ∧
    IsCovHeatKernel (higgsAct S) cap d.B d.p

end YangMillsGlobal

end
