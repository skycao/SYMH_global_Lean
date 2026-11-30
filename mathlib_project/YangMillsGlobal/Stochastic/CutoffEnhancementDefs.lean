/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.LocalPropMain
public import YangMillsGlobal.Frozen.Section8.LocalRemY
public import YangMillsGlobal.Frozen.Section8.LocalUnknownsZero
public import YangMillsGlobal.Frozen.Section8.RemainderPairProduct
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.SYMHEps.IsNoiseApprox
public import YangMillsGlobal.Frozen.SYMHEps.NoiseConn
public import YangMillsGlobal.Frozen.SYMHEps.NoiseHiggs
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Analysis.TendstoNegHolderUniformlyOn

/-! Internal (#106; shared interface for cutoff enhancement). -/

public section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct InnerProductSpace
namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe u
variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#106; stochastic inputs, background, and heat kernels). -/
structure Inputs (S : YMHSetting n 𝔤 V) (χ : ℝ → ℝ)
    (Ω : Type u) [mΩ : MeasurableSpace Ω] where
  P : Measure Ω
  filtration : Filtration ℝ≥0 mΩ
  W : Ω → ℝ → TestDual Y
  T : ℝ
  A₀ : TestDual Conn
  B : ℝ → Torus2 → Conn
  q : Kernel Conn
  p' : Kernel Conn
  p : Kernel V
  ρ : ℝ → ℝ

variable {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type u} [MeasurableSpace Ω]

/-- Internal (#106; source assumptions on the data and the common time horizon). -/
@[expose] def Inputs.Admissible (I : Inputs S χ Ω) (C₀ ϰ T₀ : ℝ) : Prop :=
  IsProbabilityMeasure I.P ∧ IsCylindricalWiener I.filtration I.P I.W ∧
  (0 < I.T ∧ I.T ≤ T₀) ∧ I.ρ ∈ mollifierClass ∧
  IsInitialClassFlow S (kappaOf ϰ) I.T I.A₀ I.B ∧
  lossFactor S C₀ ϰ I.T I.B ≤ ENNReal.ofReal (I.T ^ (-deltaLossOf ϰ)) ∧
  IsCovHeatKernelCurv S S.bracket I.T I.B I.q ∧
  IsCovHeatKernel (oneFormAct S.bracket) I.T I.B I.p' ∧
  IsCovHeatKernel (higgsAct S) I.T I.B I.p

/-- Internal (#106; constants uniform over the probability space and admissible data). -/
@[expose] def UniformBound (S : YMHSetting n 𝔤 V) (χ : ℝ → ℝ)
    (Q : ∀ {Ω : Type u} [MeasurableSpace Ω], Inputs S χ Ω → ℝ → ℝ → Prop) : Prop :=
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
    ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω),
        I.Admissible C₀ ϰ T₀ → Q I ϰ C

/-- Internal (#106; the enhanced data at one cutoff). -/
@[expose] noncomputable def Inputs.D (I : Inputs S χ Ω) (ϰ : ℝ) (ω : Ω) (m : ℕ) :
    EnhancedData 𝔤 V :=
  makeEnhancedData S I.B ϰ I.T (yKernel I.p' I.p) χ I.ρ m
    (cutoffEnhancedAnsatz S I.B I.T χ I.ρ I.q I.p (I.W ω) m)

/-- Internal (#106; the full linear response at one cutoff). -/
@[expose] noncomputable def Inputs.L (I : Inputs S χ Ω) (ω : Ω) (m : ℕ) :
    ℝ → Torus2 → Y :=
  cutoffLinearSum I.T χ I.ρ I.q I.p (I.W ω) m

/-- Internal (#106; extended Lᵖ moments at the stated chaos degree). -/
@[expose] def Moment (P : Measure Ω) (U : Ω → ℝ≥0∞) (d : ℕ) (M : ℝ) : Prop :=
  AEMeasurable U P ∧ ∀ p : ℝ, 2 ≤ p →
    eLpNorm U (ENNReal.ofReal p) P ≤ ENNReal.ofReal (M * p ^ ((d : ℝ) / 2))

/-- Internal (#106; moments of the cutoff supremum, a.e. measurability at each cutoff, and the
pathwise Cauchy limit). -/
@[expose] def Control {F : Type*} [Sub F] (P : Measure Ω) (X : Ω → ℕ → F)
    (N : F → ℝ≥0∞) (d : ℕ) (M : ℝ) : Prop :=
  Moment P (fun ω => ⨆ m, N (X ω m)) d M ∧
    (∀ m, AEMeasurable (fun ω => N (X ω m)) P) ∧
    ∀ᵐ ω ∂P, Tendsto (fun mm : ℕ × ℕ => N (X ω mm.1 - X ω mm.2)) atTop (𝓝 0)

/-- Internal (#106; time scaling before taking the root of a component). -/
@[expose] noncomputable def rawScale (T ϰ C : ℝ) (d : ℕ) : ℝ :=
  C * T ^ (-((d : ℝ) * lambda1Of ϰ / 2))

/-- Internal (#106; the temporal norm with the exponent prescribed by ϰ). -/
@[expose] noncomputable def timeNorm (I : Inputs S χ Ω) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ϰ a : ℝ) (f : ℝ → Torus2 → F) : ℝ≥0∞ :=
  timeRegLrENorm I.T a (ENNReal.ofReal (rOf ϰ)) f

/-- Internal (#106; mean of the renormalized second power). -/
@[expose] noncomputable def varianceDefect
    (I : Inputs S χ Ω) (ϰ : ℝ) (m : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  ∫ ω, (I.D ϰ ω m).powerTwo t x ∂I.P

/-- Internal (#106; mean of the renormalized paracontrolled tensor). -/
@[expose] noncomputable def paraMeanDefect
    (I : Inputs S χ Ω) (ϰ : ℝ) (i l : Fin 2) (m : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  ∫ ω, (I.D ϰ ω m).paracontrolled i l t x ∂I.P

/-- Internal (#106; mixed-norm bound and rate of cutoff convergence). -/
@[expose] def MixedNormControl {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T q : ℝ) (f : ℕ → ℝ → Torus2 → F) (M C b : ℝ) : Prop :=
  let N := fun g : ℝ → Torus2 → F =>
    eLpNorm (fun t => eLpNorm (g t) ⊤ volume)
      (ENNReal.ofReal q) (volume.restrict (Icc 0 T))
  (∀ m, AEStronglyMeasurable (Function.uncurry (f m))
    ((volume.restrict (Icc 0 T)).prod (volume : Measure Torus2))) ∧
  (⨆ m, N (f m)) ≤ ENNReal.ofReal M ∧
    ∀ m n : ℕ, N (f m - f n) ≤ ENNReal.ofReal (C * (((2 : ℝ) ^ min m n)⁻¹) ^ b)

/-- Internal (#106; smoothness on the spatial lift over positive times). -/
abbrev LiftSmooth (T : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → Torus2 → F) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
    (Ioc (0 : ℝ) T ×ˢ univ)

/-- Internal (#106; smooth response and locally uniform convergence of its derivatives). -/
@[expose] def SmoothResponse {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (T : ℝ) (K : Kernel F) (a : ℝ → ℝ)
    (w : ℝ → TestDual F) : Prop :=
  let Q := Ioc (0 : ℝ) T ×ˢ (univ : Set (Fin 2 → ℝ))
  let L := fun (z : ℝ × (Fin 2 → ℝ)) =>
    pathwiseResponse w (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) z.1
  let Lr := fun r (z : ℝ × (Fin 2 → ℝ)) =>
    noisePathIntegral w (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) r z.1
  ContDiffOn ℝ (⊤ : ℕ∞) L Q ∧
    ∀ b ∈ Ioc (0 : ℝ) T, ∀ k : ℕ,
      TendstoUniformlyOn (fun r => iteratedFDerivWithin ℝ k (Lr r) Q)
        (iteratedFDerivWithin ℝ k L Q) (𝓝[>] (0 : ℝ))
        (Icc b T ×ˢ (univ : Set (Fin 2 → ℝ)))

/-- Internal (#106; pathwise linear equations, smoothness, support, and the remainder identity). -/
@[expose] def Inputs.LinearFacts (I : Inputs S χ Ω) (ϰ : ℝ) (ω : Ω) : Prop :=
  ∀ m : ℕ,
    ∃ ξ : ℝ → Torus2 → Conn, ∃ ζ : ℝ → Torus2 → V,
      let ε := ((2 : ℝ) ^ m)⁻¹
      let L := I.L ω m
      let D := I.D ϰ ω m
      IsNoiseApprox I.ρ ε I.T I.q (fun t => noiseConn (I.W ω t)) ξ ∧
      IsNoiseApprox I.ρ ε I.T I.p (fun t => noiseHiggs (I.W ω t)) ζ ∧
      LiftSmooth I.T ξ ∧ LiftSmooth I.T ζ ∧
      SmoothResponse I.T I.q (rhoEps I.ρ ε) (fun t => noiseConn (I.W ω t)) ∧
      SmoothResponse I.T I.p (rhoEps I.ρ ε) (fun t => noiseHiggs (I.W ω t)) ∧
      SmoothResponse I.T I.q (deriv (rhoEps I.ρ ε)) (fun t => noiseConn (I.W ω t)) ∧
      SmoothResponse I.T I.p (deriv (rhoEps I.ρ ε)) (fun t => noiseHiggs (I.W ω t)) ∧
      IsClassicalSolOn (fun t l x => covLapCurv S S.bracket (I.B t) l x + ξ t x)
        (Ioc 0 I.T) (fun t x => (L t x).fst) ∧
      IsClassicalSolOn (fun t l x => covLap (higgsAct S) (I.B t) l x + ζ t x)
        (Ioc 0 I.T) (fun t x => (L t x).snd) ∧
      (∀ j, LiftSmooth I.T (D.ansatz.linear j) ∧ LiftSmooth I.T (D.ansatz.quadraticConn j) ∧
        LiftSmooth I.T (D.ansatz.quadraticHiggsCurrent j) ∧
        LiftSmooth I.T (D.ansatz.quadraticMixed j)) ∧
      (∀ t ∈ Icc 0 (ε ^ 2), L t = 0) ∧
      (∀ j : ℕ, lowDyadicScale I.T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc 0 I.T, ∀ x,
        localRemY D LocalUnknowns.zero j t x = dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j)
          (remainderPairProduct S I.B (fun _ => L) 0 0) t x)

/-- Internal (#106; uniform convergence of the represented fields in negative Hölder norms). -/
@[expose] def SoftLimit (I : Inputs S χ Ω) (ϰ : ℝ) (ω : Ω) : Prop :=
  let s := Icc (0 : ℝ) I.T
  let α := -kappaOf ϰ
  ∃ (A : ℕ → ℝ → TestDual Conn) (H : ℕ → ℝ → TestDual V)
    (ALim : ℝ → TestDual Conn) (HLim : ℝ → TestDual V),
    (∀ m t, t ∈ s →
      IsRepresentedBy (A m t) (fun x => (I.L ω m t x).fst) ∧
      IsRepresentedBy (H m t) (fun x => (I.L ω m t x).snd)) ∧
    IsContNegHolderOn α s ALim ∧ IsContNegHolderOn α s HLim ∧
    TendstoNegHolderUniformlyOn α s A ALim atTop ∧
    TendstoNegHolderUniformlyOn α s H HLim atTop

/-- Internal (#106; the derivative tensor with three independently specified inputs). -/
@[expose] noncomputable def derivativeTriple (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2)
    (m : ℕ) (a b c : Ω) (t : ℝ) (x : Torus2) : Y₂ :=
  let d := fun j : ℕ => (2 : ℝ) ^ j
  let θ := thetaOf ϰ
  let R := {v : ℕ × ℕ // lowDyadicScale I.T ≤ d v.1 ∧ lowDyadicScale I.T ≤ d v.2 ∧
    ¬ d v.1 ≤ (d v.2) ^ (1 - θ) ∧ ¬ d v.2 ≤ (d v.1) ^ (1 - θ)}
  let f := fun s y => Q (I.L a m s y) (covD (yAct S) (I.B s) k (I.L b m s) y)
  ∑' v : R, dyadicDuhamel (yKernel I.q I.p) χ (d v.1.1) f t x ⊗ₜ[ℝ]
    covD (yAct S) (I.B t) l ((I.D ϰ c m).ansatz.linear v.1.2 t) x

/-- Internal (#106; contraction of the first two inputs of the derivative tensor). -/
@[expose] noncomputable def contraction12
    (I : Inputs S χ Ω) (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  ∫ η, derivativeTriple I ϰ Q k l m η η ω t x ∂I.P

/-- Internal (#106; contraction of the first and third inputs of the derivative tensor). -/
@[expose] noncomputable def contraction13
    (I : Inputs S χ Ω) (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  ∫ η, derivativeTriple I ϰ Q k l m η ω η t x ∂I.P

/-- Internal (#106; contraction of the last two inputs of the derivative tensor). -/
@[expose] noncomputable def contraction23
    (I : Inputs S χ Ω) (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  ∫ η, derivativeTriple I ϰ Q k l m ω η η t x ∂I.P

/-- Internal (#106; the last contraction with its explicit diagonal subtraction). -/
@[expose] noncomputable def renorm23
    (I : Inputs S χ Ω) (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  let ε := ((2 : ℝ) ^ m)⁻¹
  let e := stdOrthonormalBasis ℝ Y
  contraction23 I ϰ Q k l ω m t x -
    (if k = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0) •
      ∑ a, Q (I.L ω m t x) (e a) ⊗ₜ[ℝ] e a

end YangMillsGlobal.Proofs.CutoffEnhancement
end
