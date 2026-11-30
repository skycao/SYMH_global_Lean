/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.NlBlockNorm
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.BackwardKernelEquation

/-! Internal norms, kernel rows, and estimate predicates for the Section 7.2 Schauder bounds. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal.Proofs

/-! ### Fields and norms on the cylinder -/

/-- TeX L8380–8382 and L8622–8623. A time-dependent field on the torus. -/
abbrev SchauderCylinderField (E : Type*) := ℝ → Torus2 → E

/-- TeX L8383–8384 and L8625–8626. The product measure on the positive-time cylinder. -/
noncomputable abbrev schauderCylinder (T : ℝ) : Measure (ℝ × Torus2) :=
  (volume.restrict (Ioc (0 : ℝ) T)).prod volume

/-- TeX L8383–8384 and L8535–8555. The joint essential supremum on the cylinder. -/
noncomputable abbrev schauderJointSup {E : Type*} [NormedAddCommGroup E] (T : ℝ)
    (f : SchauderCylinderField E) : ℝ≥0∞ :=
  eLpNorm (Function.uncurry f) ⊤ (schauderCylinder T)

/-- TeX L8541–8546 and L8665–8667. Spatial (C^1) regularity on every positive-time slice. -/
def schauderSliceC1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (f : SchauderCylinderField E) : Prop :=
  ∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (fun ξ : Fin 2 → ℝ => f t (torusProj ξ))

/-- TeX L8392–8394 and L8541–8546. Apply a spatial covariant derivative at each time. -/
noncomputable abbrev schauderSpatialInput {𝔤 E : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : SchauderCylinderField (OneFormVal 𝔤)) (i : Fin 2)
    (f : SchauderCylinderField E) : SchauderCylinderField E :=
  fun t => covD act (B t) i (f t)

/-- TeX L3567–3576 and L8557–8577. The time primitive with lower endpoint zero. -/
noncomputable abbrev schauderPrimitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchauderCylinderField E) (s : ℝ) (y : Torus2) : E :=
  ∫ u in (0 : ℝ)..s, f u y

/-- TeX L8625–8630. Weight a field by the indicated power of time. -/
noncomputable def schauderWeightedField {E : Type*} [SMul ℝ E]
    (η : ℝ) (f : SchauderCylinderField E) : SchauderCylinderField E :=
  fun t x => t ^ (-η / 2) • f t x

/-- TeX L8625–8626 and L8634–8641. The joint essential supremum of the weighted field. -/
noncomputable def schauderWeightedJointENorm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T η : ℝ) (f : SchauderCylinderField E) : ℝ≥0∞ :=
  schauderJointSup T (schauderWeightedField η f)

/-- TeX L8625–8630. The maximum of the block and lowest-scale weight factors. -/
noncomputable def schauderWeightedScale (T N η ν : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (max (N ^ (ν - η)) (lowDyadicScale T ^ (ν - η)))

/-- TeX L8385–8386 and L8627–8630. The dyadic factor for the temporal estimate. -/
noncomputable def schauderTemporalScale (N β : ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (N ^ (-β + 2 / r.toReal))

/-! ### Kernel choices and localized rows -/

/-- TeX L8441–8458 and L8549–8553. The source times in the positive dyadic lag window. -/
noncomputable abbrev schauderLagWindow (N t : ℝ) : Set ℝ :=
  Ioi 0 ∩ Icc (t - 16 / N ^ 2) (t - 1 / (16 * N ^ 2))

/-- TeX L8653–8667. The input and lag cutoffs can both be supported at some source time. -/
def dyadicInputLagOverlap (M N t : ℝ) : Prop :=
  ∃ s : ℝ, M ^ 2 * s ∈ Icc (1 / 16 : ℝ) 16 ∧
    N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16

section MixedRows

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- TeX L8446–8456. Keep Gronwall and the polynomial loss in extended nonnegative reals. -/
noncomputable abbrev mixedRowLoss (S : YMHSetting n 𝔤 V) (B : SchauderCylinderField (OneFormVal 𝔤))
    (T C₀ C : ℝ) (k m d : ℕ) :=
  ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
    (1 + curvNorm S B (fun r => curvature S (B r)) 0 T (max k (m + 2 * d))) ^
      (k + m + 2 * d + 2)

/-- TeX L8441–8458. Use the same dyadic majorant for raw and cutoff rows. -/
noncomputable abbrev mixedRowScale (c N s : ℝ) (k m d : ℕ) (y x : Torus2) :=
  ENNReal.ofReal ((min s (N ^ 2)⁻¹) ^ ((if d = 0 then -(m : ℝ) else -((m : ℝ) + 2)) / 2) *
    N ^ (k + 2) * Real.exp (-(c * N ^ 2 * dist x y ^ 2)))

/-- TeX L8441–8458. Package the degree-wise raw bounds with a common Gaussian rate. -/
def MixedBareRows (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (valid : ℝ → SchauderCylinderField (OneFormVal 𝔤) → OperatorKernel E → Prop)
    (C₀ c : ℝ) : Prop :=
  ∀ k m d : ℕ, d ≤ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ {T s t N : ℝ} {B : SchauderCylinderField (OneFormVal 𝔤)} {K : OperatorKernel E},
      0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B → valid T B K →
      0 < N → 0 < s → s < t → t ≤ T →
      (64 : ℝ)⁻¹ * (N ^ 2)⁻¹ ≤ t - s → t - s ≤ 64 * (N ^ 2)⁻¹ →
      ∀ (w : List (Option (Fin 2))) (v : List (Fin 2)), parabolicOrder w = k → v.length = m →
      ∀ y x : Torus2, ‖mixedKernelRow act B K T w v d s y t x‖ₑ ≤
        mixedRowLoss S B T C₀ C k m d * mixedRowScale c N s k m d y x

/-- TeX L8541–8546. Apply a terminal word to a dyadically localized kernel row. -/
noncomputable abbrev schauderTerminalRow (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : SchauderCylinderField (OneFormVal 𝔤)) (K : OperatorKernel E) (χ : ℝ → ℝ)
    (T N : ℝ) (w : List (Option (Fin 2))) (t : ℝ) (x : Torus2) (s : ℝ) (y : Torus2) :
    E →L[ℝ] E :=
  spaceTimeDerivativeWord (kernelTerminalAction act) B T
    (fun t' x' => dyadicKernel K χ N t' x' s y) w t x

/-- TeX L8440–8459 and L8540–8591. The localized mixed row bounds used by the estimators. -/
def localizedRowBounds (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : SchauderCylinderField (OneFormVal 𝔤)) (K : OperatorKernel E) (χ : ℝ → ℝ)
    (T N : ℝ) (Λ : ℝ≥0∞) (d : ℕ) (C c : ℝ) : Prop :=
  ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 → ∀ v : List (Fin 2), v.length ≤ 1 →
    ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T → ∀ y x : Torus2,
      ‖mixedKernelRow act B (fun a b r z => dyadicKernel K χ N r z a b) T w v d s y t x‖ₑ ≤
        ENNReal.ofReal C * Λ *
          ENNReal.ofReal ((min s (N ^ 2)⁻¹) ^ (-((v.length : ℝ) + 2 * d) / 2) *
            N ^ (parabolicOrder w + 2) * Real.exp (-(c * N ^ 2 * dist x y ^ 2)))

end MixedRows

/-! ### Unweighted input and estimate predicates -/

section Unweighted

variable {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- TeX L8383–8394. The unweighted block norm with the input-order normalization. -/
noncomputable abbrev schauderScaledBlockNorm (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : SchauderCylinderField (OneFormVal 𝔤)) (K : OperatorKernel E) (χ : ℝ → ℝ)
    (T α N m : ℝ) (f : SchauderCylinderField E) : ℝ≥0∞ :=
  ENNReal.ofReal (N ^ (-α - m)) * nlBlockNorm act B K χ T α 0 N f

/-- TeX L8383–8384 and L8535–8555. The joint supremum estimates at input orders zero and one. -/
def endpointBounds (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : SchauderCylinderField (OneFormVal 𝔤)) (K : OperatorKernel E) (χ : ℝ → ℝ)
    (T α N : ℝ) (Λ : ℝ≥0∞) (C : ℝ) : Prop :=
  ∀ f : SchauderCylinderField E,
    (schauderScaledBlockNorm act B K χ T α N 0 f ≤ ENNReal.ofReal C * Λ * schauderJointSup T f) ∧
    (schauderSliceC1 T f → ∀ i : Fin 2,
      Integrable (Function.uncurry (schauderSpatialInput act B i f)) (schauderCylinder T) →
      schauderScaledBlockNorm act B K χ T α N 1 (schauderSpatialInput act B i f) ≤
        ENNReal.ofReal C * Λ * schauderJointSup T f)

/-- TeX L8385–8386 and L8557–8591. The temporal estimates at the admissible input orders. -/
def temporalBounds (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : SchauderCylinderField (OneFormVal 𝔤)) (K : OperatorKernel E) (χ : ℝ → ℝ)
    (T α N β : ℝ) (r Λ : ℝ≥0∞) (C : ℝ) : Prop :=
  ∀ f : SchauderCylinderField E,
    ((0 : ℝ) < 2 + β → Integrable (Function.uncurry f) (schauderCylinder T) →
      schauderScaledBlockNorm act B K χ T α N 0 f ≤
        ENNReal.ofReal C * Λ * schauderTemporalScale N β r *
          timeRegLrENorm T (β / 2) r f) ∧
    ((1 : ℝ) < 2 + β → schauderSliceC1 T f →
      Integrable (Function.uncurry f) (schauderCylinder T) →
      ∀ i : Fin 2,
      Integrable (Function.uncurry (schauderSpatialInput act B i f)) (schauderCylinder T) →
      schauderScaledBlockNorm act B K χ T α N 1 (schauderSpatialInput act B i f) ≤
        ENNReal.ofReal C * Λ * schauderTemporalScale N β r *
          timeRegLrENorm T (β / 2) r f)

end Unweighted

/-! ### Bilinear forcings and kernel choices on the noise space -/

section NoiseSpace

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- TeX L8440–8449. The Higgs action as a linear map into linear maps. -/
noncomputable abbrev schauderHiggsAct (S : YMHSetting n 𝔤 V) :=
  (ContinuousLinearMap.coeLM ℝ).comp S.ρStar

/-- TeX L8380–8394. The type of bilinear forcings on the noise space. -/
noncomputable abbrev SchauderBilinear (𝔤 V : Type*)
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V

/-- TeX L8388–8394 and L8519–8534. Pair a field with a spatially differentiated field. -/
noncomputable abbrev schauderProductInput (S : YMHSetting n 𝔤 V) (Q : SchauderBilinear 𝔤 V)
    (B : SchauderCylinderField (OneFormVal 𝔤)) (i : Fin 2)
    (φ ψ : SchauderCylinderField (NoiseSpace 𝔤 V)) : SchauderCylinderField (NoiseSpace 𝔤 V) :=
  fun t y => Q (φ t y) (schauderSpatialInput (yAct S) B i ψ t y)

/-- TeX L8344–8351 and L8402–8404. Choose either one-form kernel for the noise-space kernel. -/
def SchauderKernelChoice (S : YMHSetting n 𝔤 V) (T : ℝ)
    (B : SchauderCylinderField (OneFormVal 𝔤)) (p : OperatorKernel V)
    (K : OperatorKernel (NoiseSpace 𝔤 V)) : Prop :=
  (∃ q, IsCovHeatKernelCurv S S.bracket T B q ∧ K = yKernel q p) ∨
    (∃ p', IsCovHeatKernel (oneFormAct S.bracket) T B p' ∧ K = yKernel p' p)

end NoiseSpace

/-- TeX L8634–8641 and L8649. The bilinear operator norm enlarged by one. -/
noncomputable def schauderBilinearBound {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (Q : F →ₗ[ℝ] F →ₗ[ℝ] F) : ℝ :=
  1 + ‖Q.toContinuousBilinearMap‖

/-! ### Weighted estimate predicates and their common input order -/

/-- TeX L8625–8630. Select either the identity or one spatial covariant derivative. -/
abbrev SchauderInputDerivative := Option (Fin 2)

/-- TeX L8625–8630. The order of the selected input derivative. -/
def schauderInputOrder : SchauderInputDerivative → ℝ
  | none => 0
  | some _ => 1

/-- TeX L8625–8641. The block normalization for the selected input derivative. -/
noncomputable def inputNormalization (N α : ℝ) : SchauderInputDerivative → ℝ≥0∞
  | none => ENNReal.ofReal (N ^ (-α))
  | some _ => ENNReal.ofReal (N ^ (-α - 1))

section Weighted

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- TeX L8625–8630 and L8653–8667. Apply the selected input derivative to the field. -/
noncomputable def schauderDifferentiatedInput
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : SchauderCylinderField (OneFormVal 𝔤))
    (f : SchauderCylinderField E) : SchauderInputDerivative → SchauderCylinderField E
  | none => f
  | some i => schauderSpatialInput act B i f

/-- TeX L8541–8546 and L8653–8667. The spatial regularity and integrability for order one. -/
def schauderDerivativeInputPremises
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : SchauderCylinderField (OneFormVal 𝔤))
    (T : ℝ) (f : SchauderCylinderField E) : SchauderInputDerivative → Prop
  | none => True
  | some i => schauderSliceC1 T f ∧
      Integrable (Function.uncurry (schauderSpatialInput act B i f)) (schauderCylinder T)

/-- TeX L8627–8630. The weighted temporal bound for a dyadic block. -/
def WeightedTemporalEstimate
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : SchauderCylinderField (OneFormVal 𝔤))
    (K : OperatorKernel E) (χ : ℝ → ℝ) (T N β η ν : ℝ) (r A : ℝ≥0∞) : Prop :=
  ∀ (α : ℝ) (m : SchauderInputDerivative) (f : SchauderCylinderField E),
    schauderInputOrder m < 2 + β + η →
    Integrable (Function.uncurry f) (schauderCylinder T) →
    schauderDerivativeInputPremises act B T f m →
    inputNormalization N α m *
        nlBlockNorm act B K χ T α ν N (schauderDifferentiatedInput act B f m) ≤
      A * schauderWeightedScale T N η ν * schauderTemporalScale N β r *
        timeRegLrENorm T (β / 2) r (schauderWeightedField η f)

/-- TeX L8385–8386 and L8651–8657. The unweighted temporal input to the weighted estimate. -/
def UnweightedTemporalEstimate
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : SchauderCylinderField (OneFormVal 𝔤))
    (K : OperatorKernel E) (χ : ℝ → ℝ) (T N β : ℝ) (r A : ℝ≥0∞) : Prop :=
  ∀ (m : SchauderInputDerivative) (f : SchauderCylinderField E),
    schauderInputOrder m < 2 + β →
    Integrable (Function.uncurry f) (schauderCylinder T) →
    schauderDerivativeInputPremises act B T f m →
    inputNormalization N 0 m *
        nlBlockNorm act B K χ T 0 0 N (schauderDifferentiatedInput act B f m) ≤
      A * schauderTemporalScale N β r * timeRegLrENorm T (β / 2) r f

/-- TeX L8625–8626. The weighted joint supremum bound for a dyadic block. -/
def WeightedJointEstimate
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : SchauderCylinderField (OneFormVal 𝔤))
    (K : OperatorKernel E) (χ : ℝ → ℝ) (T N η ν : ℝ) (A : ℝ≥0∞) : Prop :=
  ∀ (α : ℝ) (m : SchauderInputDerivative) (f : SchauderCylinderField E),
    schauderInputOrder m < 2 + η →
    schauderDerivativeInputPremises act B T f m →
    inputNormalization N α m *
        nlBlockNorm act B K χ T α ν N (schauderDifferentiatedInput act B f m) ≤
      A * schauderWeightedScale T N η ν * schauderWeightedJointENorm T η f

/-- TeX L8541–8546 and L8653–8657. The localized row is integrable against every joint L¹ input. -/
def DyadicRowsPreserveL1 (K : OperatorKernel E) (χ : ℝ → ℝ) (T N : ℝ) : Prop :=
  ∀ f : SchauderCylinderField E, Integrable (Function.uncurry f) (schauderCylinder T) →
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (f z.1 z.2))
        (Ioo 0 t ×ˢ univ)

end Weighted

end YangMillsGlobal.Proofs
