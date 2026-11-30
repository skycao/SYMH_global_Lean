/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.MehlerModel
public import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleGeneral
public import YangMillsGlobal.YMFlow.RoughBackgroundAdjointCovariance
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv

import YangMillsGlobal.YMFlow.RoughBackgroundAdjointRepresentation
import YangMillsGlobal.YMFlow.RoughBackgroundCurvedDifferenceGeneral
import YangMillsGlobal.YMFlow.RoughBackgroundCurvedDuhamelGeneral

/-!
# Curved heat differences for gauge-paired Yang–Mills backgrounds

The pulled-back adjoint one-form heat equation splits into a divergence term and
lower-order terms, including the curl and quadratic parts of the curvature difference.
The difference has zero negative Hölder trace and an integrable raw forcing, which
give its curved Duhamel formula on every positive prefix. See
`Yang-Mills_Global.tex` L6357–6365 and L6686–6698.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Matrix.Norms.Elementwise NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal. The directional flux of the curved heat difference. -/
@[expose] noncomputable def roughCurvedDifferenceFlux (S : YMHSetting n 𝔤 V)
    (U : Torus2 → OneFormVal 𝔤) (u : Torus2 → OneFormVal 𝔤)
    (j : Fin 2) (x : Torus2) : OneFormVal 𝔤 :=
  (2 : ℝ) • oneFormAct S.bracket (U x j) (u x)

/-- Internal. The lower-order forcing, with the curvature difference expanded in dimension two. -/
@[expose] noncomputable def roughCurvedDifferenceLowerOrder (S : YMHSetting n 𝔤 V)
    (Bs U u : Torus2 → OneFormVal 𝔤) (x : Torus2) : OneFormVal 𝔤 :=
  -((2 : ℝ) • oneFormAct S.bracket (backgroundCovDivergence S Bs U x) (u x)) +
    (∑ j : Fin 2, oneFormAct S.bracket (U x j) (oneFormAct S.bracket (U x j) (u x))) +
    (2 : ℝ) • rotBlock (S.bracket (covariantCurl S Bs U x + S.bracket (U x 0) (U x 1))) (u x)

/-- Internal. The raw forcing before integrating the directional flux by parts. -/
@[expose] noncomputable def roughCurvedDifferenceForcing (S : YMHSetting n 𝔤 V)
    (Bs U u : Torus2 → OneFormVal 𝔤) (x : Torus2) : OneFormVal 𝔤 :=
  (∑ j : Fin 2, covD (oneFormAct S.bracket) Bs j (roughCurvedDifferenceFlux S U u j) x) +
    roughCurvedDifferenceLowerOrder S Bs U u x

/-- Internal. The pullback difference solves the forced reference equation at interior times. -/
theorem roughCurvedDifference_classical (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} {Bs B U L v w : ℝ → Torus2 → OneFormVal 𝔤}
    {u₀ v₀ w₀ : TestDual (OneFormVal 𝔤)} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hv : IsCovHeatPropagationCurv S S.bracket κ T Bs v₀ v)
    (hw : IsCovHeatPropagationCurv S S.bracket κ T B w₀ w) :
    let pull := fun t x => adjointOneFormOperator S (g t x)⁻¹ (w t x)
    IsClassicalSolOn
      (fun t z x => covLapCurv S S.bracket (Bs t) z x +
        roughCurvedDifferenceForcing S (Bs t) (U t) (pull t) x)
      (Ioc 0 T) (pull - v) := by
  exact roughCurvedDifferenceGeneral_classical S (adjointRepresentation S)
    (continuous_adjointRepresentation S) (adjointRepresentationDeriv S)
    (adjointRepresentation_exp S) hA hBs hv hw

/-- Internal. The pulled-back difference converges to zero in negative Hölder norm. -/
theorem roughCurvedDifference_zeroTrace (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {Bs B U L v w : ℝ → Torus2 → OneFormVal 𝔤}
    {u₀ v₀ w₀ : TestDual (OneFormVal 𝔤)} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hAct : IsRoughAdjointOneFormAction S κ g₀ v₀ w₀)
    (hv : IsCovHeatPropagationCurv S S.bracket κ T Bs v₀ v)
    (hw : IsCovHeatPropagationCurv S S.bracket κ T B w₀ w)
    (ψ : ℝ → C(Torus2, OneFormVal 𝔤))
    (hψ : ∀ s ∈ Ioc 0 T, ∀ x, ψ s x = adjointOneFormOperator S (g s x)⁻¹ (w s x) - v s x) :
    Tendsto (fun s => negHolderNorm (-κ) (torusContinuousTestDual (ψ s)))
      (𝓝[>] 0) (𝓝 0) := by
  exact roughCurvedDifferenceGeneral_zeroTrace S (adjointRepresentation S)
    (continuous_adjointRepresentation S) (adjointRepresentationDeriv S)
    (adjointRepresentation_exp S) hκ hκ' hA hAct hv hw ψ hψ

/-- Internal. The pointwise difference equation holds with the within-slab time derivative. -/
theorem roughCurvedDifference_hasDerivWithinAt (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} {Bs B U L v w : ℝ → Torus2 → OneFormVal 𝔤}
    {u₀ v₀ w₀ : TestDual (OneFormVal 𝔤)} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hv : IsCovHeatPropagationCurv S S.bracket κ T Bs v₀ v)
    (hw : IsCovHeatPropagationCurv S S.bracket κ T B w₀ w)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    let pull := fun s y => adjointOneFormOperator S (g s y)⁻¹ (w s y)
    let ψ := pull - v
    HasDerivWithinAt (fun s => ψ s x) (covLapCurv S S.bracket (Bs t) (ψ t) x +
      roughCurvedDifferenceForcing S (Bs t) (U t) (pull t) x) (Ioc 0 T) t := by
  exact roughCurvedDifferenceGeneral_hasDerivWithinAt S (adjointRepresentation S)
    (continuous_adjointRepresentation S) (adjointRepresentationDeriv S)
    (adjointRepresentation_exp S) hA hBs hv hw ht x

/-- Internal. The split forcing has the joint regularity needed for curved kernel estimates. -/
theorem roughCurvedDifference_forcingRegularity (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} {Bs B U L w : ℝ → Torus2 → OneFormVal 𝔤}
    {u₀ w₀ : TestDual (OneFormVal 𝔤)} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hw : IsCovHeatPropagationCurv S S.bracket κ T B w₀ w) :
    let pull := fun t x => adjointOneFormOperator S (g t x)⁻¹ (w t x)
    (∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      roughCurvedDifferenceFlux S (U z.1) (pull z.1) j (torusProj z.2)) (Ioc 0 T ×ˢ univ)) ∧
    ContinuousOn (Function.uncurry (fun s => roughCurvedDifferenceLowerOrder S (Bs s) (U s)
      (pull s))) (Ioc 0 T ×ˢ univ) := by
  exact roughCurvedDifferenceGeneral_forcingRegularity S (adjointRepresentation S)
    (continuous_adjointRepresentation S) (adjointRepresentationDeriv S)
    (adjointRepresentation_exp S) hA hBs hw

/-- Internal. The curved kernel represents the gauge-paired difference on each positive prefix. -/
theorem roughCurvedDifference_eq_duhamel (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT₁ : T ≤ 1) (hCK : 0 ≤ C * K)
    {Bs B U L v w : ℝ → Torus2 → OneFormVal 𝔤}
    {u₀ v₀ w₀ : TestDual (OneFormVal 𝔤)} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hAct : IsRoughAdjointOneFormAction S κ g₀ v₀ w₀)
    (hv : IsCovHeatPropagationCurv S S.bracket κ T Bs v₀ v)
    (hw : IsCovHeatPropagationCurv S S.bracket κ T B w₀ w)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T Bs q) :
    let pull := fun t x => adjointOneFormOperator S (g t x)⁻¹ (w t x)
    ∃ G : ℝ → C(Torus2, OneFormVal 𝔤), ContinuousOn G (Ioc 0 T) ∧
      IntervalIntegrable G volume 0 T ∧
      (∀ s ∈ Ioc 0 T, ∀ y, G s y = roughCurvedDifferenceForcing S (Bs s) (U s) (pull s) y) ∧
      ∀ t ∈ Ioc 0 T, ∀ x,
        let row s := ∫ y, q s y t x (roughCurvedDifferenceForcing S (Bs s) (U s) (pull s) y)
        IntervalIntegrable row volume 0 t ∧ pull t x - v t x = ∫ s in 0..t, row s := by
  exact roughCurvedDifferenceGeneral_eq_duhamel S (adjointRepresentation S)
    (continuous_adjointRepresentation S) (adjointRepresentationDeriv S)
    (adjointRepresentation_exp S) hκ hκ' hT₁ hCK hA hBs hAct hv hw hq

end YangMillsGlobal.Proofs

end
