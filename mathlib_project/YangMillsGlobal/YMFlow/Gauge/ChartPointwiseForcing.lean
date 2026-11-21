module

public import YangMillsGlobal.YMFlow.Gauge.ChartCovariance
public import YangMillsGlobal.YMFlow.FlatHeat.TorusJet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Pointwise smooth dependence of exponential-chart forcing -/

public section

open Set
open scoped ContDiff

namespace YangMillsGlobal.YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- A background value and divergence together with the chart's value and spatial differential. -/
abbrev ChartJetPoint (𝔤 : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] :=
  (OneFormVal 𝔤 × 𝔤) × (𝔤 × ((Fin 2 → ℝ) →L[ℝ] 𝔤))

noncomputable local instance chartPointwiseDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance chartPointwiseDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- The exponential-chart nonlinear forcing on one point of the background and chart jets. -/
@[expose] noncomputable def gaugeExpChartPointwiseForce (z : ChartJetPoint 𝔤) : 𝔤 :=
  (S.gaugeExpRightLogDifferential z.2.1).inverse
      (∑ j, fderiv ℝ S.gaugeExpRightLogDifferential z.2.1
        (z.2.2 (Pi.single j 1)) (z.2.2 (Pi.single j 1))) -
    (S.gaugeExpRightLogDifferential z.2.1).inverse
      ((∑ j, fderiv ℝ S.gaugeExpAdjoint z.2.1 (z.2.2 (Pi.single j 1)) (z.1.1 j)) +
        S.gaugeExpAdjoint z.2.1 z.1.2)

theorem gaugeExpChartPointwiseForce_eq (J : torusC1Submodule 𝔤)
    (B : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    S.gaugeExpChartPointwiseForce ((B x, divFlat B x), (J.1.1 x, J.1.2 x)) =
      S.gaugeExpChartForcing J.1.1 B x := by
  simp only [gaugeExpChartPointwiseForce, gaugeExpChartForcing,
    torusPartial_eq_torusC1Submodule_snd]

theorem isOpen_gaugeExpChartPointwiseForce_domain :
    IsOpen {z : ChartJetPoint 𝔤 | (S.gaugeExpRightLogDifferential z.2.1).IsInvertible} :=
  (ContinuousLinearMap.isOpen_setOfPred_isInvertible (𝕜 := ℝ) (E := 𝔤)).preimage
    (S.contDiff_gaugeExpRightLogDifferential.continuous.comp (continuous_fst.comp continuous_snd))

theorem contDiffOn_gaugeExpChartPointwiseForce :
    ContDiffOn ℝ (⊤ : ℕ∞) S.gaugeExpChartPointwiseForce
      {z : ChartJetPoint 𝔤 | (S.gaugeExpRightLogDifferential z.2.1).IsInvertible} := by
  let X := ChartJetPoint 𝔤
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun z : X => z.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hp (j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : X => z.2.2 (Pi.single j 1)) := by
    let L : ((Fin 2 → ℝ) →L[ℝ] 𝔤) →L[ℝ] 𝔤 :=
      ContinuousLinearMap.apply ℝ 𝔤 (Pi.single j (1 : ℝ))
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun z : X => z.2.2) :=
      contDiff_snd.comp contDiff_snd
    exact L.contDiff.comp hd
  have hB (j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun z : X => z.1.1 j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp
      (contDiff_fst.comp contDiff_fst)
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun z : X => z.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hInv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : X => (S.gaugeExpRightLogDifferential z.2.1).inverse)
      {z : X | (S.gaugeExpRightLogDifferential z.2.1).IsInvertible} :=
    S.contDiffOn_gaugeExpRightLogDifferential_inverse.comp hu.contDiffOn (fun _ hz => hz)
  have hK₀ : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ S.gaugeExpRightLogDifferential) :=
    S.contDiff_gaugeExpRightLogDifferential.fderiv_right (by simp)
  have hE₀ : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ S.gaugeExpAdjoint) :=
    S.contDiff_gaugeExpAdjoint.fderiv_right (by simp)
  have hK := hK₀.comp hu
  have hE := hE₀.comp hu
  have hQ (j : Fin 2) := (hK.clm_apply (hp j)).clm_apply (hp j)
  have hA (j : Fin 2) := (hE.clm_apply (hp j)).clm_apply (hB j)
  have hDiv := (S.contDiff_gaugeExpAdjoint.comp hu).clm_apply hd
  unfold gaugeExpChartPointwiseForce
  simp only [Fin.sum_univ_two]
  exact (hInv.clm_apply ((hQ 0).add (hQ 1)).contDiffOn).sub
    (hInv.clm_apply (((hA 0).add (hA 1)).add hDiv).contDiffOn)

end YangMillsGlobal.YMHSetting
