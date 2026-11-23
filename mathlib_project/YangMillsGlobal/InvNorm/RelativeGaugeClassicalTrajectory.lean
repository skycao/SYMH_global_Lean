module

public import YangMillsGlobal.InvNorm.HolderGaugeOperations
public import YangMillsGlobal.InvNorm.RelativeGaugeChartInitial
public import YangMillsGlobal.InvNorm.RelativeGaugeMildTrajectory
public import YangMillsGlobal.InvNorm.RelativeGaugeReferenceDefect
public import YangMillsGlobal.YMFlow.Gauge.ChartCovariance
public import YangMillsGlobal.YMFlow.Gauge.ChartPointwiseForcing
public import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
public import YangMillsGlobal.YMFlow.RoughBackgroundMild
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Gauge.MatrixRepresentation
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.YMFlow.DeTurck.Translation
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.Gauge.ChartRestart
import YangMillsGlobal.YMFlow.Gauge.ExpChart
import YangMillsGlobal.YMFlow.RoughBackgroundRegularity
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The classical relative DeTurck gauge and its initial Hölder trace -/

public section

section

section

open Set
open scoped ContDiff Matrix.Norms.Elementwise

noncomputable local instance {n : ℕ} : TopologicalSpace (YangMillsGlobal.GaugeMatrixSpace n) :=
  let m : MetricSpace (YangMillsGlobal.GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

namespace YangMillsGlobal.YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- The adjoint action of a smooth gauge is smooth in lifted coordinates. -/
private theorem contDiff_matrixAdjointOperator_comp (g : Torus2 → S.G) (hg : IsSmoothGauge S g) :
    ContDiff ℝ (⊤ : ℕ∞) ((fun x => S.matrixAdjointOperator (g x)) ∘ torusProj) := by
  have hM : ContDiff ℝ (⊤ : ℕ∞) (gaugeMatrix S g ∘ torusProj) := hg
  have hN : ContDiff ℝ (⊤ : ℕ∞) (gaugeMatrix S g⁻¹ ∘ torusProj) := S.isSmoothGauge_inv hg
  let L : 𝔤 →L[ℝ] GaugeMatrixSpace n := S.ι.toContinuousLinearMap
  have hι : ContDiff ℝ (⊤ : ℕ∞)
      (fun _ : Fin 2 → ℝ => L) := contDiff_const
  have h := (S.matrixRightLieOperatorCLM.contDiff.comp hN).clm_comp
    (((gaugeMatrixMulCLM (n := n)).contDiff.comp hM).clm_comp hι)
  convert h using 1
  funext y
  exact S.matrixAdjointOperator_eq_clm (g (torusProj y))

/-- The right Maurer–Cartan coefficients of a smooth gauge have smooth lifts. -/
private theorem contDiff_gaugeRightMaurerCartan_comp (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (S.gaugeRightMaurerCartan g j ∘ torusProj) := by
  have hM : ContDiff ℝ (⊤ : ℕ∞) (gaugeMatrix S g ∘ torusProj) := hg
  have hN : ContDiff ℝ (⊤ : ℕ∞) (gaugeMatrix S g⁻¹ ∘ torusProj) := S.isSmoothGauge_inv hg
  have hD : ContDiff ℝ (⊤ : ℕ∞)
      (fun y => fderiv ℝ (gaugeMatrix S g ∘ torusProj) y (Pi.single j (1 : ℝ))) :=
    (hM.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hEq : S.gaugeRightMaurerCartan g j ∘ torusProj = fun y =>
      S.matrixRightLieOperatorCLM (gaugeMatrix S g⁻¹ (torusProj y))
        (fderiv ℝ (gaugeMatrix S g ∘ torusProj) y (Pi.single j (1 : ℝ))) := by
    funext y
    rw [Function.comp_apply, gaugeRightMaurerCartan, matrixRightLieOperatorCLM_apply,
      torusPartial_torusProj (hM.differentiable (by simp) y) j]
  rw [hEq]
  exact (S.matrixRightLieOperatorCLM.contDiff.comp hN).clm_apply hD

private theorem contDiff_torusPartial_gaugeRightMaurerCartan_comp (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) (j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (torusPartial j (S.gaugeRightMaurerCartan g j) ∘ torusProj) := by
  have hX := S.contDiff_gaugeRightMaurerCartan_comp g hg j
  have heq : torusPartial j (S.gaugeRightMaurerCartan g j) ∘ torusProj =
      fun y => fderiv ℝ (S.gaugeRightMaurerCartan g j ∘ torusProj) y (Pi.single j 1) :=
    funext fun y => torusPartial_torusProj (hX.differentiable (by simp) y) j
  rw [heq]
  exact (hX.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- The two background fields used by the relative exponential chart are
jointly smooth on the same time slab as the underlying connection. -/
private theorem contDiffOn_actualRelativePair
    (h : Torus2 → S.G) (hh : IsSmoothGauge S h) {U : ℝ → Torus2 → OneFormVal 𝔤}
    {I : Set ℝ}
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => U p.1 (torusProj p.2))
      (I ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) =>
        (S.matrixGaugeActionConn h (U p.1) (torusProj p.2),
          S.relativeReferenceDefect h (U p.1) (torusProj p.2)))
      (I ×ˢ univ) := by
  let slab := I ×ˢ (univ : Set (Fin 2 → ℝ))
  have hUj (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => U p.1 (torusProj p.2) j) slab :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hU
  have hP : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      S.matrixAdjointOperator (h (torusProj p.2))) :=
    (S.contDiff_matrixAdjointOperator_comp h hh).comp contDiff_snd
  have hAd (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      S.matrixAdjointOperator (h (torusProj p.2)) (U p.1 (torusProj p.2) j)) slab :=
    hP.contDiffOn.clm_apply (hUj j)
  have hX (j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      S.gaugeRightMaurerCartan h j (torusProj p.2)) :=
    (S.contDiff_gaugeRightMaurerCartan_comp h hh j).comp contDiff_snd
  have hdX (j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      torusPartial j (S.gaugeRightMaurerCartan h j) (torusProj p.2)) :=
    (S.contDiff_torusPartial_gaugeRightMaurerCartan_comp h hh j).comp contDiff_snd
  have hβ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      S.matrixGaugeActionConn h (U p.1) (torusProj p.2)) slab := by
    refine (contDiffOn_piLp (𝕜 := ℝ) 2).2 fun j => ?_
    refine ((hAd j).sub (hX j).contDiffOn).congr fun p _ => ?_
    rw [S.matrixGaugeActionConn_eq_sub]
    rfl
  have hδ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      S.relativeReferenceDefect h (U p.1) (torusProj p.2)) slab := by
    have hexpl : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => ∑ j : Fin 2,
        (S.bracket (S.gaugeRightMaurerCartan h j (torusProj p.2))
          (S.matrixAdjointOperator (h (torusProj p.2)) (U p.1 (torusProj p.2) j)) -
          torusPartial j (S.gaugeRightMaurerCartan h j) (torusProj p.2))) slab := by
      refine ContDiffOn.sum fun j _ => ?_
      exact ((S.bracket.toContinuousBilinearMap.contDiff.comp (hX j)).contDiffOn.clm_apply
        (hAd j)).sub (hdX j).contDiffOn
    refine hexpl.congr fun p hp => ?_
    exact S.relativeReferenceDefect_eq h hh (U p.1)
      ((contDiff_torus_slice hU hp.1).differentiable (by simp)) (torusProj p.2)
  exact hβ.prodMk hδ

end YangMillsGlobal.YMHSetting

end

section

open Set

namespace YangMillsGlobal

section Heat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem flatHeatC1_add_apply (s : ℝ) (J K : torusC1Submodule E) :
    flatHeatC1 s (J + K) = flatHeatC1 s J + flatHeatC1 s K := by
  apply torusC1ValueCLM_injective (E := E)
  rw [map_add]
  simp only [torusC1ValueCLM_apply, flatHeatC1_value]
  change flatHeatOperator s (J.1.1 + K.1.1) =
    flatHeatOperator s J.1.1 + flatHeatOperator s K.1.1
  exact (flatHeatOperator s).map_add _ _

private theorem flatHeatSmoothing_add_restart {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (z₀ : C(Torus2, E)) :
    flatHeatSmoothing E (a + s) z₀ = flatHeatC1 s (flatHeatSmoothing E a z₀) := by
  apply torusC1ValueCLM_injective (E := E)
  simp only [torusC1ValueCLM_apply, flatHeatC1_value,
    flatHeatSmoothing_value ha, flatHeatSmoothing_value (add_pos_of_pos_of_nonneg ha hs)]
  simp only [flatHeatOperator]
  rw [← flatHeatEvolution_add, Real.toNNReal_add_toNNReal hs ha.le, add_comm s a]

/-- Restart the same relative mild chart from a strictly positive time with
the unweighted forcing on the shifted window. -/
private theorem relativeChartMildJet_restart_shift {T b a ℓ : ℝ}
    (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    (z₀ : C(Torus2, E)) (f : C(Icc (0 : ℝ) T, C(Torus2, E)))
    (ha : 0 < a) (hℓ : 0 ≤ ℓ) (haℓ : a + ℓ ≤ T) :
    ∃ g : C(Icc (0 : ℝ) ℓ, C(Torus2, E)),
      (∀ s : Icc (0 : ℝ) ℓ, g s = roughHeatUnweight hT b f (a + s)) ∧
      ∀ s : Icc (0 : ℝ) ℓ, relativeChartMildJet z₀ hT b f (a + s) =
        flatHeatC1 s (relativeChartMildJet z₀ hT b f a) + roughFlatJetDuhamel hℓ 0 g s := by
  obtain ⟨g, hg, hshift⟩ := exists_roughFlatJetDuhamel_restart_shift hT hT₁ hb f ha hℓ haℓ
  refine ⟨g, hg, fun s => ?_⟩
  simp only [relativeChartMildJet, flatHeatSmoothing_add_restart ha s.2.1, hshift s,
    flatHeatC1_add_apply, add_assoc]

/-- The continuous split-weight chart path recovers a continuous unweighted
first-jet path on the whole strictly positive slab. -/
private theorem exists_continuous_positive_relativeChartMildJet {T c b : ℝ} (hT : 0 ≤ T)
    (z₀ : C(Torus2, E)) (f : C(Icc (0 : ℝ) T, C(Torus2, E)))
    (A : C(Icc (0 : ℝ) T, TorusJetFields E))
    (hA : ∀ t : Ioc (0 : ℝ) T,
      A ⟨t, t.2.1.le, t.2.2⟩ = roughJetSplitWeight c t (relativeChartMildJet z₀ hT b f t)) :
    ∃ J : C(Ioc (0 : ℝ) T, torusC1Submodule E),
      ∀ t : Ioc (0 : ℝ) T, J t = relativeChartMildJet z₀ hT b f t := by
  let i (t : Ioc (0 : ℝ) T) : Icc (0 : ℝ) T := ⟨t, t.2.1.le, t.2.2⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hAc : Continuous (fun t : Ioc (0 : ℝ) T => A (i t)) := A.continuous.comp hi
  have hw : Continuous (fun t : Ioc (0 : ℝ) T => (t : ℝ) ^ (-c)) :=
    continuous_subtype_val.rpow_const fun t => Or.inl t.2.1.ne'
  let V (t : Ioc (0 : ℝ) T) : TorusJetFields E := ((A (i t)).1, (t : ℝ) ^ (-c) • (A (i t)).2)
  have hVc : Continuous V := hAc.fst.prodMk (hw.smul hAc.snd)
  have hEq (t : Ioc (0 : ℝ) T) : V t = (relativeChartMildJet z₀ hT b f t).1 := by
    have he : A (i t) = roughJetSplitWeight c t (relativeChartMildJet z₀ hT b f t) := hA t
    unfold V
    rw [he]
    apply Prod.ext
    · rfl
    · change (t : ℝ) ^ (-c) • ((t : ℝ) ^ c • (relativeChartMildJet z₀ hT b f t).1.2) = _
      rw [smul_smul, ← Real.rpow_add t.2.1, neg_add_cancel, Real.rpow_zero, one_smul]
  have hmem (t : Ioc (0 : ℝ) T) : V t ∈ torusC1Submodule E := by
    rw [hEq t]
    exact (relativeChartMildJet z₀ hT b f t).2
  refine ⟨⟨fun t => ⟨V t, hmem t⟩, hVc.subtype_mk hmem⟩, fun t => ?_⟩
  exact Subtype.ext (hEq t)

end Heat

namespace YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- The actual relative chart satisfies the positive-window mild predicate
used in the existing chart bootstrap. -/
private theorem isPositiveJetMild_relativeChartMildJet {T b : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    (href : Torus2 → S.G) (z₀ : C(Torus2, 𝔤)) (U : ℝ → C(Torus2, OneFormVal 𝔤))
    (f : C(Icc (0 : ℝ) T, C(Torus2, 𝔤))) (J : C(Ioc (0 : ℝ) T, torusC1Submodule 𝔤))
    (hJ : ∀ t : Ioc (0 : ℝ) T, J t = relativeChartMildJet z₀ hT b f t)
    (hForce : ∀ (t : Ioc (0 : ℝ) T) x,
      (S.gaugeExpRightLogDifferential ((J t).1.1 x)).IsInvertible ∧
      f ⟨t, t.2.1.le, t.2.2⟩ x = (t : ℝ) ^ b • S.gaugeExpChartPointwiseForce
        ((S.matrixGaugeActionConn href (U t) x, S.relativeReferenceDefect href (U t) x),
          ((J t).1.1 x, (J t).1.2 x))) :
    IsPositiveJetMild S.gaugeExpChartPointwiseForce
      {z : ChartJetPoint 𝔤 | (S.gaugeExpRightLogDifferential z.2.1).IsInvertible}
      (fun t x => (S.matrixGaugeActionConn href (U t) x, S.relativeReferenceDefect href (U t) x)) J := by
  refine ⟨fun t x => (hForce t x).1, ?_⟩
  intro a ℓ ha hℓ hℓ₁ haℓ
  obtain ⟨g, hg, hshift⟩ := relativeChartMildJet_restart_shift hT hT₁ hb z₀ f ha hℓ haℓ
  refine ⟨g, ?_, ?_⟩
  · intro s x
    let t := positiveSlabShift ha haℓ s
    have ht : a + (s : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.2.1.le, t.2.2⟩
    rw [hg s, roughHeatUnweight, IccExtend_of_mem hT f ht, ContinuousMap.smul_apply]
    change (t : ℝ) ^ (-b) • f ⟨t, t.2.1.le, t.2.2⟩ x = _
    rw [(hForce t x).2, smul_smul, ← Real.rpow_add t.2.1, neg_add_cancel, Real.rpow_zero, one_smul]
  · intro s
    rw [hJ, hJ]
    change relativeChartMildJet z₀ hT b f (a + s) =
      flatHeatC1 s (relativeChartMildJet z₀ hT b f (a + 0)) + roughFlatJetDuhamel hℓ 0 g s
    simpa only [add_zero] using hshift s

end YMHSetting

end YangMillsGlobal

end

section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal.YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- The actual relative positive-window mild jet gains spatial smoothness and
obeys the chart heat equation, including the derivative from within the slab
at the terminal endpoint. -/
theorem relativeChartPositiveJet_spatial_smooth_and_heat
    {T : ℝ} (hT₁ : T ≤ 1) (href : Torus2 → S.G) (hhref : IsSmoothGauge S href)
    {U : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => U p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (J : C(Ioc (0 : ℝ) T, torusC1Submodule 𝔤))
    (hM : IsPositiveJetMild S.gaugeExpChartPointwiseForce
      {z : ChartJetPoint 𝔤 | (S.gaugeExpRightLogDifferential z.2.1).IsInvertible}
      (fun t x => (S.matrixGaugeActionConn href (U t) x, S.relativeReferenceDefect href (U t) x)) J)
    (u : ℝ → Torus2 → 𝔤) (hu : ∀ t : Ioc (0 : ℝ) T, (J t).1.1 = u t) :
    (∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ (⊤ : ℕ∞) (u t ∘ torusProj)) ∧
    ∀ (t : Ioc (0 : ℝ) T) (x : Torus2),
      HasDerivWithinAt (fun s => u s x)
        (flatLap (u t) x + S.gaugeExpChartPointwiseForce
          ((S.matrixGaugeActionConn href (U t) x, S.relativeReferenceDefect href (U t) x),
            (u t x, (J t).1.2 x))) (Ioc 0 T) t := by
  let bg (t : Ioc (0 : ℝ) T) (x : Torus2) :=
    (S.matrixGaugeActionConn href (U t) x, S.relativeReferenceDefect href (U t) x)
  let U₀ : Set (ChartJetPoint 𝔤) :=
    {z | (S.gaugeExpRightLogDifferential z.2.1).IsInvertible}
  have hDom : IsOpen U₀ := S.isOpen_gaugeExpChartPointwiseForce_domain
  have hΨ : ContDiffOn ℝ (⊤ : ℕ∞) S.gaugeExpChartPointwiseForce U₀ :=
    S.contDiffOn_gaugeExpChartPointwiseForce
  have hbg (k : ℕ) : HasTorusJetPaths k bg :=
    hasTorusJetPaths_of_contDiffOn_Ioc k
      (f := fun t x => (S.matrixGaugeActionConn href (U t) x, S.relativeReferenceDefect href (U t) x))
      (S.contDiffOn_actualRelativePair href hhref hU)
  have hReg (k : ℕ) : HasTorusJetPaths k (fun t x => (J t).1.1 x) := by
    cases k with
    | zero => exact hasTorusJetPaths_zero_iff.mpr ⟨J, fun _ _ => rfl⟩
    | succ k => exact IsPositiveJetMild.hasTorusJetPaths k hDom hΨ bg J (hbg k) hM
  refine ⟨?_, ?_⟩
  · intro t ht
    have hs := contDiff_infty_of_forall_hasTorusJetPaths hReg (⟨t, ht⟩ : Ioc 0 T)
    change ContDiff ℝ (⊤ : ℕ∞) ((J (⟨t, ht⟩ : Ioc 0 T)).1.1 ∘ torusProj) at hs
    rw [hu] at hs
    exact hs
  · intro t x
    obtain ⟨B, hB⟩ := hasTorusJetPaths_zero_iff.mp (hbg 0)
    have hBg : (fun s y => (B s).1.1 y) = bg := funext fun s => funext fun y => hB s y
    have hM' : IsPositiveJetMild S.gaugeExpChartPointwiseForce U₀ (fun s y => (B s).1.1 y) J := by
      rw [hBg]
      exact hM
    obtain ⟨W, hW⟩ := IsPositiveJetMild.exists_firstJetPartials hDom
      (hΨ.of_le (by simp)) B J hM'
    let a := (t : ℝ) / 2
    have ha : 0 < a := half_pos t.2.1
    have hat : a < (t : ℝ) := half_lt_self t.2.1
    have haT : a ≤ T := hat.le.trans t.2.2
    have hlen : T - a ≤ 1 := by linarith
    let e (s : Icc a T) : Ioc (0 : ℝ) T := ⟨s, ha.trans_le s.2.1, s.2.2⟩
    let τ : Icc a T := ⟨t, hat.le, t.2.2⟩
    have het : e τ = t := Subtype.ext rfl
    obtain ⟨F, hF, hDeriv⟩ := hM.exists_window_derivative W hW ha haT le_rfl hlen
    have hRaw := hDeriv τ
    change HasDerivWithinAt (fun s : ℝ => (J (e (projIcc a T haT s))).1.1)
      ((∑ j, torusFirstJetPartialCLM j (W j (e τ))) + F τ) (Icc a T) t at hRaw
    have hEval := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hRaw
    change HasDerivWithinAt (fun s : ℝ => (J (e (projIcc a T haT s))).1.1 x)
      (((∑ j, torusFirstJetPartialCLM j (W j (e τ))) + F τ) x) (Icc a T) t at hEval
    have hEq (s : ℝ) (hs : s ∈ Icc a T) : (J (e (projIcc a T haT s))).1.1 x = u s x := by
      rw [projIcc_of_mem haT hs]
      exact congrFun (hu (e ⟨s, hs⟩)) x
    have hEval' := hEval.congr (fun s hs => (hEq s hs).symm) ((hEq t τ.2).symm)
    have hLap : (∑ j, torusFirstJetPartialCLM j (W j (e τ))) x = flatLap (u t) x := by
      simp only [ContinuousMap.sum_apply, flatLap]
      apply Finset.sum_congr rfl
      intro j _
      rw [torusFirstJetPartialCLM_apply, hW j (e τ)]
      have hPart : (torusFirstJetPartialCLM j (J (e τ)) : Torus2 → 𝔤) =
          torusPartial j (u t) := by
        funext y
        rw [torusFirstJetPartialCLM_apply, het, hu t]
      rw [hPart]
    have hForce := hF τ x
    change F τ x = S.gaugeExpChartPointwiseForce
      (bg (e τ) x, (J (e τ)).1.1 x, (J (e τ)).1.2 x) at hForce
    rw [het, hu t] at hForce
    rw [ContinuousMap.add_apply, hLap, hForce] at hEval'
    have hn : Icc a T ∈ 𝓝[Ioc (0 : ℝ) T] (t : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat)]
        with s hs hs' using (show s ∈ Icc a T from ⟨hs'.le, hs.2⟩)
    exact hEval'.mono_of_mem_nhdsWithin hn

end YangMillsGlobal.YMHSetting

end

end

section

section

open Filter Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem relativeTrace_holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {C β : ℝ≥0} {f : X → Y}
    (h : ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ (β : ℝ)) : HolderWith C β f := by
  intro x y
  have h' := ENNReal.ofReal_le_ofReal (h x y)
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg] at h'
  rwa [edist_dist, edist_dist]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interpolation: a bounded Lipschitz torus field has Hölder norm at most
`M + (2M)^(1-α) L^α`. -/
private theorem holderNormLtOne_le_of_lipschitzWith_of_norm_le {α M : ℝ} (hα : 0 < α ∧ α < 1)
    {L : ℝ≥0} {f : Torus2 → E} (hM : ∀ x, ‖f x‖ ≤ M) (hL : LipschitzWith L f) :
    holderNormLtOne α f ≤ ENNReal.ofReal (M + (2 * M) ^ (1 - α) * (L : ℝ) ^ α) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h2M : 0 ≤ 2 * M := mul_nonneg zero_le_two hM0
  have hα' : ((Real.toNNReal α : ℝ≥0) : ℝ) = α := Real.coe_toNNReal α hα.1.le
  set C : ℝ := (2 * M) ^ (1 - α) * (L : ℝ) ^ α with hCdef
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg h2M _) (Real.rpow_nonneg L.coe_nonneg _)
  have hDist (x y : Torus2) :
      dist (f x) (f y) ≤ C.toNNReal * dist x y ^ ((Real.toNNReal α : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal C hC, hα']
    have hd0 : 0 ≤ dist (f x) (f y) := dist_nonneg
    have hd₁ : dist (f x) (f y) ≤ 2 * M :=
      (dist_le_norm_add_norm _ _).trans (by linarith [hM x, hM y])
    have hd₂ : dist (f x) (f y) ≤ L * dist x y := hL.dist_le_mul x y
    calc dist (f x) (f y) = dist (f x) (f y) ^ (1 - α) * dist (f x) (f y) ^ α := by
          rw [← Real.rpow_add' hd0 (by rw [sub_add_cancel]; exact one_ne_zero),
            sub_add_cancel, Real.rpow_one]
      _ ≤ (2 * M) ^ (1 - α) * (L * dist x y) ^ α :=
          mul_le_mul (Real.rpow_le_rpow hd0 hd₁ (sub_pos.mpr hα.2).le)
            (Real.rpow_le_rpow hd0 hd₂ hα.1.le) (Real.rpow_nonneg hd0 _)
            (Real.rpow_nonneg h2M _)
      _ = C * dist x y ^ α := by
          rw [Real.mul_rpow L.coe_nonneg dist_nonneg, hCdef]; ring
  have hH : HolderWith C.toNNReal (Real.toNNReal α) f := relativeTrace_holderWith_of_dist_le hDist
  simp only [holderNormLtOne, ite_eq_left hα]
  rw [ENNReal.ofReal_add hM0 hC]
  refine add_le_add (iSup_le fun x => ?_) (hH.eHolderNorm_le.trans_eq rfl)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hM x)

/-- The C¹ specialisation, with the full jet norm as Lipschitz constant. -/
private theorem holderNormLtOne_torusC1Value_le {α : ℝ} (hα : 0 < α ∧ α < 1)
    (z : torusC1Submodule E) :
    holderNormLtOne α (⇑z.1.1) ≤
      ENNReal.ofReal (‖z.1.1‖ + (2 * ‖z.1.1‖) ^ (1 - α) * (‖z‖₊ : ℝ) ^ α) := by
  have hL : LipschitzWith ‖z‖₊ (torusC1ValueCLM z) := lipschitzWith_torusC1Value z
  rw [torusC1ValueCLM_apply] at hL
  exact holderNormLtOne_le_of_lipschitzWith_of_norm_le hα
    (fun x => z.1.1.norm_coe_le_norm x) hL

variable [CompleteSpace E]

/-- Translation estimate: heat evolution keeps every Hölder bound. -/
private theorem holderWith_flatHeatOperator (t : ℝ) {C β : ℝ≥0} {f : C(Torus2, E)}
    (hf : HolderWith C β f) : HolderWith C β (flatHeatOperator t f) := by
  let H : C(Torus2, E) →L[ℝ] C(Torus2, E) := flatHeatOperator t
  have hH : ‖H‖ ≤ 1 := norm_flatHeatOperator_le_one t
  change HolderWith C β (⇑(H f))
  refine relativeTrace_holderWith_of_dist_le fun x y => ?_
  have hxy : y + (x - y) = x := by abel
  let d : C(Torus2, E) := torusTranslate (x - y) f - f
  have hTrans (z : Torus2) : ‖d z‖ ≤ (C : ℝ) * dist x y ^ (β : ℝ) := by
    dsimp only [d]
    rw [ContinuousMap.sub_apply, torusTranslate_apply, ← dist_eq_norm]
    have hd : dist (z + (x - y)) z = dist x y := by
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left]
    simpa only [hd] using hf.dist_le (z + (x - y)) z
  have hBound : ‖d‖ ≤ (C : ℝ) * dist x y ^ (β : ℝ) :=
    (ContinuousMap.norm_le _ (mul_nonneg C.coe_nonneg (Real.rpow_nonneg dist_nonneg _))).2 hTrans
  have hComm : torusTranslate (x - y) (H f) = H (torusTranslate (x - y) f) :=
    torusTranslate_flatHeat (x - y) t f
  have hEq : H f x - H f y = H d y := by
    dsimp only [d]
    rw [map_sub, ContinuousMap.sub_apply, ← hComm, torusTranslate_apply, hxy]
  rw [dist_eq_norm, hEq]
  calc ‖H d y‖ ≤ ‖H d‖ := ContinuousMap.norm_coe_le_norm _ y
    _ ≤ ‖d‖ := (H.le_opNorm d).trans (mul_le_of_le_one_left (norm_nonneg _) hH)
    _ ≤ _ := hBound

private theorem eHolderNorm_flatHeatOperator_le (t : ℝ) (β : ℝ≥0) (f : C(Torus2, E)) :
    eHolderNorm β (flatHeatOperator t f) ≤ eHolderNorm β f := by
  by_cases hf : eHolderNorm β (⇑f) = ⊤
  · rw [hf]; exact le_top
  · have hH : MemHolder β f := eHolderNorm_ne_top.mp hf
    rw [← hH.coe_nnHolderNorm_eq_eHolderNorm]
    exact (holderWith_flatHeatOperator t hH.holderWith).eHolderNorm_le

private theorem holderNormLtOne_flatHeatOperator_le {α : ℝ} (hα : 0 < α ∧ α < 1) (t : ℝ)
    (f : C(Torus2, E)) :
    holderNormLtOne α (flatHeatOperator t f) ≤ holderNormLtOne α f := by
  simp only [holderNormLtOne, ite_eq_left hα]
  refine add_le_add ?_ (eHolderNorm_flatHeatOperator_le t _ f)
  by_cases hS : (⨆ x : Torus2, ‖f x‖ₑ) = ⊤
  · rw [hS]; exact le_top
  · refine iSup_le fun x => ?_
    have hfx (y : Torus2) : ‖f y‖ ≤ (⨆ z : Torus2, ‖f z‖ₑ).toReal := by
      have h := le_iSup (fun z : Torus2 => ‖f z‖ₑ) y
      rw [← ofReal_norm] at h
      exact (ENNReal.ofReal_le_iff_le_toReal hS).mp h
    have hNorm : ‖f‖ ≤ (⨆ z : Torus2, ‖f z‖ₑ).toReal :=
      (ContinuousMap.norm_le _ ENNReal.toReal_nonneg).2 hfx
    let H : C(Torus2, E) →L[ℝ] C(Torus2, E) := flatHeatOperator t
    have hH : ‖H‖ ≤ 1 := norm_flatHeatOperator_le_one t
    have hx : ‖H f x‖ ≤ (⨆ z : Torus2, ‖f z‖ₑ).toReal := by
      calc
        _ ≤ ‖H f‖ := (H f).norm_coe_le_norm x
        _ ≤ ‖H‖ * ‖f‖ := H.le_opNorm f
        _ ≤ ‖f‖ := mul_le_of_le_one_left (norm_nonneg f) hH
        _ ≤ _ := hNorm
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hS]
    exact ENNReal.ofReal_le_ofReal hx

private theorem tendsto_holderNormLtOne_flatHeatOperator_sub_of_contDiff {α : ℝ}
    (hα : 0 < α ∧ α < 1) (g : C(Torus2, E)) (hg : ContDiff ℝ 1 (g ∘ torusProj)) :
    Tendsto (fun t : ℝ => holderNormLtOne α (⇑(flatHeatOperator t g) - ⇑g))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contDiff_torusProj hg
  have hHK (t : ℝ) : LipschitzWith K (flatHeatOperator t g) :=
    holderWith_one.1 (holderWith_flatHeatOperator t (holderWith_one.2 hK))
  have hSup : Tendsto (fun t : ℝ => ‖flatHeatOperator t g - g‖) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => flatHeatOperator t g) :=
      (continuous_flatHeatEvolution g).comp continuous_real_toNNReal
    have h : Tendsto (fun t : ℝ => flatHeatOperator t g) (𝓝 0) (𝓝 g) := by
      simpa only [flatHeatOperator_zero, ContinuousLinearMap.id_apply] using hcont.tendsto 0
    exact (tendsto_iff_norm_sub_tendsto_zero.mp h).mono_left nhdsWithin_le_nhds
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  let Φ : ℝ → ℝ := fun m => m + (2 * m) ^ (1 - α) * ((K + K : ℝ≥0) : ℝ) ^ α
  have hΦ : Tendsto (fun t : ℝ => Φ ‖flatHeatOperator t g - g‖) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous Φ :=
      continuous_id.add (((continuous_const.mul continuous_id).rpow_const
        fun _ => Or.inr h1α.le).mul continuous_const)
    have h0 : Φ 0 = 0 := by
      simp only [Φ, mul_zero, Real.zero_rpow h1α.ne', zero_mul, add_zero]
    simpa only [Function.comp_def, h0] using (hc.tendsto 0).comp hSup
  have hBound (t : ℝ) :
      holderNormLtOne α (⇑(flatHeatOperator t g) - ⇑g) ≤
        ENNReal.ofReal (Φ ‖flatHeatOperator t g - g‖) :=
    holderNormLtOne_le_of_lipschitzWith_of_norm_le (f := ⇑(flatHeatOperator t g) - ⇑g) hα
      (fun x => by rw [← ContinuousMap.coe_sub]; exact ContinuousMap.norm_coe_le_norm _ x)
      ((hHK t).sub hK)
  have hUp : Tendsto (fun t : ℝ => ENNReal.ofReal (Φ ‖flatHeatOperator t g - g‖))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hΦ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall hBound)

/-- Seed convergence: the heat evolution of a little-Hölder datum returns to it in
the Hölder norm. -/
private theorem tendsto_holderNormLtOne_flatHeatOperator_sub_of_littleHolder {α : ℝ}
    (hα : 0 < α ∧ α < 1) (z₀ : C(Torus2, E))
    (hz₀ : (z₀ : Torus2 → E) ∈ littleHolderSpaceLtOne α) :
    Tendsto (fun t : ℝ => holderNormLtOne α (⇑(flatHeatOperator t z₀) - ⇑z₀))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨-, fseq, hsmooth, hlim⟩ := hz₀
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε₄ : 0 < ε / 2 / 2 := ENNReal.half_pos hε₂.ne'
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.mp hlim _ hε₄).exists
  let g : C(Torus2, E) :=
    ⟨fseq k, torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hsmooth k).continuous⟩
  have hg₁ : ContDiff ℝ 1 (g ∘ torusProj) := (hsmooth k).of_le (by simp)
  have hk' : holderNormLtOne α (⇑(z₀ - g)) ≤ ε / 2 / 2 := by
    rw [ContinuousMap.coe_sub]; exact hk
  filter_upwards [ENNReal.tendsto_nhds_zero.mp
    (tendsto_holderNormLtOne_flatHeatOperator_sub_of_contDiff hα g hg₁) _ hε₂] with t ht
  have hSplit : ⇑(flatHeatOperator t z₀) - ⇑z₀ =
      (⇑(flatHeatOperator t (z₀ - g)) + -⇑(z₀ - g)) + (⇑(flatHeatOperator t g) - ⇑g) := by
    simp only [map_sub, ContinuousMap.coe_sub]
    abel
  rw [hSplit]
  calc _ ≤ (holderNormLtOne α (⇑(flatHeatOperator t (z₀ - g))) +
          holderNormLtOne α (-⇑(z₀ - g))) +
          holderNormLtOne α (⇑(flatHeatOperator t g) - ⇑g) :=
        (holderNormLtOne_add_le hα _ _).trans (add_le_add (holderNormLtOne_add_le hα _ _) le_rfl)
    _ ≤ (ε / 2 / 2 + ε / 2 / 2) + ε / 2 := by
        rw [holderNormLtOne_neg hα]
        exact add_le_add (add_le_add
          ((holderNormLtOne_flatHeatOperator_le hα t _).trans hk') hk') ht
    _ = ε := by rw [ENNReal.add_halves, ENNReal.add_halves]

/-- The same, in the `flatHeatSmoothing` form the relative chart uses. -/
private theorem tendsto_holderNormLtOne_flatHeatSmoothing_sub_initialLog {κ : ℝ}
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (z₀ : C(Torus2, E))
    (hz₀ : (z₀ : Torus2 → E) ∈ littleHolderSpaceLtOne (1 - κ)) :
    Tendsto (fun t : ℝ => holderNormLtOne (1 - κ) (⇑(flatHeatSmoothing E t z₀).1.1 - ⇑z₀))
      (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_holderNormLtOne_flatHeatOperator_sub_of_littleHolder
    ⟨by linarith, by linarith⟩ z₀ hz₀).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [flatHeatSmoothing_value ht]

end YangMillsGlobal

end

section

namespace YangMillsGlobal

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance duhamelJetSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1
noncomputable local instance duhamelDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
noncomputable local instance duhamelDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)
noncomputable local instance duhamelDerivativeGroup :
    NormedAddCommGroup C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance
noncomputable local instance duhamelDerivativeSpace :
    NormedSpace ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance
local instance duhamelDerivativeNormSMul :
    NormSMulClass ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) :=
  @NormedSpace.toNormSMulClass ℝ (C(Torus2, (Fin 2 → ℝ) →L[ℝ] E)) _ _ duhamelDerivativeSpace
noncomputable local instance duhamelJetFieldsGroup :
    NormedAddCommGroup (TorusJetFields E) := inferInstance
noncomputable local instance duhamelJetFieldsSpace :
    NormedSpace ℝ (TorusJetFields E) := inferInstance
noncomputable local instance duhamelValueSpace : NormedSpace ℝ C(Torus2, E) := inferInstance
noncomputable local instance duhamelInputSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, C(Torus2, E)) := inferInstance
noncomputable local instance duhamelOutputGroup (T : ℝ) :
    NormedAddCommGroup C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance
noncomputable local instance duhamelOutputSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance

/-- The Duhamel jet up to time `t` depends on the forcing on that interval. -/
private theorem roughFlatJetDuhamel_restrict {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (f : C(Icc (0 : ℝ) T, C(Torus2, E))) :
    roughFlatJetDuhamel ht b
        (f.comp ⟨Set.inclusion (Icc_subset_Icc_right htT), continuous_inclusion _⟩) t =
      roughFlatJetDuhamel hT b f t := by
  unfold roughFlatJetDuhamel
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  rw [IccExtend_of_mem ht _ hs, IccExtend_of_mem hT f ⟨hs.1, hs.2.trans htT⟩]
  rfl

/-- The value and first derivative of the same Duhamel jet have their
individual positive-time powers. -/
private theorem exists_norm_roughFlatJetDuhamel_pointwise_le {b : ℝ} (hb : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T t : ℝ} (hT : 0 ≤ T), 0 < t → t ≤ T → T ≤ 1 →
      ∀ f : C(Icc (0 : ℝ) T, C(Torus2, E)),
        ‖(roughFlatJetDuhamel hT b f t).1.1‖ ≤ C * ‖f‖ * t ^ (1 - b) ∧
        ‖(roughFlatJetDuhamel hT b f t).1.2‖ ≤ C * ‖f‖ * t ^ (1 / 2 - b) := by
  obtain ⟨C, hC, hQ⟩ := exists_roughFlatJetDuhamelCLM (E := E) 0 b le_rfl hb
  refine ⟨C, hC, fun {T t} hT ht htT hT₁ f => ?_⟩
  let g := f.comp ⟨Set.inclusion (Icc_subset_Icc_right htT), continuous_inclusion _⟩
  have hg : ‖g‖ ≤ ‖f‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s => f.norm_coe_le_norm _
  obtain ⟨Q, hQb, hQeval⟩ := hQ ht.le (htT.trans hT₁)
  let τ : Icc (0 : ℝ) t := ⟨t, ht.le, le_rfl⟩
  have hQevalB : ‖Q g τ‖ ≤ C * t ^ (1 - b) * ‖f‖ := by
    have hc : 0 ≤ C * t ^ (1 - b) := by positivity
    have hQb' : ‖Q‖ ≤ C * t ^ (1 - b) := by simpa only [add_zero] using hQb
    exact ((Q g).norm_coe_le_norm τ).trans ((Q.le_opNorm g).trans
      (mul_le_mul hQb' hg (norm_nonneg _) hc))
  rw [hQeval] at hQevalB
  change ‖roughJetWeight 0 t (roughFlatJetDuhamel ht.le b g t)‖ ≤ _ at hQevalB
  rw [show roughFlatJetDuhamel ht.le b g t = roughFlatJetDuhamel hT b f t from
    roughFlatJetDuhamel_restrict hT ht.le htT b f] at hQevalB
  let z := roughFlatJetDuhamel hT b f t
  have hvalue : ‖z.1.1‖ ≤ C * t ^ (1 - b) * ‖f‖ := by
    have hleft : ‖(roughJetWeight 0 t z).1‖ ≤ ‖roughJetWeight 0 t z‖ := le_max_left _ _
    simpa only [roughJetWeight, Real.rpow_zero, one_smul] using hleft.trans hQevalB
  have hgradient : t ^ (1 / 2 : ℝ) * ‖z.1.2‖ ≤ C * t ^ (1 - b) * ‖f‖ := by
    have hright : ‖(roughJetWeight 0 t z).2‖ ≤ ‖roughJetWeight 0 t z‖ := le_max_right _ _
    simpa only [roughJetWeight, zero_add, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] using hright.trans hQevalB
  refine ⟨hvalue.trans_eq (by ring), ?_⟩
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos ht (1 / 2 : ℝ))).mp
  calc
    _ ≤ C * t ^ (1 - b) * ‖f‖ := hgradient
    _ = t ^ (1 / 2 : ℝ) * (C * ‖f‖ * t ^ (1 / 2 - b)) := by
      have hpow : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 - b) = t ^ (1 - b) := by
        rw [← Real.rpow_add ht]
        congr 1
        ring
      rw [← hpow]
      ring

end YangMillsGlobal

end

section

namespace YangMillsGlobal

open Set Filter
open scoped Topology ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem relativeDuhamel_rpow_scaling {A t κ b : ℝ} (hA : 0 ≤ A) (ht : 0 < t) :
    (2 * (A * t ^ (1 - b))) ^ κ * (A * t ^ (1 / 2 - b)) ^ (1 - κ) =
      2 ^ κ * (A * t ^ ((1 + κ) / 2 - b)) := by
  have e1 : (t ^ (1 - b)) ^ κ = t ^ ((1 - b) * κ) := (Real.rpow_mul ht.le _ _).symm
  have e2 : (t ^ (1 / 2 - b)) ^ (1 - κ) = t ^ ((1 / 2 - b) * (1 - κ)) :=
    (Real.rpow_mul ht.le _ _).symm
  have eA : A ^ κ * A ^ (1 - κ) = A := by
    have h1 : κ + (1 - κ) = 1 := by ring
    rw [← Real.rpow_add' hA (by rw [h1]; exact one_ne_zero), h1, Real.rpow_one]
  have eT : t ^ ((1 - b) * κ) * t ^ ((1 / 2 - b) * (1 - κ)) = t ^ ((1 + κ) / 2 - b) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hp1 : 0 ≤ t ^ (1 - b) := Real.rpow_nonneg ht.le _
  have hp2 : 0 ≤ t ^ (1 / 2 - b) := Real.rpow_nonneg ht.le _
  rw [Real.mul_rpow zero_le_two (mul_nonneg hA hp1), Real.mul_rpow hA hp1,
    Real.mul_rpow hA hp2, e1, e2]
  calc 2 ^ κ * (A ^ κ * t ^ ((1 - b) * κ)) * (A ^ (1 - κ) * t ^ ((1 / 2 - b) * (1 - κ)))
      = 2 ^ κ * ((A ^ κ * A ^ (1 - κ)) *
          (t ^ ((1 - b) * κ) * t ^ ((1 / 2 - b) * (1 - κ)))) := by ring
    _ = _ := by rw [eA, eT]

/-- A value and a Lipschitz bound with the Duhamel time powers imply the Hölder trace. -/
private theorem tendsto_holderNormLtOne_of_rpow_bounds     {κ b A T : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hb : b < (1 + κ) / 2) (hA : 0 ≤ A)
    (u : ℝ → Torus2 → E)
    (hV : ∀ t ∈ Set.Ioc 0 T, ∀ x, ‖u t x‖ ≤ A * t ^ (1 - b))
    (hL : ∀ t ∈ Set.Ioc 0 T, ∃ L : ℝ≥0, LipschitzWith L (u t) ∧
      ((L : ℝ≥0) : ℝ) ≤ A * t ^ (1 / 2 - b)) :
    Filter.Tendsto (fun t : ℝ => holderNormLtOne (1 - κ) (u t))
      (𝓝[Set.Ioc 0 T] 0) (𝓝 0) := by
  have hα : 0 < 1 - κ ∧ 1 - κ < 1 := ⟨by linarith, by linarith⟩
  have hp1 : 0 < 1 - b := by linarith
  have hp2 : 0 < (1 + κ) / 2 - b := by linarith
  set Ψ : ℝ → ℝ := fun t => A * t ^ (1 - b) + 2 ^ κ * (A * t ^ ((1 + κ) / 2 - b)) with hΨ
  have hBound : ∀ t ∈ Set.Ioc 0 T, holderNormLtOne (1 - κ) (u t) ≤ ENNReal.ofReal (Ψ t) := by
    intro t ht
    obtain ⟨L, hLip, hLle⟩ := hL t ht
    have h := holderNormLtOne_le_of_lipschitzWith_of_norm_le hα (hV t ht) hLip
    rw [sub_sub_cancel] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hM : 0 ≤ A * t ^ (1 - b) := mul_nonneg hA (Real.rpow_nonneg ht.1.le _)
    have hmono : (2 * (A * t ^ (1 - b))) ^ κ * ((L : ℝ≥0) : ℝ) ^ (1 - κ) ≤
        (2 * (A * t ^ (1 - b))) ^ κ * (A * t ^ (1 / 2 - b)) ^ (1 - κ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow L.coe_nonneg hLle (by linarith))
        (Real.rpow_nonneg (by positivity) _)
    rw [relativeDuhamel_rpow_scaling hA ht.1] at hmono
    simpa only [hΨ] using add_le_add (le_rfl : A * t ^ (1 - b) ≤ _) hmono
  have hpow {p : ℝ} (hp : 0 < p) : Filter.Tendsto (fun t : ℝ => t ^ p) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      (Real.continuous_rpow_const hp.le).tendsto (0 : ℝ)
  have hΨ0 : Filter.Tendsto Ψ (𝓝[Set.Ioc 0 T] 0) (𝓝 0) := by
    have := ((hpow hp1).const_mul A).add (((hpow hp2).const_mul A).const_mul (2 ^ κ))
    simpa only [mul_zero, add_zero] using this.mono_left nhdsWithin_le_nhds
  have hUp : Filter.Tendsto (fun t => ENNReal.ofReal (Ψ t)) (𝓝[Set.Ioc 0 T] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hΨ0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
    (Filter.Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using hBound t ht

end YangMillsGlobal

end

section

namespace YangMillsGlobal

open Filter Set
open scoped Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The Duhamel correction of a mild relative chart tends to zero in the
same Hölder norm as the initial logarithm. -/
private theorem tendsto_holderNormLtOne_roughFlatJetDuhamel_value
    {κ b T : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hb : b < (1 + κ) / 2)
    (hT : 0 ≤ T) (hT₁ : T ≤ 1) (f : C(Icc (0 : ℝ) T, C(Torus2, E))) :
    Tendsto (fun t : ℝ => holderNormLtOne (1 - κ)
      (⇑(roughFlatJetDuhamel hT b f t).1.1)) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
  have hb₁ : b < 1 := by linarith
  obtain ⟨C, hC, hBounds⟩ := exists_norm_roughFlatJetDuhamel_pointwise_le (E := E) hb₁
  let A := C * ‖f‖
  have hA : 0 ≤ A := mul_nonneg hC (norm_nonneg _)
  let J (t : ℝ) := roughFlatJetDuhamel hT b f t
  let v (t : ℝ) : Torus2 → E := (J t).1.1
  refine tendsto_holderNormLtOne_of_rpow_bounds hκ₀ hκ₁ hb hA v ?_ ?_
  · intro t ht x
    have hV := (hBounds hT ht.1 ht.2 hT₁ f).1
    exact ((J t).1.1.norm_coe_le_norm x).trans hV
  · intro t ht
    obtain ⟨hV, hD⟩ := hBounds hT ht.1 ht.2 hT₁ f
    have hpow : t ^ (1 - b) ≤ t ^ (1 / 2 - b) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT₁) (by linarith)
    refine ⟨‖J t‖₊, ?_, ?_⟩
    · have h := lipschitzWith_torusC1Value (J t)
      rw [torusC1ValueCLM_apply] at h
      exact h
    · change max ‖(J t).1.1‖ ‖(J t).1.2‖ ≤ A * t ^ (1 / 2 - b)
      exact max_le (hV.trans (mul_le_mul_of_nonneg_left hpow hA)) hD

/-- The exact mild chart jet has the initial logarithm as its trace in
the `1 - κ` Hölder norm. -/
theorem tendsto_holderNormLtOne_relativeChartMildJet_sub_initialLog
    {κ b T : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hb : b < (1 + κ) / 2)
    (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (z₀ : C(Torus2, E)) (hz₀ : (⇑z₀ : Torus2 → E) ∈ littleHolderSpaceLtOne (1 - κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) :
    Tendsto (fun t : ℝ => holderNormLtOne (1 - κ)
      (⇑(relativeChartMildJet z₀ hT b f t).1.1 - ⇑z₀)) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
  let w (t : ℝ) : Torus2 → E := ⇑(flatHeatSmoothing E t z₀).1.1 - ⇑z₀
  let v (t : ℝ) : Torus2 → E := (roughFlatJetDuhamel hT b f t).1.1
  have hw : Tendsto (fun t => holderNormLtOne (1 - κ) (w t)) (𝓝[Ioc 0 T] 0) (𝓝 0) :=
    (tendsto_holderNormLtOne_flatHeatSmoothing_sub_initialLog hκ₀ hκ₁ z₀ hz₀).mono_left
      (nhdsWithin_mono _ Ioc_subset_Ioi_self)
  have hv : Tendsto (fun t => holderNormLtOne (1 - κ) (v t)) (𝓝[Ioc 0 T] 0) (𝓝 0) :=
    tendsto_holderNormLtOne_roughFlatJetDuhamel_value hκ₀ hκ₁ hb hT hT₁ f
  have hsum : Tendsto (fun t => holderNormLtOne (1 - κ) (w t) + holderNormLtOne (1 - κ) (v t))
      (𝓝[Ioc 0 T] 0) (𝓝 0) := by
    simpa only [zero_add] using hw.add hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  apply Eventually.of_forall
  intro t
  have he : (⇑(relativeChartMildJet z₀ hT b f t).1.1 - ⇑z₀) = w t + v t := by
    funext x
    unfold relativeChartMildJet
    change ((flatHeatSmoothing E t z₀).1.1 x + v t x) - z₀ x =
      ((flatHeatSmoothing E t z₀).1.1 x - z₀ x) + v t x
    abel
  rw [he]
  exact holderNormLtOne_add_le ⟨by linarith, by linarith⟩ (w t) (v t)

end YangMillsGlobal

end

end

section

open Filter Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A twice continuously differentiable chart preserves convergence to a
finite Hölder field in the Hölder norm. -/
private theorem tendsto_holderNormLtOne_comp_sub_comp_of_contDiff
    {ι : Type*} {l : Filter ι} {α : ℝ} (hα : 0 < α ∧ α < 1)
    {u : ι → Torus2 → E} {z₀ : Torus2 → E} (hz₀ : holderNormLtOne α z₀ < ⊤)
    {f : E → F} (hf : ContDiff ℝ 2 f)
    (h : Tendsto (fun t => holderNormLtOne α (u t - z₀)) l (𝓝 0)) :
    Tendsto (fun t => holderNormLtOne α (f ∘ u t - f ∘ z₀)) l (𝓝 0) := by
  let β := α.toNNReal
  let A := holderNormLtOne α z₀
  have hA : A < ⊤ := hz₀
  have hA₁ : A + 1 < ⊤ := ENNReal.add_lt_top.mpr ⟨hA, ENNReal.one_lt_top⟩
  let D := Metric.closedBall (0 : E) (A + 1).toReal
  have hConv : Convex ℝ D := convex_closedBall _ _
  have hCompact : IsCompact D := isCompact_closedBall _ _
  have hDiff : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨L₀, hL₀⟩ := hCompact.exists_bound_of_continuousOn hDiff.continuous.continuousOn
  let L := L₀.toNNReal
  have hL (p : E) (hp : p ∈ D) : ‖fderiv ℝ f p‖ ≤ (L : ℝ) :=
    (hL₀ p hp).trans (Real.le_coe_toNNReal _)
  obtain ⟨K, hK⟩ := hDiff.contDiffOn.exists_lipschitzOnWith (by norm_num) hConv hCompact
  have hfd (p : E) (_ : p ∈ D) : DifferentiableAt ℝ f p := hf.differentiable (by norm_num) p
  have hSemi (v : Torus2 → E) : eHolderNorm β v ≤ holderNormLtOne α v := by
    simp only [holderNormLtOne, ite_eq_left hα]
    exact le_add_self
  have hSup (v : Torus2 → E) (x : Torus2) : ‖v x‖ₑ ≤ holderNormLtOne α v := by
    rw [holderNormLtOne, ite_eq_left hα]
    have hs : (⨆ y : Torus2, ‖v y‖ₑ) ≤
        (⨆ y : Torus2, ‖v y‖ₑ) + eHolderNorm β v := le_self_add
    exact (le_iSup (fun y : Torus2 => ‖v y‖ₑ) x).trans hs
  have hMem (v : Torus2 → E) (hv : holderNormLtOne α v < ⊤) : MemHolder β v :=
    eHolderNorm_ne_top.mp ((hSemi v).trans_lt hv).ne
  have hBall {v : Torus2 → E} (hv : holderNormLtOne α v ≤ A + 1) : MapsTo v univ D := by
    intro x _
    have hvx := ENNReal.toReal_mono hA₁.ne ((hSup v x).trans hv)
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hvx
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hvx)
  have hz₁ : holderNormLtOne α z₀ ≤ A + 1 := le_self_add
  let C : ℝ≥0∞ := (L : ℝ≥0∞) + K * ((A + 1) + A)
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨hA₁.ne, hA.ne⟩)⟩
  have hBound : Tendsto (fun t => C * holderNormLtOne α (u t - z₀)) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.mp h 1 one_pos] with t ht
  have hU : holderNormLtOne α (u t) ≤ A + 1 := by
    have he : u t = z₀ + (u t - z₀) := by abel
    rw [he]
    exact (holderNormLtOne_add_le hα _ _).trans (add_le_add le_rfl ht)
  have hUf := hU.trans_lt hA₁
  have hDfin := ht.trans_lt ENNReal.one_lt_top
  have hEst := holderNormLtOne_comp_sub_comp_le_of_chart hα hConv hfd hL hK
    (hBall hU) (hBall hz₁) (hMem (u t) hUf) (hMem z₀ hz₀) hDfin
  have hKest : (L : ℝ≥0∞) + K * (eHolderNorm β (u t) + eHolderNorm β z₀) ≤ C := by
    have hZ : eHolderNorm β z₀ ≤ A := hSemi z₀
    exact add_le_add le_rfl (mul_le_mul_right
      (add_le_add ((hSemi (u t)).trans hU) hZ) (K : ℝ≥0∞))
  exact hEst.trans (mul_le_mul_left hKest _)

namespace YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

open scoped Matrix.Norms.Operator in
private theorem contDiff_gaugeExpMatrix_coordinate (i j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : 𝔤 => S.gaugeExpMatrix z i j) :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp S.contDiff_gaugeExpMatrix

/-- The same reference gauge carries the Hölder trace of the chart through
exponentiation and multiplication into the trace used for gauge transport. -/
private theorem tendsto_holderNormLtOne_gaugeExpReference_sub
    {ι : Type*} {l : Filter ι} {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2)
    {href : Torus2 → S.G} (hhref : IsSmoothGauge S href)
    {g : Torus2 → S.G} {z₀ : Torus2 → 𝔤}
    (hg : ∀ x, S.gaugeExpElement (z₀ x) * href x = g x)
    (hz₀ : holderNormLtOne (1 - κ) z₀ < ⊤)
    {u : ι → Torus2 → 𝔤}
    (h : Tendsto (fun t => holderNormLtOne (1 - κ) (u t - z₀)) l (𝓝 0)) :
    Tendsto (fun t => holderNormLtOne (1 - κ)
      (gaugeMatrix S g - gaugeMatrix S (fun x => S.gaugeExpElement (u t x) * href x)))
      l (𝓝 0) := by
  have hα : 0 < 1 - κ ∧ 1 - κ < 1 := ⟨by linarith, by linarith⟩
  have hExp : ContDiff ℝ 2 (fun z : 𝔤 => (S.gaugeExpMatrix z : GaugeMatrixSpace n)) := by
    change ContDiff ℝ 2 (fun z : 𝔤 => fun i j : Fin n => S.gaugeExpMatrix z i j)
    exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      (S.contDiff_gaugeExpMatrix_coordinate i j).of_le (by simp)
  have hE : Tendsto (fun t => holderNormLtOne (1 - κ)
      (S.gaugeExpMatrix ∘ u t - S.gaugeExpMatrix ∘ z₀)) l (𝓝 0) :=
    tendsto_holderNormLtOne_comp_sub_comp_of_contDiff hα hz₀ hExp h
  let B := gaugeMatrixMulCLM (n := n)
  let H := gaugeMatrix S href
  have hHf : holderNormLtOne (1 - κ) H < ⊤ :=
    (S.isHolderGauge_of_isSmoothGauge (by linarith) hα.2 hhref).2.2.1
  let D (t : ι) : Torus2 → GaugeMatrixSpace n := S.gaugeExpMatrix ∘ z₀ - S.gaugeExpMatrix ∘ u t
  have hD : Tendsto (fun t => holderNormLtOne (1 - κ) (D t)) l (𝓝 0) := by
    refine hE.congr fun t => ?_
    let f : Torus2 → GaugeMatrixSpace n := S.gaugeExpMatrix ∘ u t - S.gaugeExpMatrix ∘ z₀
    have hneg : -f = D t := neg_sub _ _
    change holderNormLtOne (1 - κ) f = holderNormLtOne (1 - κ) (D t)
    exact (holderNormLtOne_neg hα f).symm.trans (congrArg (holderNormLtOne (1 - κ)) hneg)
  let C : ℝ≥0∞ := ‖B‖ₑ * holderNormLtOne (1 - κ) H
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hHf.ne
  have hUp : Tendsto (fun t => C * holderNormLtOne (1 - κ) (D t)) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hD (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hD 1 one_pos] with t ht
  have hExpMul (v : Torus2 → 𝔤) (x : Torus2) :
      gaugeMatrix S (fun y => S.gaugeExpElement (v y) * href y) x =
        B (S.gaugeExpMatrix (v x)) (H x) := by
    rw [show (fun y => S.gaugeExpElement (v y) * href y) =
      (fun y => S.gaugeExpElement (v y)) * href from rfl, S.gaugeMatrix_mul]
    change (↑(S.gaugeExpElement (v x)).1 : GaugeMatrixSpace n) * H x = _
    rw [S.coe_gaugeExpElement, gaugeMatrixMulCLM_apply]
  have hEq : gaugeMatrix S g - gaugeMatrix S (fun x => S.gaugeExpElement (u t x) * href x) =
      fun x => B (D t x) (H x) := by
    funext x
    have hg₀ : (fun y => S.gaugeExpElement (z₀ y) * href y) = g := funext hg
    rw [Pi.sub_apply, ← hg₀, hExpMul, hExpMul]
    simp only [D, Pi.sub_apply, Function.comp_apply, map_sub, sub_apply]
  rw [hEq]
  have hEst := holderNormLtOne_clm_apply_le hα B (D t) H (ht.trans_lt ENNReal.one_lt_top) hHf
  refine hEst.trans_eq ?_
  dsimp only [C]
  rw [mul_assoc, mul_comm (holderNormLtOne (1 - κ) (D t))]

end YMHSetting

end YangMillsGlobal

end

section

open scoped ContDiff Matrix.Norms.Elementwise

noncomputable local instance {n : ℕ} : TopologicalSpace (YangMillsGlobal.GaugeMatrixSpace n) :=
  let m : MetricSpace (YangMillsGlobal.GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

namespace YangMillsGlobal.YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- Swapping the divergence slot of the pointwise chart force. -/
private theorem gaugeExpRightLogDifferential_pointwiseForce_sub (β : OneFormVal 𝔤) (δ d u : 𝔤)
    (p : (Fin 2 → ℝ) →L[ℝ] 𝔤) (hInv : (S.gaugeExpRightLogDifferential u).IsInvertible) :
    S.gaugeExpRightLogDifferential u (S.gaugeExpChartPointwiseForce ((β, δ), (u, p))) =
      S.gaugeExpRightLogDifferential u (S.gaugeExpChartPointwiseForce ((β, d), (u, p))) +
        S.gaugeExpAdjoint u (d - δ) := by
  have hK (v : 𝔤) : S.gaugeExpRightLogDifferential u
      ((S.gaugeExpRightLogDifferential u).inverse v) = v :=
    DFunLike.congr_fun hInv.self_comp_inverse v
  simp only [gaugeExpChartPointwiseForce, map_sub, map_add, hK]
  abel

/-- Relative DeTurck equation of the exponentiated chart `k = exp(u)·href` at a fixed (t, x). -/
private theorem hasDerivAt_relativeChartGauge_of_chartHeat
    {u : ℝ → Torus2 → 𝔤} {href : Torus2 → S.G} {U : Torus2 → OneFormVal 𝔤}
    {p : (Fin 2 → ℝ) →L[ℝ] 𝔤} {t : ℝ} {x : Torus2}
    (hhref : IsSmoothGauge S href)
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u t ∘ torusProj))
    (hβ : ContDiff ℝ 1 (S.matrixGaugeActionConn href U ∘ torusProj))
    (hp : ∀ j, p (Pi.single j 1) = torusPartial j (u t) x)
    (hInv : (S.gaugeExpRightLogDifferential (u t x)).IsInvertible)
    (hHeat : HasDerivAt (fun s => u s x)
      (flatLap (u t) x + S.gaugeExpChartPointwiseForce
        ((S.matrixGaugeActionConn href U x, S.relativeReferenceDefect href U x),
          (u t x, p))) t) :
    HasDerivAt (fun s => gaugeMatrix S (fun y => S.gaugeExpElement (u s y) * href y) x)
      (S.ι (S.matrixAdjointOperator (S.gaugeExpElement (u t x) * href x) (divFlat U x) -
          divFlat (S.matrixGaugeActionConn
            (fun y => S.gaugeExpElement (u t y) * href y) U) x) *
        gaugeMatrix S (fun y => S.gaugeExpElement (u t y) * href y) x) t := by
  have hEs : IsSmoothGauge S (fun y => S.gaugeExpElement (u t y)) :=
    S.isSmoothGauge_gaugeExpElement hu
  have hp' : S.gaugeExpChartPointwiseForce
      ((S.matrixGaugeActionConn href U x, divFlat (S.matrixGaugeActionConn href U) x),
        (u t x, p)) = S.gaugeExpChartForcing (u t) (S.matrixGaugeActionConn href U) x := by
    simp only [gaugeExpChartPointwiseForce, gaugeExpChartForcing, hp]
  have hC := S.gaugeExpRightLogDifferential_chartHeat_eq_neg_divFlat
    (hu.of_le (by simp)) hβ x hInv
  rw [map_add] at hC
  have hForce :
      S.gaugeExpRightLogDifferential (u t x) (flatLap (u t) x +
        S.gaugeExpChartPointwiseForce
          ((S.matrixGaugeActionConn href U x, S.relativeReferenceDefect href U x),
            (u t x, p))) =
      -divFlat (S.matrixGaugeActionConn (fun y => S.gaugeExpElement (u t y))
          (S.matrixGaugeActionConn href U)) x +
        S.gaugeExpAdjoint (u t x) (S.matrixAdjointOperator (href x) (divFlat U x)) := by
    rw [map_add, S.gaugeExpRightLogDifferential_pointwiseForce_sub _ _
        (divFlat (S.matrixGaugeActionConn href U) x) _ _ hInv, hp', ← add_assoc, hC,
      ← S.matrixGaugeActionConn_gaugeExpElement_eq_chartConnection hu,
      relativeReferenceDefect, sub_sub_cancel]
  have hk : S.matrixGaugeActionConn (fun y => S.gaugeExpElement (u t y))
        (S.matrixGaugeActionConn href U) =
      S.matrixGaugeActionConn (fun y => S.gaugeExpElement (u t y) * href y) U :=
    (S.matrixGaugeActionConn_mul hEs hhref U).symm
  have hAd : S.gaugeExpAdjoint (u t x) (S.matrixAdjointOperator (href x) (divFlat U x)) =
      S.matrixAdjointOperator (S.gaugeExpElement (u t x) * href x) (divFlat U x) := by
    rw [S.gaugeExpAdjoint_eq, S.matrixAdjointOperator_mul]
  have hTime := S.hasDerivAt_gaugeExpElement_matrix hHeat
  rw [hForce, hk, hAd, neg_add_eq_sub] at hTime
  have hM (s : ℝ) : gaugeMatrix S (fun y => S.gaugeExpElement (u s y) * href y) x =
      ((S.gaugeExpElement (u s x)).1 : GaugeMatrixSpace n) * gaugeMatrix S href x :=
    S.gaugeMatrix_mul (fun y => S.gaugeExpElement (u s y)) href x
  rw [show (fun s => gaugeMatrix S (fun y => S.gaugeExpElement (u s y) * href y) x) =
      fun s => ((S.gaugeExpElement (u s x)).1 : GaugeMatrixSpace n) * gaugeMatrix S href x
      from funext hM, hM t]
  have hProd := ((gaugeMatrixMulCLM (n := n)).hasFDerivAt.comp_hasDerivAt t hTime).clm_apply
    (hasDerivAt_const t (gaugeMatrix S href x))
  simp only [gaugeMatrixMulCLM_apply, Function.comp_def, mul_zero, add_zero] at hProd
  rw [mul_assoc] at hProd
  exact hProd

end YangMillsGlobal.YMHSetting
end

section

open Filter Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal.YMHSetting

noncomputable local instance {n : ℕ} : TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

private theorem contDiff_lift_slice_of_contDiffOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : ℝ → Torus2 → F} {I : Set ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj) := by
  rw [← contDiffOn_univ]
  have hLine : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 2 → ℝ => (t, y)) :=
    contDiff_const.prodMk contDiff_id
  exact hB.comp hLine.contDiffOn (fun y _ => ⟨ht, mem_univ y⟩)

private theorem relativeChartJetMild_gauge_eq
    {T : ℝ} (hT : T ≤ 1) (href : Torus2 → S.G) (hhref : IsSmoothGauge S href)
    {U : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (J : C(Ioc (0 : ℝ) T, torusC1Submodule 𝔤))
    (hM : IsPositiveJetMild S.gaugeExpChartPointwiseForce
      {z : ChartJetPoint 𝔤 | (S.gaugeExpRightLogDifferential z.2.1).IsInvertible}
      (fun t x => (S.matrixGaugeActionConn href (U t) x, S.relativeReferenceDefect href (U t) x)) J)
    (u : ℝ → Torus2 → 𝔤) (hu : ∀ t : Ioc (0 : ℝ) T, (J t).1.1 = u t) :
    let k (t : ℝ) (x : Torus2) := S.gaugeExpElement (u t x) * href x
    (∀ t ∈ Ioc (0 : ℝ) T, IsSmoothGauge S (k t)) ∧
    ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Torus2,
      HasDerivAt (fun s => gaugeMatrix S (k s) x)
        (S.ι (S.matrixAdjointOperator (k t x) (divFlat (U t) x) -
          divFlat (S.matrixGaugeActionConn (k t) (U t)) x) * gaugeMatrix S (k t) x) t := by
  intro k
  obtain ⟨hSmooth, hHeat⟩ := S.relativeChartPositiveJet_spatial_smooth_and_heat
    hT href hhref hU J hM u hu
  refine ⟨fun t ht => S.isSmoothGauge_mul (S.isSmoothGauge_gaugeExpElement (hSmooth t ht))
    hhref, ?_⟩
  intro t ht x
  let q : Ioc (0 : ℝ) T := ⟨t, Ioo_subset_Ioc_self ht⟩
  have hβ : ContDiff ℝ 1 (S.matrixGaugeActionConn href (U t) ∘ torusProj) :=
    (contDiff_lift_slice_of_contDiffOn
      (B := fun s => S.matrixGaugeActionConn href (U s))
      (S.contDiffOn_actualRelativePair href hhref hU).fst q.2).of_le (by simp)
  have hPart (j : Fin 2) : (J q).1.2 x (Pi.single j 1) = torusPartial j (u t) x := by
    rw [← torusPartial_eq_torusC1Submodule_snd (J q) j x, hu q]
  have hInv := hM.1 q x
  change (S.gaugeExpRightLogDifferential ((J q).1.1 x)).IsInvertible at hInv
  rw [hu q] at hInv
  exact S.hasDerivAt_relativeChartGauge_of_chartHeat hhref (hSmooth t q.2) hβ hPart
    hInv ((hHeat q x).hasDerivAt (Ioc_mem_nhds ht.1 ht.2))

/-- The exponentiated reference gauge `exp(u)·href` has a jointly smooth matrix
on any slab on which the chart is jointly smooth. -/
private theorem contDiffOn_gaugeExpReference_matrix {I : Set ℝ}
    (href : Torus2 → S.G) (hhref : IsSmoothGauge S href) {u : ℝ → Torus2 → 𝔤}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (I ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      gaugeMatrix S (fun y => S.gaugeExpElement (u z.1 y) * href y) (torusProj z.2))
      (I ×ˢ univ) := by
  have hE : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      ((S.gaugeExpElement (u z.1 (torusProj z.2))).1 : GaugeMatrixSpace n)) (I ×ˢ univ) := by
    simp only [S.coe_gaugeExpElement]
    exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      (S.contDiff_gaugeExpMatrix_coordinate i j).comp_contDiffOn hu
  have hH : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S href (torusProj z.2)) :=
    (show ContDiff ℝ (⊤ : ℕ∞) (gaugeMatrix S href ∘ torusProj) from hhref).comp contDiff_snd
  refine (((gaugeMatrixMulCLM (n := n)).contDiff.comp_contDiffOn hE).clm_apply
    hH.contDiffOn).congr fun z _ => ?_
  have hM : gaugeMatrix S (fun y => S.gaugeExpElement (u z.1 y) * href y) (torusProj z.2) =
      ((S.gaugeExpElement (u z.1 (torusProj z.2))).1 : GaugeMatrixSpace n) *
        gaugeMatrix S href (torusProj z.2) :=
    S.gaugeMatrix_mul (fun y => S.gaugeExpElement (u z.1 y)) href (torusProj z.2)
  exact hM

/-- On the positive slab, the action of `exp(u)·href` on a jointly smooth
connection is the chart connection of the relative background, hence jointly smooth. -/
private theorem contDiffOn_matrixGaugeActionConn_gaugeExpReference_Ioc {T : ℝ}
    (href : Torus2 → S.G) (hhref : IsSmoothGauge S href)
    {u : ℝ → Torus2 → 𝔤} {U : ℝ → Torus2 → OneFormVal 𝔤}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      S.matrixGaugeActionConn (fun y => S.gaugeExpElement (u z.1 y) * href y) (U z.1)
        (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
  have hβ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      S.matrixGaugeActionConn href (U z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ) :=
    (S.contDiffOn_actualRelativePair href hhref hU).fst
  have hChart : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      S.gaugeExpChartConnection (u z.1) (S.matrixGaugeActionConn href (U z.1))
        (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
    apply (contDiffOn_piLp 2).2
    intro j
    let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
    have hJ := contDiffOn_torusPartial_Ioc (f := u) (m := (⊤ : ℕ∞))
      (by simpa only [ENat.coe_top_add_one] using hu) j
    exact ((S.contDiff_gaugeExpAdjoint.comp_contDiffOn hu).clm_apply
      (p.contDiff.comp_contDiffOn hβ)).sub
      ((S.contDiff_gaugeExpRightLogDifferential.comp_contDiffOn hu).clm_apply hJ)
  refine hChart.congr fun z hz => ?_
  have hs : ContDiff ℝ (⊤ : ℕ∞) (u z.1 ∘ torusProj) :=
    contDiff_lift_slice_of_contDiffOn (B := u) hu hz.1
  have hk : (fun y => S.gaugeExpElement (u z.1 y) * href y) =
      (fun y => S.gaugeExpElement (u z.1 y)) * href := rfl
  rw [hk, S.matrixGaugeActionConn_mul (S.isSmoothGauge_gaugeExpElement hs) hhref,
    S.matrixGaugeActionConn_gaugeExpElement_eq_chartConnection hs]

/-- The derivative weight of the actual relative chart gives the same
positive-time value weight for the gauge-transformed connection. -/
private theorem exists_timeWeighted_relativeExpGaugeAction_le
    {κ T R K : ℝ} (hκ : 0 ≤ κ) (hT : T ≤ 1) (hR : 0 ≤ R)
    (href : Torus2 → S.G) (hhref : IsSmoothGauge S href)
    (U : ℝ → Torus2 → OneFormVal 𝔤)
    (hU : ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖U t x‖ ≤ K)
    (J : ℝ → torusC1Submodule 𝔤)
    (hSmooth : ∀ t ∈ Ioc 0 T, ContDiff ℝ (⊤ : ℕ∞) ((J t).1.1 ∘ torusProj))
    (hJet : ∀ t ∈ Ioc 0 T, ‖roughJetSplitWeight (κ / 2) t (J t)‖ ≤ R) :
    ∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) *
      ‖S.matrixGaugeActionConn (fun y => S.gaugeExpElement ((J t).1.1 y) * href y) (U t) x‖ ≤ M := by
  obtain ⟨C, hC, hRef⟩ := S.exists_timeWeighted_matrixGaugeActionConn_le href hhref
  let B (t : ℝ) := S.matrixGaugeActionConn href (U t)
  let K₀ := C + max K 0
  have hK₀ : 0 ≤ K₀ := add_nonneg hC (le_max_right _ _)
  have hBg : ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖B t x‖ ≤ K₀ :=
    hRef hκ hT (fun t ht x => (hU t ht x).trans (le_max_left _ _))
  let A := Metric.closedBall (0 : 𝔤) R
  have hA : IsCompact A := isCompact_closedBall _ _
  obtain ⟨L, hL⟩ := hA.exists_bound_of_continuousOn
    S.contDiff_gaugeExpRightLogDifferential.continuous.continuousOn
  let L₀ := max L 0
  have hL₀ : 0 ≤ L₀ := le_max_right _ _
  refine ⟨2 * (K₀ + L₀ * R), ?_⟩
  intro t ht x
  let w := t ^ (κ / 2)
  have hw : 0 ≤ w := Real.rpow_nonneg ht.1.le _
  have hE := S.isSmoothGauge_gaugeExpElement (hSmooth t ht)
  have hEq : S.matrixGaugeActionConn
      (fun y => S.gaugeExpElement ((J t).1.1 y) * href y) (U t) =
        S.gaugeExpChartConnection (J t).1.1 (B t) := by
    rw [show (fun y => S.gaugeExpElement ((J t).1.1 y) * href y) =
      (fun y => S.gaugeExpElement ((J t).1.1 y)) * href from rfl,
      S.matrixGaugeActionConn_mul hE hhref,
      S.matrixGaugeActionConn_gaugeExpElement_eq_chartConnection (hSmooth t ht)]
  rw [hEq]
  have hux : (J t).1.1 x ∈ A := by
    rw [show A = Metric.closedBall (0 : 𝔤) R from rfl, Metric.mem_closedBall, dist_zero_right]
    exact ((J t).1.1.norm_coe_le_norm x).trans ((le_max_left _ _).trans (hJet t ht))
  have hD : w * ‖(J t).1.2 x‖ ≤ R := by
    have h := ((roughJetSplitWeight (κ / 2) t (J t)).2.norm_coe_le_norm x).trans
      ((le_max_right _ _).trans (hJet t ht))
    change ‖(w • (J t).1.2) x‖ ≤ R at h
    simpa only [ContinuousMap.smul_apply, norm_smul, Real.norm_of_nonneg hw] using h
  have hPartial (j : Fin 2) : w * ‖torusPartial j (J t).1.1 x‖ ≤ R := by
    rw [torusPartial_eq_torusC1Submodule_snd]
    have h := ((J t).1.2 x).le_opNorm (Pi.single j (1 : ℝ))
    simp only [Pi.norm_single, norm_one, mul_one] at h
    exact (mul_le_mul_of_nonneg_left h hw).trans hD
  let W : OneFormVal 𝔤 := w • S.gaugeExpChartConnection (J t).1.1 (B t) x
  have hComponent (j : Fin 2) : ‖W j‖ ≤ K₀ + L₀ * R := by
    have hKx : ‖S.gaugeExpRightLogDifferential ((J t).1.1 x)‖ ≤ L₀ :=
      (hL _ hux).trans (le_max_left _ _)
    have hAd : ‖S.gaugeExpAdjoint ((J t).1.1 x) (B t x j)‖ ≤ ‖B t x‖ := by
      rw [S.gaugeExpAdjoint_eq, S.norm_matrixAdjointOperator_apply]
      exact PiLp.norm_apply_le (B t x) j
    have hLog : ‖S.gaugeExpRightLogDifferential ((J t).1.1 x)
        (torusPartial j (J t).1.1 x)‖ ≤ L₀ * ‖torusPartial j (J t).1.1 x‖ :=
      ((S.gaugeExpRightLogDifferential ((J t).1.1 x)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hKx (norm_nonneg _))
    change ‖w • (S.gaugeExpAdjoint ((J t).1.1 x) (B t x j) -
      S.gaugeExpRightLogDifferential ((J t).1.1 x) (torusPartial j (J t).1.1 x))‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hw]
    calc
      _ ≤ w * (‖B t x‖ + L₀ * ‖torusPartial j (J t).1.1 x‖) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hAd hLog)) hw
      _ = w * ‖B t x‖ + L₀ * (w * ‖torusPartial j (J t).1.1 x‖) := by ring
      _ ≤ _ := add_le_add (hBg t ht x) (mul_le_mul_of_nonneg_left (hPartial j) hL₀)
  have hNonneg : 0 ≤ K₀ + L₀ * R := add_nonneg hK₀ (mul_nonneg hL₀ hR)
  have hNorm : ‖W‖ ≤ 2 * (K₀ + L₀ * R) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two hNonneg)).mp
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hsq (j : Fin 2) := pow_le_pow_left₀ (norm_nonneg _) (hComponent j) 2
    nlinarith only [hsq 0, hsq 1, sq_nonneg (K₀ + L₀ * R)]
  simpa only [W, norm_smul, Real.norm_of_nonneg hw, w] using hNorm

/-- The relative exponential chart supplies a positive-time gauge solving
the relative DeTurck equation and attaining the prescribed Hölder trace.
The gauge and its action are jointly smooth. The transformed connection
obeys a value bound with the same time weight as the original connection. -/
theorem exists_actualRelativeDeTurckGauge_with_weighted_action
    {κ T₀ K : ℝ} {g : Torus2 → S.G} (hg : IsHolderGauge S (1 - κ) g)
    (hT₀ : 0 < T₀) (hT₀₁ : T₀ ≤ 1)
    (U : ℝ → C(Torus2, OneFormVal 𝔤)) (hUc : ContinuousOn U (Ioc 0 T₀))
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => U p.1 (torusProj p.2))
      (Ioc 0 T₀ ×ˢ univ))
    (hUK : ∀ t ∈ Ioc 0 T₀, t ^ (κ / 2) * ‖U t‖ ≤ K) :
    ∃ τ ∈ Ioc (0 : ℝ) T₀, ∃ k : ℝ → Torus2 → S.G,
      (∀ t ∈ Ioc (0 : ℝ) τ, IsSmoothGauge S (k t)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
        gaugeMatrix S (k z.1) (torusProj z.2)) (Ioc 0 τ ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
        S.matrixGaugeActionConn (k z.1) (U z.1) (torusProj z.2)) (Ioc 0 τ ×ˢ univ) ∧
      (∀ t ∈ Ioc (0 : ℝ) τ, ∀ x : Torus2,
        HasDerivAt (fun s => gaugeMatrix S (k s) x)
          (S.ι (S.matrixAdjointOperator (k t x) (divFlat (U t) x) -
            divFlat (S.matrixGaugeActionConn (k t) (U t)) x) * gaugeMatrix S (k t) x) t) ∧
      Tendsto (fun t => holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S (k t)))
        (𝓝[Ioc 0 τ] 0) (𝓝 0) ∧
      ∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) τ, ∀ x : Torus2,
        t ^ (κ / 2) * ‖S.matrixGaugeActionConn (k t) (U t) x‖ ≤ M := by
  have hκ₀ : 0 < κ := by linarith [hg.2.1]
  have hκ₁ : κ < 1 / 2 := by linarith [hg.1]
  have hUd (t : ℝ) (ht : t ∈ Ioc 0 T₀) : Differentiable ℝ ((U t : Torus2 → _) ∘ torusProj) :=
    (contDiff_lift_slice_of_contDiffOn (B := fun s x => U s x) hU ht).differentiable (by simp)
  obtain ⟨_, _, hExist⟩ := S.exists_actualRelativeChartMildTrajectory
  obtain ⟨href, hhref, z₀, hz₀, hzexp, T, A, f, _, _, _, hA⟩ :=
    hExist (κ := κ) (T₀ := T₀) (K := K) (g := g) hg hT₀ hT₀₁ U hUc hUd hUK
  let b : ℝ := (1 + 3 * κ) / 4
  let u (t : ℝ) : Torus2 → 𝔤 := (relativeChartMildJet z₀ T.2.1.le b f t).1.1
  let k (t : ℝ) (x : Torus2) : S.G := S.gaugeExpElement (u t x) * href x
  have hT₁ : (T : ℝ) ≤ 1 := T.2.2.trans hT₀₁
  have hb : b < (1 + κ) / 2 := by dsimp [b]; linarith
  obtain ⟨J, hJ⟩ := exists_continuous_positive_relativeChartMildJet
    (c := κ / 2) (b := b) T.2.1.le z₀ f A (fun t => (hA t).1)
  have hM := S.isPositiveJetMild_relativeChartMildJet T.2.1.le hT₁ (b := b)
    (by dsimp [b]; linarith) href z₀ U f J hJ (fun t x => by rw [hJ t]; exact (hA t).2 x)
  have hsub : Ioc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T₀ ×ˢ univ :=
    fun _ hz => ⟨⟨hz.1.1, hz.1.2.trans T.2.2⟩, hz.2⟩
  have hu (t : Ioc (0 : ℝ) (T : ℝ)) : (J t).1.1 = u t :=
    congrArg (fun J : torusC1Submodule 𝔤 => (J.1.1 : Torus2 → 𝔤)) (hJ t)
  obtain ⟨hSmooth, hDeriv⟩ := S.relativeChartJetMild_gauge_eq hT₁ href hhref
    (U := fun t x => U t x) (hU.mono hsub) J hM u hu
  have huSlab : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 (T : ℝ) ×ˢ univ) :=
    IsPositiveJetMild.contDiffOn_infty_positiveSlab hT₁
      S.isOpen_gaugeExpChartPointwiseForce_domain S.contDiffOn_gaugeExpChartPointwiseForce
      (bg := fun t x =>
        (S.matrixGaugeActionConn href (U t) x, S.relativeReferenceDefect href (U t) x))
      (S.contDiffOn_actualRelativePair href hhref (U := fun t x => U t x) (hU.mono hsub))
      hM hu
  have hkSlab := S.contDiffOn_gaugeExpReference_matrix (I := Ioc 0 (T : ℝ)) href hhref huSlab
  have hkU := S.contDiffOn_matrixGaugeActionConn_gaugeExpReference_Ioc href hhref huSlab
    (U := fun t x => U t x) (hU.mono hsub)
  let τ := (T : ℝ) / 2
  have hτ : 0 < τ := half_pos T.2.1
  have hτT : τ < (T : ℝ) := half_lt_self T.2.1
  have hτsub : Ioc 0 τ ⊆ Ioc (0 : ℝ) (T : ℝ) :=
    fun _ ht => ⟨ht.1, ht.2.trans hτT.le⟩
  have hτslab : Ioc 0 τ ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc (0 : ℝ) (T : ℝ) ×ˢ univ :=
    fun _ hz => ⟨hτsub hz.1, hz.2⟩
  have hTrace : Tendsto (fun t => holderNormLtOne (1 - κ) (u t - ⇑z₀))
      (𝓝[Ioc 0 (T : ℝ)] 0) (𝓝 0) :=
    tendsto_holderNormLtOne_relativeChartMildJet_sub_initialLog hκ₀ (by linarith)
      hb T.2.1.le hT₁ z₀ hz₀ f
  have hExp := S.tendsto_holderNormLtOne_gaugeExpReference_sub hκ₀ hκ₁ hhref hzexp hz₀.1 hTrace
  have hWeightedJet (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (T : ℝ)) :
      ‖roughJetSplitWeight (κ / 2) t (relativeChartMildJet z₀ T.2.1.le b f t)‖ ≤ ‖A‖ := by
    have hEq := (hA ⟨t, ht⟩).1
    rw [← hEq]
    exact A.norm_coe_le_norm _
  obtain ⟨M, hWeighted⟩ := S.exists_timeWeighted_relativeExpGaugeAction_le hκ₀.le hT₁
    (norm_nonneg A) href hhref (fun t x => U t x)
    (fun t ht x => (mul_le_mul_of_nonneg_left ((U t).norm_coe_le_norm x)
      (Real.rpow_nonneg ht.1.le _)).trans (hUK t ⟨ht.1, ht.2.trans T.2.2⟩))
    (relativeChartMildJet z₀ T.2.1.le b f)
    (fun t ht => contDiff_lift_slice_of_contDiffOn (B := u) huSlab ht) hWeightedJet
  exact ⟨τ, ⟨hτ, hτT.le.trans T.2.2⟩, k, fun t ht => hSmooth t (hτsub ht),
    hkSlab.mono hτslab, hkU.mono hτslab,
    fun t ht => hDeriv t ⟨ht.1, ht.2.trans_lt hτT⟩,
    hExp.mono_left (nhdsWithin_mono _ hτsub), M, fun t ht => hWeighted t (hτsub ht)⟩

/-- The relative exponential chart supplies a positive-time gauge solving
the relative DeTurck equation and attaining the prescribed Hölder trace. -/
theorem exists_actualRelativeDeTurckGauge
    {κ T₀ K : ℝ} {g : Torus2 → S.G} (hg : IsHolderGauge S (1 - κ) g)
    (hT₀ : 0 < T₀) (hT₀₁ : T₀ ≤ 1)
    (U : ℝ → C(Torus2, OneFormVal 𝔤)) (hUc : ContinuousOn U (Ioc 0 T₀))
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => U p.1 (torusProj p.2))
      (Ioc 0 T₀ ×ˢ univ))
    (hUK : ∀ t ∈ Ioc 0 T₀, t ^ (κ / 2) * ‖U t‖ ≤ K) :
    ∃ τ ∈ Ioc (0 : ℝ) T₀, ∃ k : ℝ → Torus2 → S.G,
      (∀ t ∈ Ioc (0 : ℝ) τ, IsSmoothGauge S (k t)) ∧
      (∀ t ∈ Ioc (0 : ℝ) τ, ∀ x : Torus2,
        HasDerivAt (fun s => gaugeMatrix S (k s) x)
          (S.ι (S.matrixAdjointOperator (k t x) (divFlat (U t) x) -
            divFlat (S.matrixGaugeActionConn (k t) (U t)) x) * gaugeMatrix S (k t) x) t) ∧
      Tendsto (fun t => holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S (k t)))
        (𝓝[Ioc 0 τ] 0) (𝓝 0) := by
  obtain ⟨τ, hτ, k, hSmooth, _, _, hTime, hTrace, _⟩ :=
    S.exists_actualRelativeDeTurckGauge_with_weighted_action hg hT₀ hT₀₁ U hUc hU hUK
  exact ⟨τ, hτ, k, hSmooth, hTime, hTrace⟩

/-- The actual relative gauge maps a DeTurck trajectory to a second
DeTurck trajectory and retains its time equation and positive-time value bound. -/
theorem exists_actualRelativeGauge_isDeTurckOn
    {κ T₀ K : ℝ} {g : Torus2 → S.G} (hg : IsHolderGauge S (1 - κ) g)
    (hT₀ : 0 < T₀) (hT₀₁ : T₀ ≤ 1)
    (U : ℝ → C(Torus2, OneFormVal 𝔤)) (hUc : ContinuousOn U (Ioc 0 T₀))
    (hU : IsDeTurckOn S (Ioc 0 T₀) (fun t x => U t x))
    (hUK : ∀ t ∈ Ioc 0 T₀, t ^ (κ / 2) * ‖U t‖ ≤ K) :
    ∃ τ ∈ Ioc (0 : ℝ) T₀, ∃ k : ℝ → Torus2 → S.G,
      (∀ t ∈ Ioc (0 : ℝ) τ, IsSmoothGauge S (k t)) ∧
      (∀ t ∈ Ioc (0 : ℝ) τ, ∀ x : Torus2,
        HasDerivAt (fun s => gaugeMatrix S (k s) x)
          (S.ι (S.matrixAdjointOperator (k t x) (divFlat (U t) x) -
            divFlat (S.matrixGaugeActionConn (k t) (U t)) x) * gaugeMatrix S (k t) x) t) ∧
      IsDeTurckOn S (Ioc 0 τ) (fun t => S.matrixGaugeActionConn (k t) (U t)) ∧
      Tendsto (fun t => holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S (k t)))
        (𝓝[Ioc 0 τ] 0) (𝓝 0) ∧
      ∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) τ, ∀ x : Torus2,
        t ^ (κ / 2) * ‖S.matrixGaugeActionConn (k t) (U t) x‖ ≤ M := by
  obtain ⟨τ, hτ, k, hSmooth, hMatrix, hAction, hTime, hTrace, hBound⟩ :=
    S.exists_actualRelativeDeTurckGauge_with_weighted_action hg hT₀ hT₀₁ U hUc hU.1 hUK
  have hsub : Ioc (0 : ℝ) τ ⊆ Ioc 0 T₀ := Ioc_subset_Ioc_right hτ.2
  have hUτ : IsDeTurckOn S (Ioc 0 τ) (fun t x => U t x) :=
    ⟨hU.1.mono (fun _ hp => ⟨hsub hp.1, hp.2⟩),
      fun t ht x => hU.2 t (interior_mono hsub ht) x⟩
  have hDeTurck := S.isDeTurckOn_matrixGaugeActionConn_of_relativeTime hUτ hMatrix hAction
    (fun t ht => hTime t (interior_subset ht))
  exact ⟨τ, hτ, k, hSmooth, hTime, hDeTurck, hTrace, hBound⟩

end YangMillsGlobal.YMHSetting

end

end
