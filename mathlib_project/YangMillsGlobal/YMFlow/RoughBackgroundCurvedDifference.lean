module

public import YangMillsGlobal.Heat.MehlerModel
public import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleGeneral
public import YangMillsGlobal.YMFlow.RoughBackgroundAdjointCovariance
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv

import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatKernelCurv
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Heat.StationaryComparison
import YangMillsGlobal.Gauge.HolderMultiplier
import YangMillsGlobal.InvNorm.HolderGaugeOperations
import YangMillsGlobal.InvNorm.RelativeGaugeChartInitial
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothHeatComparison
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundLinearJetBounds
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import YangMillsGlobal.YMFlow.RoughComparison
import Mathlib.Analysis.Calculus.ContDiff.WithLp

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

private noncomputable local instance curvedDiffOperatorTopology
    : TopologicalSpace (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  let m : MetricSpace (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private noncomputable abbrev curvedDiff_lift {E : Type*} (f : ℝ → Torus2 → E)
    (z : ℝ × (Fin 2 → ℝ)) : E := f z.1 (torusProj z.2)

private theorem curvedDiff_pull_smooth (S : YMHSetting n 𝔤 V)
    {T : ℝ} {g : ℝ → Torus2 → S.G} {w : ℝ → Torus2 → OneFormVal 𝔤}
    (hg : ContDiffOn ℝ ∞ (curvedDiff_lift fun t => gaugeMatrix S (g t)) (Ioc 0 T ×ˢ univ))
    (hw : ContDiffOn ℝ ∞ (curvedDiff_lift w) (Ioc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (curvedDiff_lift fun t x => adjointOneFormOperator S (g t x)⁻¹ (w t x))
      (Ioc 0 T ×ˢ univ) := by
  have hgInv : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      gaugeMatrix S ((g z.1)⁻¹) (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
    simp only [S.gaugeMatrix_inv_eq_transpose]
    exact (Matrix.transposeLinearEquiv ℝ ℝ (m := Fin n) (n := Fin n)).toLinearMap
      |>.toContinuousLinearMap.contDiff.comp_contDiffOn hg
  exact contDiffOn_adjointOneForm_lift S (g := fun t => (g t)⁻¹) hgInv hw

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

private theorem curvedDiff_curvAct_add (S : YMHSetting n 𝔤 V)
    {A U : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hU : ContDiff ℝ 1 (U ∘ torusProj))
    (x : Torus2) (u : OneFormVal 𝔤) :
    curvAct S S.bracket (A + U) x u = curvAct S S.bracket A x u +
      rotBlock (S.bracket (covariantCurl S A U x + S.bracket (U x 0) (U x 1))) u := by
  have hcomp {f : Torus2 → OneFormVal 𝔤} (hf : ContDiff ℝ 1 (f ∘ torusProj)) (j : Fin 2) :
      Differentiable ℝ (fun y => f (torusProj y) j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp
      (hf.differentiable (by simp))
  rw [curvAct_eq_rotBlock, curvAct_eq_rotBlock,
    curvature_zero_one_add_covariantCurl S (hcomp hA) (hcomp hU)]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [map_add, add_assoc, neg_add_rev, add_comm, add_left_comm]

private theorem curvedDiff_covD_flux (S : YMHSetting n 𝔤 V)
    {A U u : Torus2 → OneFormVal 𝔤}
    (hU : ContDiff ℝ 1 (U ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD (oneFormAct S.bracket) A j (roughCurvedDifferenceFlux S U u j) x =
      (2 : ℝ) • covD (oneFormAct S.bracket) A j
        (fun y => oneFormAct S.bracket (U y j) (u y)) x := by
  let L : 𝔤 →L[ℝ] OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
    (oneFormAct S.bracket).toContinuousBilinearMap
  have hUj : ContDiff ℝ 1 ((fun y => U y j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hU
  let f : Torus2 → OneFormVal 𝔤 := fun y => oneFormAct S.bracket (U y j) (u y)
  have hLu : ContDiff ℝ 1 (f ∘ torusProj) := L.isBoundedBilinearMap.contDiff.comp₂ hUj hu
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hd := (hLu.differentiable (by simp) y).hasFDerivAt
  have hs := hd.const_smul (2 : ℝ)
  change HasFDerivAt (roughCurvedDifferenceFlux S U u j ∘ torusProj) _ y at hs
  unfold covD
  rw [torusPartial_torusProj hs.differentiableAt, torusPartial_torusProj hd.differentiableAt,
    hs.fderiv, hd.fderiv]
  simp [roughCurvedDifferenceFlux, smul_add]

private theorem curvedDiff_generator_sub (S : YMHSetting n 𝔤 V)
    {A U u v : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hU : ContDiff ℝ 1 (U ∘ torusProj))
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (hv : ContDiff ℝ 2 (v ∘ torusProj)) (x : Torus2) :
    covLapCurv S S.bracket (A + U) u x -
        oneFormAct S.bracket (backgroundCovDivergence S A U x) (u x) -
        covLapCurv S S.bracket A v x =
      covLapCurv S S.bracket A (u - v) x + roughCurvedDifferenceForcing S A U u x := by
  let act := oneFormAct S.bracket
  have hAU : ContDiff ℝ 1 ((A + U) ∘ torusProj) := hA.add hU
  have huv : ContDiff ℝ 2 ((u - v) ∘ torusProj) := hu.sub hv
  have hdiv := S.covLap_add_sub_backgroundCovDivergence_eq_divergenceForm act
    (oneFormAct_bracket S S.bracket S.bracket_act) hA hU hu x
  have hsub := congrFun (covLap_sub_of_contDiff act hA hu hv) x
  change covLap act A (u - v) x = covLap act A u x - covLap act A v x at hsub
  have hcurv : curvAct S S.bracket A x (u x - v x) =
      curvAct S S.bracket A x (u x) - curvAct S S.bracket A x (v x) := by
    apply PiLp.ext
    intro i
    simp only [curvAct, WithLp.ofLp_toLp, PiLp.sub_apply, map_sub, Finset.sum_sub_distrib]
  have h₁ := covLap_oneFormAct_eq_covLapOneForm S.bracket hAU hu x
  have h₂ := covLap_oneFormAct_eq_covLapOneForm S.bracket hA hv x
  have h₃ := covLap_oneFormAct_eq_covLapOneForm S.bracket hA huv x
  simp only [covLapCurv, ← h₁, ← h₂, ← h₃, Pi.sub_apply, hcurv,
    curvedDiff_curvAct_add S hA hU, smul_sub, smul_add,
    roughCurvedDifferenceForcing, roughCurvedDifferenceLowerOrder,
    curvedDiff_covD_flux S hU (hu.of_le (by simp)), ← Finset.smul_sum]
  rw [hsub, ← sub_add_cancel (covLap _ (A + U) u x) (act (backgroundCovDivergence S A U x) (u x)),
    hdiv]
  dsimp only [act]
  abel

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
  let pull := fun t x => adjointOneFormOperator S (g t x)⁻¹ (w t x)
  obtain ⟨_, _, _, hg, hODE, ⟨_, _, _, _, hB⟩, hU, hAction, _⟩ := hA
  have hp := curvedDiff_pull_smooth S (g := g) hg hw.1.1
  refine ⟨hp.sub hv.1.1, ?_⟩
  intro t ht x
  have ht' := interior_subset ht
  have hB₁ : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.2.1.1 ht').of_le (by simp)
  have hBs₁ : ContDiff ℝ 1 (Bs t ∘ torusProj) :=
    (contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self ht')).of_le (by simp)
  have hU₁ : ContDiff ℝ 1 (U t ∘ torusProj) :=
    (contDiff_torusLift_slice hU ht').of_le (by simp)
  have hw₂ : ContDiff ℝ 2 (w t ∘ torusProj) :=
    (contDiff_torusLift_slice hw.1.1 ht').of_le (by simp)
  have hv₂ : ContDiff ℝ 2 (v t ∘ torusProj) :=
    (contDiff_torusLift_slice hv.1.1 ht').of_le (by simp)
  have hp₂ : ContDiff ℝ 2 (pull t ∘ torusProj) :=
    (contDiff_torusLift_slice hp ht').of_le (by simp)
  have hd := hasDerivAt_adjointOneForm_gaugeInv_covLapCurv S
    (mem_interior_iff_mem_nhds.mp ht) (hAction t ht') hB₁ (hBs₁.add hU₁)
    hw₂ x (hODE t ht' x) (hw.1.2 t ht x)
  dsimp only at hd
  simp only [sub_self, map_zero, add_zero] at hd
  exact ((hd.sub (hv.1.2 t ht x)).congr_deriv
    (curvedDiff_generator_sub S hBs₁ hU₁ hp₂ hv₂ x))

private noncomputable def curvedDiff_positiveField {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (f : ℝ → Torus2 → E)
    (hf : Continuous (fun p : Ioc 0 T × Torus2 => f p.1 p.2)) (s : ℝ) : C(Torus2, E) :=
  if hs : s ∈ Ioc 0 T then (⟨_, hf⟩ : C(Ioc 0 T × Torus2, E)).curry ⟨s, hs⟩ else 0

private theorem curvedDiff_positiveField_apply {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → Torus2 → E}
    {hf : Continuous (fun p : Ioc 0 T × Torus2 => f p.1 p.2)}
    {s : ℝ} (hs : s ∈ Ioc 0 T) (x : Torus2) :
    curvedDiff_positiveField f hf s x = f s x := by
  unfold curvedDiff_positiveField
  rw [dite_eq_left hs]
  rfl

private theorem curvedDiff_positiveField_continuousOn {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : Continuous (fun p : Ioc 0 T × Torus2 => f p.1 p.2)) :
    ContinuousOn (curvedDiff_positiveField f hf) (Ioc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (⟨_, hf⟩ : C(Ioc 0 T × Torus2, E)).curry.continuous.congr
    (fun p => ContinuousMap.ext fun x => (curvedDiff_positiveField_apply p.property x).symm)

private theorem curvedDiff_exists_adjoint_lipschitz (S : YMHSetting n 𝔤 V) :
    ∃ L : ℝ≥0, ∀ k l : S.G,
      ‖adjointOneFormOperator S k - adjointOneFormOperator S l‖ ≤
        (L : ℝ) * ‖S.matrixOf k - S.matrixOf l‖ := by
  obtain ⟨L, hL, hLip⟩ := S.exists_lipschitz_matrixAdjointOperator
  refine ⟨⟨L, hL⟩, fun k l => ?_⟩
  let R := S.matrixAdjointOperator k - S.matrixAdjointOperator l
  refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) fun u => ?_).trans (hLip k l)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg R) (norm_nonneg u))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg R) (norm_nonneg (u i)))).mpr
    (R.le_opNorm (u i))

private theorem curvedDiff_eventually_adjoint_holder (S : YMHSetting n 𝔤 V)
    {ι : Type*} {l : Filter ι} {β : ℝ} {k : Torus2 → S.G} (hk : IsHolderGauge S β k)
    {G : ι → Torus2 → S.G}
    (hG : Tendsto (fun j => holderNormLtOne β (gaugeMatrix S k - gaugeMatrix S (G j))) l (𝓝 0)) :
    ∃ L : ℝ≥0, ∀ᶠ j in l, HolderWith L β.toNNReal (fun x => adjointOneFormOperator S (G j x)) := by
  have hβ : 0 < β := by linarith [hk.1]
  have hfin := hk.2.2.1.ne
  rw [holderNormLtOne, ite_eq_left ⟨hβ, hk.2.1⟩] at hfin
  have hMatrix := eHolderNorm_ne_top.mp (ENNReal.add_ne_top.mp hfin).2
  obtain ⟨L, hL⟩ := curvedDiff_exists_adjoint_lipschitz S
  refine ⟨L * (nnHolderNorm β.toNNReal (gaugeMatrix S k) + 1), ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hG 1 one_pos] with j hj
  rw [holderNormLtOne, ite_eq_left ⟨hβ, hk.2.1⟩] at hj
  let D := gaugeMatrix S k - gaugeMatrix S (G j)
  have hD : eHolderNorm β.toNNReal D ≤ 1 := (le_add_of_nonneg_left zero_le).trans hj
  have hDH := eHolderNorm_ne_top.mp (ne_top_of_le_ne_top ENNReal.one_ne_top hD)
  have hD₁ : HolderWith 1 β.toNNReal D := hDH.holderWith.mono (by
    rw [← ENNReal.coe_le_coe, hDH.coe_nnHolderNorm_eq_eHolderNorm, ENNReal.coe_one]
    exact hD)
  have hDneg : HolderWith 1 β.toNNReal (-D) := by simpa using hD₁.smul (-1 : ℝ)
  have hK : HolderWith (nnHolderNorm β.toNNReal (gaugeMatrix S k) + 1)
      β.toNNReal (gaugeMatrix S (G j)) := by
    rw [show gaugeMatrix S (G j) = gaugeMatrix S k + -D by dsimp [D]; abel]
    exact hMatrix.holderWith.add hDneg
  intro x y
  rw [ENNReal.coe_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul' le_rfl (hK x y))
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  simpa only [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    gaugeMatrix, YMHSetting.matrixOf] using ENNReal.ofReal_le_ofReal (hL (G j x) (G j y))

omit [FiniteDimensional ℝ 𝔤] in
private theorem curvedDiff_trace_path
    {κ T : ℝ} (hT : 0 < T) {d₀ : TestDual (OneFormVal 𝔤)}
    {f : ℝ → Torus2 → OneFormVal 𝔤} {D : ℝ → C(Torus2, OneFormVal 𝔤)}
    (hD : ∀ s ∈ Ioc 0 T, ∀ x, D s x = f s x)
    (h : ∃ W : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Icc 0 T) W ∧
      W 0 = d₀ ∧ ∀ s ∈ Ioc 0 T, IsRepresentedBy (W s) (f s)) :
    Tendsto (fun s => negHolderNorm (-κ) (torusContinuousTestDual (D s) - d₀))
      (𝓝[>] 0) (𝓝 0) := by
  have hNear : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc 0 T := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)] with s hs hs'
    exact ⟨hs, hs'.le⟩
  have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hNear.mono fun _ hs => Ioc_subset_Icc_self hs))
  obtain ⟨W, hW, hW₀, hRep⟩ := h
  have hLim := (hW.2 0 ⟨le_rfl, hT.le⟩).mono_left hFilter
  rw [hW₀] at hLim
  refine hLim.congr' ?_
  filter_upwards [hNear] with s hs
  have hRep' : IsRepresentedBy (W s) (D s) := funext (hD s hs) ▸ hRep s hs
  rw [hRep'.testDual_eq (isRepresentedBy_torusContinuousTestDual _)]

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
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  obtain ⟨hg₀, _, hgLim, hg, _, ⟨_, _, _, _, hB⟩, _⟩ := hA
  have hT := hB.1
  have hNear : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc 0 T := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)] with s hs hs'
    exact ⟨hs, hs'.le⟩
  have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hNear.mono fun _ hs => Ioc_subset_Icc_self hs))
  have hβ : 0 < 1 - κ ∧ 1 - κ < 1 := by constructor <;> linarith
  have hβcast := Real.coe_toNNReal (1 - κ) hβ.1.le
  have hgLim' := (hgLim 0 ⟨le_rfl, hT.le⟩).mono_left hFilter
  rw [hg₀] at hgLim'
  have hG : Tendsto (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S g₀ - gaugeMatrix S (g s)))
      (𝓝[>] 0) (𝓝 0) := hgLim'.congr fun s => by
    rw [← holderNormLtOne_neg hβ (gaugeMatrix S (g s) - gaugeMatrix S g₀), neg_sub]
  have hGinv : Tendsto (fun s =>
      holderNormLtOne (1 - κ) (gaugeMatrix S g₀⁻¹ - gaugeMatrix S (g s)⁻¹))
      (𝓝[>] 0) (𝓝 0) := hG.congr fun s => by
    rw [show gaugeMatrix S g₀⁻¹ - gaugeMatrix S (g s)⁻¹ =
        fun x => (gaugeMatrix S g₀ x - gaugeMatrix S (g s) x).transpose by
      funext x
      simp only [Pi.sub_apply, S.gaugeMatrix_inv_eq_transpose, Matrix.transpose_sub] ]
    exact (holderNormLtOne_matrix_transpose _).symm
  let push := fun s x => adjointOneFormOperator S (g s x) (v s x)
  have hPush := contDiffOn_adjointOneForm_lift S hg hv.1.1
  let W := curvedDiff_positiveField w (continuous_torusLift_slab hw.1.1.continuousOn)
  let F := curvedDiff_positiveField v (continuous_torusLift_slab hv.1.1.continuousOn)
  let P := curvedDiff_positiveField push (continuous_torusLift_slab hPush.continuousOn)
  have hW s (hs : s ∈ Ioc 0 T) x : W s x = w s x := curvedDiff_positiveField_apply hs x
  have hF s (hs : s ∈ Ioc 0 T) x : F s x = v s x := curvedDiff_positiveField_apply hs x
  have hP s (hs : s ∈ Ioc 0 T) x : P s x = push s x := curvedDiff_positiveField_apply hs x
  have hWlim := curvedDiff_trace_path hT hW hw.2.1
  have hFlim := curvedDiff_trace_path hT hF hv.2.1
  have hPlim : Tendsto (fun s => negHolderNorm (-κ) (w₀ - torusContinuousTestDual (P s)))
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_seq_tendsto
    intro s hs
    let σ (j : ℕ) := if s j ∈ Ioc 0 T then s j else T
    have hσ (j : ℕ) : σ j ∈ Ioc 0 T := by
      by_cases hj : s j ∈ Ioc 0 T
      · simpa only [σ, ite_eq_left hj] using hj
      · simpa only [σ, ite_eq_right hj] using (show T ∈ Ioc 0 T from ⟨hT, le_rfl⟩)
    have heq : σ =ᶠ[atTop] s := (hs.eventually hNear).mono fun j hj => ite_eq_left hj
    have hσlim := hs.congr' heq.symm
    have hGσ := hG.comp hσlim
    have hFσ : Tendsto (fun j => negHolderNorm (-κ) (v₀ - torusContinuousTestDual (F (σ j))))
        atTop (𝓝 0) := (hFlim.comp hσlim).congr fun j => by
      dsimp only [Function.comp_apply]
      rw [← negHolderNorm_neg (-κ) (v₀ - torusContinuousTestDual (F (σ j))), neg_sub]
    have hApp := hAct.2.2 (fun j => g (σ j)) (fun j => v (σ j))
      (fun j => torusContinuousTestDual (F (σ j))) (fun j => torusContinuousTestDual (P (σ j)))
      (fun j => ?_) hGσ hFσ
    · exact hApp.congr' (heq.mono fun j hj => by simp only [Function.comp_apply, hj])
    · have hS : IsSmoothGauge S (g (σ j)) :=
        contDiff_torusLift_slice (f := fun r => gaugeMatrix S (g r)) hg (hσ j)
      refine ⟨hS, contDiff_torusLift_slice hv.1.1 (hσ j), ?_, ?_⟩
      · rw [← funext (hF (σ j) (hσ j))]
        exact isRepresentedBy_torusContinuousTestDual _
      · change IsRepresentedBy _ (push (σ j))
        rw [← funext (hP (σ j) (hσ j))]
        exact isRepresentedBy_torusContinuousTestDual _
  have hErr : Tendsto (fun s => negHolderNorm (-κ) (torusContinuousTestDual (W s - P s)))
      (𝓝[>] 0) (𝓝 0) := by
    have hSum := hWlim.add hPlim
    rw [zero_add] at hSum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
      (fun _ => zero_le) fun s => ?_
    rw [map_sub, show torusContinuousTestDual (W s) - torusContinuousTestDual (P s) =
      (torusContinuousTestDual (W s) - w₀) + (w₀ - torusContinuousTestDual (P s)) by abel]
    have hw₀ := (hB.1 : 0 < T)
    obtain ⟨Wt, hWt, hWt₀, _⟩ := hw.2.1
    have hwd : IsDistribution w₀ := hWt₀ ▸ (hWt.1 0 ⟨le_rfl, hw₀.le⟩).1
    exact negHolderNorm_add_le_of_isDistribution (neg_lt_zero.mpr hκ)
      ((isDistribution_torusContinuousTestDual _).sub hwd)
      (hwd.sub (isDistribution_torusContinuousTestDual _))
  obtain ⟨M, hM⟩ := curvedDiff_eventually_adjoint_holder S (S.isHolderGauge_inv hAct.1) hGinv
  obtain ⟨D, _, hMul⟩ := exists_negHolderNorm_holderMultiplier_le
    (E := OneFormVal 𝔤) (F := OneFormVal 𝔤) hκ (β := (1 - κ).toNNReal)
    (by rw [hβcast]; linarith) (by rw [hβcast]; exact hβ.2)
  have hLim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (D * (1 + M))) hErr
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hNear, hM] with s hs hMs
  apply hMul (fun x => adjointOneFormOperator S (g s x)⁻¹) 1 M ?_ hMs
    (W s - P s) _ _ (isRepresentedBy_torusContinuousTestDual _) ?_
  · intro x
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [adjointOneFormOperator_norm_eq, one_mul]
  · have hBack (x : Torus2) :
        adjointOneFormOperator S (g s x)⁻¹ (push s x) = v s x := by
      apply PiLp.ext
      intro i
      simp only [push, adjointOneFormOperator_apply, ← S.matrixAdjointOperator_mul, inv_mul_cancel]
      apply S.ι_injective
      rw [S.iota_matrixAdjointOperator, inv_one]
      change S.matrixOf 1 * S.ι (v s x i) * S.matrixOf 1 = _
      rw [S.matrixOf_one, one_mul, mul_one]
    rw [show (fun x => adjointOneFormOperator S (g s x)⁻¹ ((W s - P s) x)) =
        ⇑(ψ s) by
      funext x
      rw [ContinuousMap.sub_apply, hW s hs, hP s hs, map_sub, hBack, hψ s hs] ]
    exact isRepresentedBy_torusContinuousTestDual _

private theorem curvedDiff_covD_lift {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u : ℝ → Torus2 → E} (hB : ContDiffOn ℝ ∞ (curvedDiff_lift B) (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (curvedDiff_lift u) (Ioc 0 T ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ ∞ (curvedDiff_lift fun s => covD act (B s) j (u s)) (Ioc 0 T ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨t, y⟩ ⟨ht, -⟩
  have ha : t / 2 < T := (half_lt_self ht.1).trans_le ht.2
  have hSub : Icc (t / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    fun _ hz => ⟨⟨(half_pos ht.1).trans_le hz.1.1, hz.1.2⟩, hz.2⟩
  have hD := contDiffOn_covD_torusLift act ha (m := (⊤ : ℕ∞))
    (hB.mono hSub) (by simpa using hu.mono hSub) j
  refine ⟨Ioi (t / 2) ×ˢ univ, isOpen_Ioi.prod isOpen_univ,
    ⟨half_lt_self ht.1, mem_univ _⟩, hD.mono ?_⟩
  exact fun _ hz => ⟨⟨hz.2.1.le, hz.1.1.2⟩, mem_univ _⟩

private theorem curvedDiff_contDiffOn_act {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Set (ℝ × (Fin 2 → ℝ))}
    {f : ℝ × (Fin 2 → ℝ) → 𝔤} {u : ℝ × (Fin 2 → ℝ) → E}
    (hf : ContDiffOn ℝ ∞ f A) (hu : ContDiffOn ℝ ∞ u A) :
    ContDiffOn ℝ ∞ (fun z => act (f z) (u z)) A :=
  act.toContinuousBilinearMap.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hf hu

private theorem curvedDiff_contDiffOn_rot (S : YMHSetting n 𝔤 V)
    {A : Set (ℝ × (Fin 2 → ℝ))} {f : ℝ × (Fin 2 → ℝ) → 𝔤}
    {u : ℝ × (Fin 2 → ℝ) → OneFormVal 𝔤}
    (hf : ContDiffOn ℝ ∞ f A) (hu : ContDiffOn ℝ ∞ u A) :
    ContDiffOn ℝ ∞ (fun z => rotBlock (S.bracket (f z)) (u z)) A := by
  have hcomp (j : Fin 2) : ContDiffOn ℝ ∞ (fun z => u z j) A :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hu
  apply (contDiffOn_piLp 2).2
  intro j
  fin_cases j
  · exact curvedDiff_contDiffOn_act S.bracket hf (hcomp 1)
  · exact (curvedDiff_contDiffOn_act S.bracket hf (hcomp 0)).neg

private theorem curvedDiff_forcing_smooth (S : YMHSetting n 𝔤 V)
    {T : ℝ} {Bs U u : ℝ → Torus2 → OneFormVal 𝔤}
    (hBs : ContDiffOn ℝ ∞ (curvedDiff_lift Bs) (Ioc 0 T ×ˢ univ))
    (hU : ContDiffOn ℝ ∞ (curvedDiff_lift U) (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (curvedDiff_lift u) (Ioc 0 T ×ˢ univ)) :
    (∀ j, ContDiffOn ℝ ∞ (curvedDiff_lift fun s => roughCurvedDifferenceFlux S (U s) (u s) j)
      (Ioc 0 T ×ˢ univ)) ∧
    ContDiffOn ℝ ∞ (curvedDiff_lift fun s => roughCurvedDifferenceLowerOrder S (Bs s) (U s) (u s))
      (Ioc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (curvedDiff_lift fun s => roughCurvedDifferenceForcing S (Bs s) (U s) (u s))
      (Ioc 0 T ×ˢ univ) := by
  let act := oneFormAct S.bracket
  have hUj (j : Fin 2) :
      ContDiffOn ℝ ∞ (curvedDiff_lift fun s x => U s x j) (Ioc 0 T ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hU
  have hD (i j : Fin 2) :
      ContDiffOn ℝ ∞ (curvedDiff_lift fun s => covD S.bracket (Bs s) i (fun y => U s y j))
        (Ioc 0 T ×ˢ univ) := curvedDiff_covD_lift S.bracket hBs (hUj j) i
  have hDiv : ContDiffOn ℝ ∞ (curvedDiff_lift fun s => backgroundCovDivergence S (Bs s) (U s))
      (Ioc 0 T ×ˢ univ) := ContDiffOn.sum fun j _ => hD j j
  have hCurl : ContDiffOn ℝ ∞ (curvedDiff_lift fun s x =>
      covariantCurl S (Bs s) (U s) x + S.bracket (U s x 0) (U s x 1)) (Ioc 0 T ×ˢ univ) :=
    ((hD 0 1).sub (hD 1 0)).add (curvedDiff_contDiffOn_act S.bracket (hUj 0) (hUj 1))
  have hAct (j : Fin 2) := curvedDiff_contDiffOn_act act (hUj j) hu
  have hFlux (j : Fin 2) :
      ContDiffOn ℝ ∞ (curvedDiff_lift fun s => roughCurvedDifferenceFlux S (U s) (u s) j)
        (Ioc 0 T ×ˢ univ) := (hAct j).const_smul _
  have hQ : ContDiffOn ℝ ∞ (curvedDiff_lift fun s x =>
      ∑ j : Fin 2, act (U s x j) (act (U s x j) (u s x))) (Ioc 0 T ×ˢ univ) :=
    ContDiffOn.sum fun j _ => curvedDiff_contDiffOn_act act (hUj j) (hAct j)
  have hLo : ContDiffOn ℝ ∞ (curvedDiff_lift fun s =>
      roughCurvedDifferenceLowerOrder S (Bs s) (U s) (u s)) (Ioc 0 T ×ˢ univ) :=
    (((curvedDiff_contDiffOn_act act hDiv hu).const_smul (2 : ℝ)).neg.add hQ).add
      ((curvedDiff_contDiffOn_rot S hCurl hu).const_smul (2 : ℝ))
  have hFluxDiv : ContDiffOn ℝ ∞ (curvedDiff_lift fun s x =>
      ∑ j : Fin 2, covD act (Bs s) j (roughCurvedDifferenceFlux S (U s) (u s) j) x)
      (Ioc 0 T ×ˢ univ) :=
    ContDiffOn.sum fun j _ => curvedDiff_covD_lift act hBs (hFlux j) j
  exact ⟨hFlux, hLo, hFluxDiv.add hLo⟩

private theorem curvedDiff_continuousOn_curvedGenerator (S : YMHSetting n 𝔤 V)
    {T : ℝ} (hT : 0 < T) {Bs u : ℝ → Torus2 → OneFormVal 𝔤}
    (hBs : ContDiffOn ℝ ∞ (curvedDiff_lift Bs) (Icc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (curvedDiff_lift u) (Ioc 0 T ×ˢ univ)) :
    Continuous (fun p : Ioc 0 T × Torus2 => covLapCurv S S.bracket (Bs p.1) (u p.1) p.2) := by
  let act := oneFormAct S.bracket
  have hBs' := hBs.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hLap : ContDiffOn ℝ ∞ (curvedDiff_lift fun s => covLap act (Bs s) (u s))
      (Ioc 0 T ×ˢ univ) :=
    ContDiffOn.sum fun j _ => curvedDiff_covD_lift act hBs'
      (curvedDiff_covD_lift act hBs' hu j) j
  have hF := (contDiffOn_curvature_torusLift S hT (m := (⊤ : ℕ∞))
    (by simpa using hBs) 0 1).mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hP := (curvedDiff_contDiffOn_rot S hF hu).const_smul (2 : ℝ)
  let gen (s : ℝ) (x : Torus2) := covLap act (Bs s) (u s) x +
    (2 : ℝ) • rotBlock (S.bracket (curvature S (Bs s) x 0 1)) (u s x)
  exact (continuous_torusLift_slab (f := gen) (hLap.add hP).continuousOn).congr fun p => by
    have hBs₁ : ContDiff ℝ 1 (Bs p.1 ∘ torusProj) :=
      (contDiff_torusLift_slice hBs' p.1.property).of_le (by simp)
    have hu₂ : ContDiff ℝ 2 (u p.1 ∘ torusProj) :=
      (contDiff_torusLift_slice hu p.1.property).of_le (by simp)
    change gen p.1 p.2 = covLapCurv S S.bracket (Bs p.1) (u p.1) p.2
    rw [covLapCurv, ← covLap_oneFormAct_eq_covLapOneForm S.bracket hBs₁ hu₂, curvAct_eq_rotBlock]

private theorem curvedDiff_hasDerivWithinAt_field {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {u D : ℝ → C(Torus2, E)}
    (hu : ContinuousOn u (Ioc 0 T)) (hD : ContinuousOn D (Ioc 0 T))
    (heq : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => u r x) (D s x) s)
    {t : ℝ} (ht : t ∈ Ioc 0 T) : HasDerivWithinAt u (D t) (Ioc 0 T) t := by
  let a := t / 2
  have hat : a < t := half_lt_self ht.1
  have haT : a ≤ T := hat.le.trans ht.2
  have hSub : Icc a T ⊆ Ioc 0 T := fun _ hs => ⟨(half_pos ht.1).trans_le hs.1, hs.2⟩
  let Dext := fun r => D (Set.projIcc a T haT r)
  have hDc : Continuous Dext := (hD.mono hSub).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun _ => Subtype.property _)
  have hExt {s : ℝ} (hs : s ∈ Icc a T) : Dext s = D s := by
    simp only [Dext, projIcc_of_mem haT hs]
  have hDeriv := (intervalIntegral.integral_hasDerivAt_right (hDc.intervalIntegrable a t)
    hDc.stronglyMeasurable.stronglyMeasurableAtFilter hDc.continuousAt).const_add (u a)
  rw [hExt ⟨hat.le, ht.2⟩] at hDeriv
  refine hDeriv.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat)] with r hr har
  ext x
  let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
  have hI : Icc a r ⊆ Ioc 0 T := (Icc_subset_Icc_right hr.2).trans hSub
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le har.le
    (ev.continuous.comp_continuousOn (hu.mono hI)) (fun s hs => by
      change HasDerivAt (fun q => u q x) (Dext s x) s
      rw [hExt ⟨hs.1.le, hs.2.le.trans hr.2⟩]
      exact heq s ⟨(half_pos ht.1).trans hs.1, hs.2.trans_le hr.2⟩ x)
    ((ev.continuous.comp hDc).intervalIntegrable a r)
  change (∫ s in a..r, ev (Dext s)) = _ at hi
  rw [ev.intervalIntegral_comp_comm (hDc.intervalIntegrable a r)] at hi
  change u r x = u a x + ev (∫ s in a..r, Dext s)
  rw [hi]
  change u r x = u a x + (u r x - u a x)
  abel

private theorem curvedDiff_continuousOn_uncurry {E : Type*} [TopologicalSpace E]
    {T : ℝ} {f : ℝ → Torus2 → E}
    (h : Continuous (fun p : Ioc 0 T × Torus2 => f p.1 p.2)) :
    ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let X := ↑(Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2))
  have h₁ : Continuous (fun p : X => (⟨p.1.1, p.2.1⟩ : Ioc (0 : ℝ) T)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have h₂ : Continuous (fun p : X => p.1.2) := continuous_snd.comp continuous_subtype_val
  exact h.comp (h₁.prodMk h₂)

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
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  let pull := fun s y => adjointOneFormOperator S (g s y)⁻¹ (w s y)
  let ψ := pull - v
  let F := fun s => roughCurvedDifferenceForcing S (Bs s) (U s) (pull s)
  let P := fun s => covLapCurv S S.bracket (Bs s) (ψ s)
  have hEq := roughCurvedDifference_classical S hA hBs hv hw
  obtain ⟨_, _, _, hg, _, _, hU, _⟩ := hA
  have hPull : ContDiffOn ℝ ∞ (curvedDiff_lift pull) (Ioc 0 T ×ˢ univ) :=
    curvedDiff_pull_smooth S (g := g) hg hw.1.1
  have hFs := (curvedDiff_forcing_smooth S
    (hBs.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)) hU hPull).2.2
  have hF := continuous_torusLift_slab (f := F) hFs.continuousOn
  have hP := curvedDiff_continuousOn_curvedGenerator S (ht.1.trans_le ht.2) hBs.1 (u := ψ) hEq.1
  let G := curvedDiff_positiveField (P + F) (hP.add hF)
  let W := curvedDiff_positiveField ψ (continuous_torusLift_slab (f := ψ) hEq.1.continuousOn)
  have hD := curvedDiff_hasDerivWithinAt_field
    (u := W) (D := G) (curvedDiff_positiveField_continuousOn _)
    (curvedDiff_positiveField_continuousOn _) (fun s hs y => by
      rw [curvedDiff_positiveField_apply (Ioo_subset_Ioc_self hs)]
      have hd := hEq.2 s (by simpa only [interior_Ioc] using hs) y
      apply hd.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact curvedDiff_positiveField_apply (Ioo_subset_Ioc_self hr) y) ht
  have he := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt t hD
  change HasDerivWithinAt (fun s => W s x) (G t x) (Ioc 0 T) t at he
  rw [curvedDiff_positiveField_apply ht] at he
  exact he.congr_of_mem (fun _ hs => (curvedDiff_positiveField_apply hs x).symm) ht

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
  obtain ⟨_, _, _, hg, _, _, hU, _⟩ := hA
  have hp := curvedDiff_pull_smooth S (g := g) hg hw.1.1
  obtain ⟨hFlux, hLo, _⟩ := curvedDiff_forcing_smooth S
    (u := fun t x => adjointOneFormOperator S (g t x)⁻¹ (w t x))
    (hBs.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)) hU hp
  let f (s : ℝ) := roughCurvedDifferenceLowerOrder S (Bs s) (U s)
    (fun x => adjointOneFormOperator S (g s x)⁻¹ (w s x))
  exact ⟨hFlux, curvedDiff_continuousOn_uncurry (f := f)
    (continuous_torusLift_slab (f := f) hLo.continuousOn)⟩

private theorem curvedDiff_rawNorm_integrable {E : Type*} [NormedAddCommGroup E]
    {T a M : ℝ} (hT : 0 < T) (ha : -1 < a) {G : ℝ → C(Torus2, E)}
    (hc : ContinuousOn G (Ioc 0 T))
    (hG : ∀ s ∈ Ioc 0 T, ‖G s‖ ≤ M * s ^ a) :
    IntervalIntegrable (fun s => ‖G s‖) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  have hPow : IntervalIntegrable (fun s : ℝ => M * s ^ a) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' ha).const_mul M
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at hPow
  refine hPow.mono' (hc.norm.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (G s))] using hG s hs

private theorem curvedDiff_duhamel_of_raw_bound (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {Bs B U L v w : ℝ → Torus2 → OneFormVal 𝔤}
    {u₀ v₀ w₀ : TestDual (OneFormVal 𝔤)} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hAct : IsRoughAdjointOneFormAction S κ g₀ v₀ w₀)
    (hv : IsCovHeatPropagationCurv S S.bracket κ T Bs v₀ v)
    (hw : IsCovHeatPropagationCurv S S.bracket κ T B w₀ w)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T Bs q) {M : ℝ} (hM : 0 ≤ M)
    (hRaw : ∀ s ∈ Ioc 0 T, ∀ x, ‖roughCurvedDifferenceForcing S (Bs s) (U s)
      (fun y => adjointOneFormOperator S (g s y)⁻¹ (w s y)) x‖ ≤ M * s ^ (-1 / 2 - κ)) :
    let pull := fun t x => adjointOneFormOperator S (g t x)⁻¹ (w t x)
    ∃ G : ℝ → C(Torus2, OneFormVal 𝔤), ContinuousOn G (Ioc 0 T) ∧
      IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
      (∀ s ∈ Ioc 0 T, ∀ y, G s y = roughCurvedDifferenceForcing S (Bs s) (U s) (pull s) y) ∧
      ∀ t ∈ Ioc 0 T, ∀ x, pull t x - v t x =
        ∫ s in 0..t, ∫ y, q s y t x (roughCurvedDifferenceForcing S (Bs s) (U s) (pull s) y) := by
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  let pull := fun t x => adjointOneFormOperator S (g t x)⁻¹ (w t x)
  let ψ := pull - v
  let F := fun s => roughCurvedDifferenceForcing S (Bs s) (U s) (pull s)
  let P := fun s => covLapCurv S S.bracket (Bs s) (ψ s)
  have hEq := roughCurvedDifference_classical S hA hBs hv hw
  have hTr := roughCurvedDifference_zeroTrace S hκ hκ' hA hAct hv hw
  obtain ⟨_, _, _, hg, _, ⟨_, _, _, _, hB⟩, hU, _⟩ := hA
  have hT := hB.1
  have hPull : ContDiffOn ℝ ∞ (curvedDiff_lift pull) (Ioc 0 T ×ˢ univ) :=
    curvedDiff_pull_smooth S (g := g) hg hw.1.1
  have hF := (curvedDiff_forcing_smooth S
    (hBs.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)) hU hPull).2.2
  let G := curvedDiff_positiveField F (continuous_torusLift_slab (f := F) hF.continuousOn)
  let Vc := curvedDiff_positiveField ψ (continuous_torusLift_slab (f := ψ) hEq.1.continuousOn)
  let Q := curvedDiff_positiveField P (curvedDiff_continuousOn_curvedGenerator
    S hT hBs.1 (u := ψ) hEq.1)
  have hG s (hs : s ∈ Ioc 0 T) x : G s x = F s x := curvedDiff_positiveField_apply hs x
  have hV s (hs : s ∈ Ioc 0 T) x : Vc s x = ψ s x := curvedDiff_positiveField_apply hs x
  have hQ s (hs : s ∈ Ioc 0 T) x : Q s x = P s x := curvedDiff_positiveField_apply hs x
  have hGc : ContinuousOn G (Ioc 0 T) := curvedDiff_positiveField_continuousOn _
  have hVc : ContinuousOn Vc (Ioc 0 T) := curvedDiff_positiveField_continuousOn _
  have hQc : ContinuousOn Q (Ioc 0 T) := curvedDiff_positiveField_continuousOn _
  have hGI := curvedDiff_rawNorm_integrable hT (show -1 < -1 / 2 - κ by linarith) hGc
    fun s hs => (ContinuousMap.norm_le _ (mul_nonneg hM (Real.rpow_nonneg hs.1.le _))).2
      fun x => by rw [hG s hs x]; exact hRaw s hs x
  have hTr' := hTr Vc hV
  have hEq' (s : ℝ) (hs : s ∈ Ioo 0 T) (x : Torus2) :
      HasDerivAt (fun r => Vc r x) ((Q s + G s) x) s := by
    have hs' := Ioo_subset_Ioc_self hs
    have hd := hEq.2 s (by simpa only [interior_Ioc] using hs) x
    change HasDerivAt (fun r => ψ r x) (P s x + F s x) s at hd
    rw [ContinuousMap.add_apply, hQ s hs' x, hG s hs' x]
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact hV r (Ioo_subset_Ioc_self hr) x
  have hD t (ht : t ∈ Ioo 0 T) : HasDerivAt Vc (Q t + G t) t :=
    (curvedDiff_hasDerivWithinAt_field hVc (hQc.add hGc) hEq' (Ioo_subset_Ioc_self ht)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp (by simpa only [interior_Ioc] using ht))
  refine ⟨G, hGc, hGI, hG, ?_⟩
  intro t ht x
  have hSub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hGI' := hGI.mono_set (show [[(0 : ℝ), t]] ⊆ [[0, T]] by
    rw [uIcc_of_le ht.1.le, uIcc_of_le hT.le]
    exact Icc_subset_Icc_right ht.2)
  have h := covariantCurvature_eq_duhamel_of_zero_negHolderTrace S S.bracket S.inner_bracket_left
    hκ (by linarith) ht.1 ht.2 hBs hq Vc G (hVc.mono hSub)
    (fun s => torusContinuousTestDual (Vc s))
    (fun s _ => isRepresentedBy_torusContinuousTestDual (Vc s)) hTr' (hGc.mono hSub) hGI'
    (fun s hs => by
      rw [show (Vc s : Torus2 → OneFormVal 𝔤) = ψ s from
        funext (hV s (hSub (Ioo_subset_Ioc_self hs)))]
      exact (contDiff_torusLift_slice hEq.1 (hSub (Ioo_subset_Ioc_self hs))).of_le (by simp))
    (fun s hs => by
      have hs' := Ioo_subset_Ioo_right ht.2 hs
      refine ⟨Q s, hD s hs', fun y => ?_⟩
      rw [hQ s (Ioo_subset_Ioc_self hs') y,
        show (Vc s : Torus2 → OneFormVal 𝔤) = ψ s from
          funext (hV s (Ioo_subset_Ioc_self hs'))]) x
  rw [hV t ht x] at h
  refine h.trans (intervalIntegral.integral_congr_Ioo_of_le ht.1.le fun s hs => ?_)
  exact integral_congr_ae (Eventually.of_forall fun y =>
    congrArg (q s y t x) (hG s (hSub (Ioo_subset_Ioc_self hs)) y))

private theorem curvedDiff_norm_gradEntry_le (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) (i j : Fin 2) :
    ‖covD S.bracket B i (fun y => u y j) x‖ ≤
      ‖covariantGradientOneForm S.bracket B u x‖ :=
  (PiLp.norm_apply_le (covariantGradientOneForm S.bracket B u x j) i).trans
    (PiLp.norm_apply_le (covariantGradientOneForm S.bracket B u x) j)

private theorem curvedDiff_unweight {t e C M : ℝ} (ht : 0 < t) (h : t ^ e * M ≤ C) :
    M ≤ C * t ^ (-e) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht e)).2 (by simpa only [mul_comm] using h)

private theorem curvedDiff_perturbation_bound (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} (hκ : 0 ≤ κ) (hT₁ : T ≤ 1)
    {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
    {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ t ∈ Ioc 0 T, ∀ x,
      ‖U t x‖ ≤ J * t ^ (-(κ / 2)) ∧
      ∀ i j : Fin 2, ‖covD S.bracket (Bs t) i (fun y => U t y j) x‖ ≤ J * t ^ (-((1 + κ) / 2)) := by
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, hB⟩, hU, _, hL, hR, _⟩ := hA
  have hT := hB.1
  let N := ENNReal.ofReal (C * K ^ 2 * T ^ ((1 - κ) / 2)) * gronwallPertLoss S C₀ T Bs 2
  have hN : N ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (gronwallPertLoss_ne_top_of_isYMFlowOn S hT hBs)
  have hR' := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S hκ hT₁
    ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hN]; exact hR T ⟨hT, le_rfl⟩)
  obtain ⟨CG, _, _, _, hJets⟩ :=
    exists_weighted_jetBounds_fullSlab_of_isCovHeatPropagationCurv (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨A, hA₀, hJet⟩ := hJets S hκ hT hT₁ hBs hL
  let D := CG * (2 : ℝ) ^ (κ / 2) * curvatureHeatGradientFactor S S.bracket Bs 0 T * A
  let J := N.toReal + max A D
  have hJ : 0 ≤ J := add_nonneg ENNReal.toReal_nonneg (hA₀.trans (le_max_left _ _))
  refine ⟨J, hJ, fun t ht x => ⟨?_, ?_⟩⟩
  · apply curvedDiff_unweight ht.1
    have h : ‖U t x‖ ≤ ‖(U - L) t x‖ + ‖L t x‖ := by
      simpa only [Pi.sub_apply, sub_add_cancel] using norm_add_le (U t x - L t x) (L t x)
    have hPow : 0 ≤ t ^ (κ / 2) := Real.rpow_nonneg ht.1.le _
    calc
      _ ≤ t ^ (κ / 2) * (‖(U - L) t x‖ + ‖L t x‖) := mul_le_mul_of_nonneg_left h hPow
      _ = t ^ (κ / 2) * ‖(U - L) t x‖ + t ^ (κ / 2) * ‖L t x‖ := mul_add _ _ _
      _ ≤ J := add_le_add (hR' t ht x).1 ((hJet t ht x).1.trans (le_max_left _ _))
  · intro i j
    apply curvedDiff_unweight ht.1
    let R := U - L
    have hl : ContDiff ℝ 1 ((fun y => L t y j) ∘ torusProj) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp
        ((contDiff_torusLift_slice hL.1.1 ht).of_le (by simp))
    have hu : ContDiff ℝ 1 ((fun y => U t y j) ∘ torusProj) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp
        ((contDiff_torusLift_slice hU ht).of_le (by simp))
    have hsplit : covD S.bracket (Bs t) i (fun y => U t y j) x =
        covD S.bracket (Bs t) i (fun y => R t y j) x +
          covD S.bracket (Bs t) i (fun y => L t y j) x := by
      rw [← covD_add_of_differentiable S.bracket (Bs t) (u := fun y => R t y j)
        (v := fun y => L t y j)
        ((hu.sub hl).differentiable (by simp)) (hl.differentiable (by simp)) i x]
      congr 1
      funext y
      exact (sub_add_cancel (U t y j) (L t y j)).symm
    rw [hsplit]
    let e := (1 + κ) / 2
    have hPow := Real.rpow_nonneg ht.1.le e
    calc
      _ ≤ t ^ e * (‖covD S.bracket (Bs t) i (fun y => R t y j) x‖ +
          ‖covD S.bracket (Bs t) i (fun y => L t y j) x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hPow
      _ ≤ t ^ e * (‖covariantGradientOneForm S.bracket (Bs t) (R t) x‖ +
          ‖covariantGradientOneForm S.bracket (Bs t) (L t) x‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (curvedDiff_norm_gradEntry_le S _ _ x i j)
          (curvedDiff_norm_gradEntry_le S _ _ x i j)) hPow
      _ ≤ J := by
        rw [mul_add]
        exact add_le_add (hR' t ht x).2.1 ((hJet t ht x).2.1.trans (le_max_right _ _))

private theorem curvedDiff_norm_rot_le (S : YMHSetting n 𝔤 V) (X : 𝔤) (u : OneFormVal 𝔤) :
    ‖rotBlock (S.bracket X) u‖ ≤ ‖S.bracket.toContinuousBilinearMap‖ * ‖X‖ * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact norm_sq_rotBlock_le (fun y => S.bracket.toContinuousBilinearMap.le_opNorm₂ X y) u

private theorem curvedDiff_forcing_eq_on_gaugedConnection (S : YMHSetting n 𝔤 V)
    {A U u : Torus2 → OneFormVal 𝔤}
    (hU : ContDiff ℝ 1 (U ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj)) (x : Torus2) :
    let act := oneFormAct S.bracket
    roughCurvedDifferenceForcing S A U u x =
      (∑ j : Fin 2, ((2 : ℝ) • act (U x j) (covD act (A + U) j u x) -
        act (U x j) (act (U x j) (u x)))) +
      (2 : ℝ) • rotBlock (S.bracket (covariantCurl S A U x + S.bracket (U x 0) (U x 1))) (u x) := by
  let act := oneFormAct S.bracket
  have hD (j : Fin 2) := covD_act_apply S act (oneFormAct_bracket S S.bracket S.bracket_act) A
    (φ := fun y => U y j) (ψ := u)
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp
      (hU.differentiable (by simp))) (hu.differentiable (by simp)) j x
  have hSum : act (backgroundCovDivergence S A U x) (u x) =
      ∑ j : Fin 2, act (covD S.bracket A j (fun y => U y j) x) (u x) := by
    simp only [backgroundCovDivergence, map_sum, LinearMap.sum_apply]
  dsimp only [act] at hD hSum
  dsimp only
  simp only [roughCurvedDifferenceForcing, roughCurvedDifferenceLowerOrder,
    curvedDiff_covD_flux S hU hu, hSum, hD, covD_add_connection,
    map_add, smul_add, two_smul, Fin.sum_univ_two]
  abel

private theorem curvedDiff_enorm_le_eLpNorm_top {E : Type*} [NormedAddCommGroup E]
    {f : Torus2 → E} (hf : Continuous f) (x : Torus2) : ‖f x‖ₑ ≤ eLpNorm f ⊤ volume := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  have hClosed : IsClosed {y : Torus2 | ‖f y‖ₑ ≤ eLpNormEssSup f volume} :=
    isClosed_le hf.enorm continuous_const
  have hAE : {y : Torus2 | ‖f y‖ₑ ≤ eLpNormEssSup f volume} =ᵐ[(volume : Measure Torus2)]
      univ := (ae_le_eLpNormEssSup (f := f) (μ := volume)).mono fun _ hy =>
    propext (iff_true_intro hy)
  change x ∈ {y : Torus2 | ‖f y‖ₑ ≤ eLpNormEssSup f volume}
  rw [hClosed.ae_eq_univ_iff_eq.mp hAE]
  exact mem_univ _

private theorem curvedDiff_iSup_norm_continuousOn {E : Type*} [NormedAddCommGroup E]
    {I : Set ℝ} {f : ℝ → Torus2 → E}
    (hf : Continuous (fun p : I × Torus2 => f p.1 p.2)) :
    ContinuousOn (fun r => ⨆ x, ‖f r x‖) I := by
  let F : C(I × Torus2, E) := ⟨_, hf⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact F.curry.continuous.norm.congr fun r => (F.curry r).norm_eq_iSup_norm

private theorem curvedDiff_midpointFactor_bound (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT₁ : T ≤ 1) (hCK : 0 ≤ C * K)
    {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
    {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ t ∈ Ioc 0 T, curvatureHeatGradientFactor S S.bracket B (t / 2) t ≤ H := by
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, hB⟩, _, _, _, _, hBounds, _⟩ := hA
  let J := C * K
  have hJ : 0 ≤ J := hCK
  let c := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain ⟨M, N, hM, hN, hRef⟩ := exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S hB.1 hBs
  let F (A : ℝ → Torus2 → OneFormVal 𝔤) (s : ℝ) (x : Torus2) := curvature S (A s) x 0 1
  let D (A : ℝ → Torus2 → OneFormVal 𝔤) (i : Fin 2) (s : ℝ) :=
    covD S.bracket (A s) i (F A s)
  have hRefF s (hs : s ∈ Ioc 0 T) x : ‖F Bs s x‖ ≤ M := by
    simpa only [F, twoFormNorm_curvature_eq_norm] using (hRef s (Ioc_subset_Icc_self hs) x).1
  have hRefD i s (hs : s ∈ Ioc 0 T) x : ‖D Bs i s x‖ ≤ N := by
    have hd := (hRef s (Ioc_subset_Icc_self hs) x).2
    fin_cases i
    · change ‖covD S.bracket (Bs s) 0 (F Bs s) x‖ ≤ N
      simpa only [F, covDivCurvature_apply_one, norm_neg] using
        (PiLp.norm_apply_le (covDivCurvature S (Bs s) x) (1 : Fin 2)).trans hd
    · change ‖covD S.bracket (Bs s) 1 (F Bs s) x‖ ≤ N
      simpa only [F, covDivCurvature_apply_zero] using
        (PiLp.norm_apply_le (covDivCurvature S (Bs s) x) (0 : Fin 2)).trans hd
  have hFC {A : ℝ → Torus2 → OneFormVal 𝔤} {s : ℝ}
      (h : ContDiff ℝ ∞ (A s ∘ torusProj)) : ContDiff ℝ ∞ (F A s ∘ torusProj) :=
    contDiff_curvature S (by simpa only [ENat.coe_top_add_one] using h) 0 1
  have hDC {A : ℝ → Torus2 → OneFormVal 𝔤} {s : ℝ}
      (h : ContDiff ℝ ∞ (A s ∘ torusProj)) (i : Fin 2) : Continuous (D A i s) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_covD_comp_torusProj S.bracket h (by
        simpa only [ENat.coe_top_add_one] using hFC h) i).continuous
  have hPow {r a b : ℝ} (hr : r ∈ Ioc 0 T) (hab : a ≤ b) : r ^ b ≤ r ^ a :=
    Real.rpow_le_rpow_of_exponent_ge hr.1 (hr.2.trans hT₁) hab
  have hFbound r (hr : r ∈ Ioc 0 T) x : ‖F B r x‖ ≤ (M + 2 * J) * r ^ (-1 : ℝ) := by
    have hBs₁ := contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self hr)
    have hBr := contDiff_torusLift_slice hB.2.1.1 hr
    have hF0 : eLpNorm (F Bs r) ⊤ volume ≤ ENNReal.ofReal M := by
      rw [eLpNorm_exponent_top
        (continuous_of_continuous_comp_torusProj (hFC hBs₁).continuous).aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (hRefF r hr))
    have hr₀ := hr.1
    have hErr : 0 ≤ J * r ^ (-(κ / 2)) * (r ^ (-(1 / 2 : ℝ)) + 1) := by positivity
    have hh : ‖F B r x‖ₑ ≤ ENNReal.ofReal M +
        ENNReal.ofReal (J * r ^ (-(κ / 2)) * (r ^ (-(1 / 2 : ℝ)) + 1)) :=
      (curvedDiff_enorm_le_eLpNorm_top
      (continuous_of_continuous_comp_torusProj (hFC hBr).continuous) x).trans
      ((hBounds r hr ⊤ (.inr rfl)).1.trans (add_le_add_left hF0 _))
    rw [← ofReal_norm, ← ENNReal.ofReal_add hM hErr] at hh
    have h1 : (1 : ℝ) ≤ r ^ (-1 : ℝ) := by
      simpa only [Real.rpow_zero] using hPow (a := -1) (b := 0) hr (by norm_num)
    refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg hM hErr)).mp hh |>.trans ?_
    rw [mul_add, mul_one, mul_assoc J, ← Real.rpow_add hr.1]
    have h2 := mul_le_mul_of_nonneg_left (hPow hr (by linarith : -1 ≤ -(κ / 2) + -(1 / 2))) hCK
    have h3 := mul_le_mul_of_nonneg_left (hPow hr (by linarith : -1 ≤ -(κ / 2))) hCK
    have h4 := mul_le_mul_of_nonneg_left h1 hM
    linarith only [h2, h3, h4]
  have hDbound r (hr : r ∈ Ioc 0 T) i x :
      ‖D B i r x‖ ≤ (2 * N + J * (1 + M)) * r ^ (-(3 / 2 : ℝ)) := by
    have hBs₁ := contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self hr)
    have hBr := contDiff_torusLift_slice hB.2.1.1 hr
    have hD0 (j : Fin 2) : eLpNorm (D Bs j r) ⊤ volume ≤ ENNReal.ofReal N := by
      rw [eLpNorm_exponent_top (hDC hBs₁ j).aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (hRefD j r hr))
    have hF0 : eLpNorm (F Bs r) ⊤ volume ≤ ENNReal.ofReal M := by
      rw [eLpNorm_exponent_top
        (continuous_of_continuous_comp_torusProj (hFC hBs₁).continuous).aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (hRefF r hr))
    have hN0 : (∑ j : Fin 2, eLpNorm (D Bs j r) ⊤ volume) ≤ ENNReal.ofReal (2 * N) := by
      conv_rhs => rw [two_mul, ENNReal.ofReal_add hN hN]
      rw [Fin.sum_univ_two]
      exact add_le_add (hD0 _) (hD0 _)
    have hh : ‖D B i r x‖ₑ ≤ ENNReal.ofReal (2 * N) +
        ENNReal.ofReal (J * r ^ (-(κ / 2))) *
          (ENNReal.ofReal (r ^ (-1 : ℝ)) + ENNReal.ofReal M) :=
      (curvedDiff_enorm_le_eLpNorm_top (hDC hBr i) x).trans
      ((Finset.single_le_sum (f := fun j : Fin 2 => eLpNorm (D B j r) ⊤ volume)
        (fun _ _ => zero_le) (Finset.mem_univ i)).trans ((hBounds r hr ⊤ (.inr rfl)).2.trans
        (add_le_add hN0 (mul_le_mul' le_rfl (add_le_add_right hF0 _)))))
    have hr₀ := hr.1
    have hJ' : 0 ≤ J * r ^ (-(κ / 2)) := by positivity
    rw [← ofReal_norm, ← ENNReal.ofReal_add (Real.rpow_nonneg hr.1.le _) hM,
      ← ENNReal.ofReal_mul hJ', ← ENNReal.ofReal_add (by positivity) (by positivity)] at hh
    have h1 : (1 : ℝ) ≤ r ^ (-(3 / 2 : ℝ)) := by
      simpa only [Real.rpow_zero] using hPow (a := -(3 / 2)) (b := 0) hr (by norm_num)
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh |>.trans ?_
    rw [mul_add, mul_assoc J, ← Real.rpow_add hr.1]
    have h2 := mul_le_mul_of_nonneg_left
      (hPow hr (by linarith : -(3 / 2) ≤ -(κ / 2) + (-1 : ℝ))) hCK
    have h3 := mul_le_mul_of_nonneg_left
      (hPow hr (by linarith : -(3 / 2) ≤ -(κ / 2))) (mul_nonneg hCK hM)
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * N)
    linarith only [h2, h3, h4]
  let P (s : ℝ) := ⨆ x, ‖curvatureHeatPotential S S.bracket (B s) x‖
  let Q (s : ℝ) := ⨆ x, ‖covariantGradient S.bracket (B s) (F B s) x‖
  let H₀ := c * (M + 2 * J)
  let H₁ := 2 * c * (2 * N + J * (1 + M))
  have hH₁ : 0 ≤ H₁ := by dsimp [H₁, c]; positivity
  refine ⟨Real.exp (2 * H₀) * (1 + H₁), by positivity, fun t ht => ?_⟩
  let a := t / 2
  have ha : 0 < a := half_pos ht.1
  have hat : a < t := half_lt_self ht.1
  have hSub : Icc a t ⊆ Ioc 0 T := fun _ hr => ⟨ha.trans_le hr.1, hr.2.trans ht.2⟩
  have hBsub := hB.2.1.1.mono (Set.prod_mono hSub Subset.rfl)
  have hCurv (i j : Fin 2) :
      ContDiffOn ℝ ∞ (curvedDiff_lift fun s x => curvature S (B s) x i j) (Icc a t ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hat (m := (⊤ : ℕ∞)) (by simpa using hBsub) i j
  have hP : ContinuousOn P (Icc a t) := by
    apply curvedDiff_iSup_norm_continuousOn (f := fun s => curvatureHeatPotential S S.bracket (B s))
    have hF (i j : Fin 2) : Continuous (fun p : Icc a t × Torus2 => curvature S (B p.1) p.2 i j) :=
      continuous_torusLift_slab (f := fun r x => curvature S (B r) x i j) (hCurv i j).continuousOn
    exact ((curvatureHeatAction S.bracket).continuous.comp
      (continuous_pi fun i => continuous_pi (hF i))).const_smul (2 : ℝ)
  have hQ : ContinuousOn Q (Icc a t) := by
    apply curvedDiff_iSup_norm_continuousOn
      (f := fun s => covariantGradient S.bracket (B s) (F B s))
    have hD (i : Fin 2) : Continuous (fun p : Icc a t × Torus2 => D B i p.1 p.2) :=
      continuous_torusLift_slab (f := D B i) (contDiffOn_covD_torusLift S.bracket hat (m := 0)
        (hBsub.of_le (by simp)) ((hCurv 0 1).of_le (by simp)) i).continuousOn
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
      (continuous_pi hD)
  have hPa : (∫ s in a..t, P s) ≤ H₀ := by
    have hConst : (t - a) * (H₀ * a ^ (-1 : ℝ)) = H₀ := by
      rw [show t - a = a by dsimp [a]; ring, Real.rpow_neg_one]
      field_simp
    conv_rhs => rw [← hConst, ← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on hat.le (hP.intervalIntegrable_of_Icc hat.le)
      (intervalIntegrable_const) fun r hr => ciSup_le fun x => ?_
    exact (norm_curvatureHeatPotential_bracket_le S (B r) x).trans (by
      change c * ‖F B r x‖ ≤ (c * (M + 2 * J)) * a ^ (-1 : ℝ)
      conv_rhs => rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hFbound r (hSub hr) x).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ha hr.1 (by norm_num)) (by positivity)))
        hc)
  have hQa : weightedCurvatureGradient01L1 S S.bracket B a t ≤ H₁ := by
    have ha' : a ^ (1 / 2 : ℝ) * a ^ (-(3 / 2 : ℝ)) = a⁻¹ := by
      rw [← Real.rpow_add ha, show (1 / 2 : ℝ) + -(3 / 2) = -1 by norm_num, Real.rpow_neg_one]
    have hConst : (t - a) * (H₁ * a⁻¹) = H₁ := by
      rw [show t - a = a by dsimp [a]; ring]
      field_simp
    unfold weightedCurvatureGradient01L1
    conv_rhs => rw [← hConst, ← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on hat.le
      ((((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn).mul
        (hQ.const_mul c)).intervalIntegrable_of_Icc hat.le)
      (intervalIntegrable_const) fun r hr => ?_
    have hGrad : Q r ≤ 2 * ((2 * N + J * (1 + M)) * a ^ (-(3 / 2 : ℝ))) := by
      apply ciSup_le
      intro x
      have hDir i := (hDbound r (hSub hr) i x).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ha hr.1 (by norm_num)) (by positivity))
      let m := (2 * N + J * (1 + M)) * a ^ (-(3 / 2 : ℝ))
      have hm : 0 ≤ m := by dsimp [m]; positivity
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have h₀ : ‖D B 0 r x‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hDir 0) 2
      have h₁ : ‖D B 1 r x‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hDir 1) 2
      change ‖D B 0 r x‖ ^ 2 + ‖D B 1 r x‖ ^ 2 ≤ (2 * m) ^ 2
      nlinarith only [h₀, h₁, sq_nonneg m]
    have hSqrt : Real.sqrt (r - a) ≤ a ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      apply Real.sqrt_le_sqrt
      dsimp only [a] at *
      linarith [hr.2]
    calc
      _ ≤ a ^ (1 / 2 : ℝ) * (c * (2 * ((2 * N + J * (1 + M)) * a ^ (-(3 / 2 : ℝ))))) :=
        mul_le_mul hSqrt (mul_le_mul_of_nonneg_left hGrad hc)
          (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
          (Real.rpow_nonneg ha.le _)
      _ = H₁ * a⁻¹ := by rw [← ha']; dsimp [H₁]; ring
  unfold curvatureHeatGradientFactor
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hPa (by norm_num)))
    (add_le_add le_rfl hQa) (by
      have h : 0 ≤ weightedCurvatureGradient01L1 S S.bracket B a t :=
        intervalIntegral.integral_nonneg hat.le fun r _ => by
          exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
            (Real.iSup_nonneg fun _ => norm_nonneg _))
      linarith) (Real.exp_nonneg _)

private theorem curvedDiff_covD_component (S : YMHSetting n 𝔤 V)
    {B u : Torus2 → OneFormVal 𝔤} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (i j : Fin 2) (x : Torus2) :
    covD (oneFormAct S.bracket) B i u x j = covD S.bracket B i (fun y => u y j) x := by
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  have hd := hu.differentiable (by simp) z
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hd' := p.hasFDerivAt.comp z hd.hasFDerivAt
  change HasFDerivAt ((fun y => u y j) ∘ torusProj) _ z at hd'
  change torusPartial i u (torusProj z) j + _ = torusPartial i (fun y => u y j) (torusProj z) + _
  rw [torusPartial_torusProj hd, torusPartial_torusProj hd'.differentiableAt, hd'.fderiv]
  rfl

private theorem curvedDiff_raw_bound (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT₁ : T ≤ 1) (hCK : 0 ≤ C * K)
    {Bs B U L w : ℝ → Torus2 → OneFormVal 𝔤} {u₀ w₀ : TestDual (OneFormVal 𝔤)}
    {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hw : IsCovHeatPropagationCurv S S.bracket κ T B w₀ w) :
    let pull := fun t x => adjointOneFormOperator S (g t x)⁻¹ (w t x)
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 T, ∀ x,
      ‖roughCurvedDifferenceForcing S (Bs t) (U t) (pull t) x‖ ≤ M * t ^ (-1 / 2 - κ) := by
  obtain ⟨J, hJ, hUbound⟩ := curvedDiff_perturbation_bound S hκ.le hT₁ hA hBs
  obtain ⟨H, hH, hMid⟩ := curvedDiff_midpointFactor_bound S hκ hκ' hT₁ hCK hA hBs
  obtain ⟨_, _, _, hg, _, ⟨_, _, _, _, hB⟩, hU, hAct, _⟩ := hA
  obtain ⟨q, hq⟩ := (existsUnique_isCovHeatKernelCurv S hB.1 hB.2.1).1
  obtain ⟨E, hE, hEstimate⟩ :=
    exists_weighted_covariantGradient_isCovHeatPropagationCurv_le (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨A, hA₀, hW, hD⟩ := hEstimate S hB.2.1 hq hw
  let D := E * (2 : ℝ) ^ (κ / 2) * H * A
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  let pull := fun t x => adjointOneFormOperator S (g t x)⁻¹ (w t x)
  have hPull : ContDiffOn ℝ ∞ (curvedDiff_lift pull) (Ioc 0 T ×ˢ univ) :=
    curvedDiff_pull_smooth S (g := g) hg hw.1.1
  let act := oneFormAct S.bracket
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let R := 2 * (4 * b * J * D + b ^ 2 * J ^ 2 * A) + 2 * b * (2 * J + b * J ^ 2) * A
  have hb : 0 ≤ b := norm_nonneg (S.bracket.toContinuousBilinearMap)
  refine ⟨R, by dsimp [R]; positivity, fun t ht x => ?_⟩
  let p := t ^ (-(κ / 2))
  let d := t ^ (-((1 + κ) / 2))
  let r := t ^ (-1 / 2 - κ)
  have hp : 0 ≤ p := Real.rpow_nonneg ht.1.le _
  have hd : 0 ≤ d := Real.rpow_nonneg ht.1.le _
  have hpd : p * d = r := by
    dsimp only [p, d, r]
    rw [← Real.rpow_add ht.1]
    congr 1
    ring
  have hp₃ : p ^ 3 ≤ r := by
    dsimp only [p, r]
    rw [← Real.rpow_mul_natCast ht.1.le]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT₁) (by linarith)
  have hw₁ : ContDiff ℝ 1 (w t ∘ torusProj) :=
    (contDiff_torusLift_slice hw.1.1 ht).of_le (by simp)
  have hu₁ : ContDiff ℝ 1 (U t ∘ torusProj) :=
    (contDiff_torusLift_slice hU ht).of_le (by simp)
  have hp₁ : ContDiff ℝ 1 (pull t ∘ torusProj) :=
    (contDiff_torusLift_slice hPull ht).of_le (by simp)
  have huval (j : Fin 2) : ‖U t x j‖ ≤ J * p :=
    (PiLp.norm_apply_le (U t x) j).trans (hUbound t ht x).1
  have hpval : ‖pull t x‖ ≤ A * p := by
    rw [show ‖pull t x‖ = ‖w t x‖ from adjointOneFormOperator_norm_eq S _ _]
    exact curvedDiff_unweight ht.1 (hW t ht x)
  have hGrad : ‖covariantGradientOneForm S.bracket (B t) (w t) x‖ ≤ D * d := by
    apply curvedDiff_unweight ht.1
    exact (hD t ht (ht.2.trans hT₁) x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hMid t ht) (by positivity)) hA₀)
  have hCov (j : Fin 2) : ‖covD act (Bs t + U t) j (pull t) x‖ ≤ 2 * (D * d) := by
    have hCovariance := covD_adjointOneForm_of_smoothGaugeAction S (hAct t ht) hw₁ j x
    simp only [Pi.inv_apply] at hCovariance
    rw [show covD act (Bs t + U t) j (pull t) x = _ from hCovariance,
      adjointOneFormOperator_norm_eq]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have h (i : Fin 2) : ‖covD act (B t) j (w t) x i‖ ≤ D * d := by
      rw [curvedDiff_covD_component S hw₁]
      exact (curvedDiff_norm_gradEntry_le S _ _ x j i).trans hGrad
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (h 0) 2,
      pow_le_pow_left₀ (norm_nonneg _) (h 1) 2, sq_nonneg (D * d)]
  have hBr (X Y : 𝔤) : ‖S.bracket X Y‖ ≤ b * ‖X‖ * ‖Y‖ :=
    S.bracket.toContinuousBilinearMap.le_opNorm₂ X Y
  have hAprod (X : 𝔤) (y : OneFormVal 𝔤) : ‖act X y‖ ≤ b * ‖X‖ * ‖y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow, oneFormAct_apply_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (hBr X (y i)) 2
  have hActBound (j : Fin 2) {y : OneFormVal 𝔤} {m : ℝ} (hy : ‖y‖ ≤ m) :
      ‖act (U t x j) y‖ ≤ (b * (J * p)) * m :=
    (hAprod _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (huval j) hb) hy
      (norm_nonneg _) (by positivity))
  have hTerm (j : Fin 2) :
      ‖(2 : ℝ) • act (U t x j) (covD act (Bs t + U t) j (pull t) x) -
        act (U t x j) (act (U t x j) (pull t x))‖ ≤ (4 * b * J * D + b ^ 2 * J ^ 2 * A) * r := by
    have h₁ := hActBound j (hCov j)
    have h₂ := hActBound j (hActBound j hpval)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_ofNat]
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂).trans ?_
    calc
      _ = (4 * b * J * D) * (p * d) + (b ^ 2 * J ^ 2 * A) * p ^ 3 := by ring
      _ ≤ _ := by
        rw [hpd, add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp₃ (by positivity))
  have hF : ‖covariantCurl S (Bs t) (U t) x + S.bracket (U t x 0) (U t x 1)‖ ≤
      2 * (J * d) + b * (J * p) * (J * p) := by
    have hcurl' : ‖covariantCurl S (Bs t) (U t) x‖ ≤ 2 * (J * d) := by
      unfold covariantCurl
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add ((hUbound t ht x).2 0 1)
        ((hUbound t ht x).2 1 0))
    exact (norm_add_le _ _).trans (add_le_add hcurl' ((hBr _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (huval 0) hb) (huval 1)
        (norm_nonneg _) (by positivity))))
  have hRot : ‖(2 : ℝ) • rotBlock (S.bracket
      (covariantCurl S (Bs t) (U t) x + S.bracket (U t x 0) (U t x 1))) (pull t x)‖ ≤
      (2 * b * (2 * J + b * J ^ 2) * A) * r := by
    rw [norm_smul, Real.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left ((curvedDiff_norm_rot_le S _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hF hb) hpval (norm_nonneg _) (by positivity)))
      (by norm_num)).trans ?_
    calc
      _ = (2 * b * (2 * J) * A) * (p * d) + (2 * b * (b * J ^ 2) * A) * p ^ 3 := by ring
      _ ≤ (2 * b * (2 * J) * A) * r + (2 * b * (b * J ^ 2) * A) * r := by
        rw [hpd]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp₃ (by positivity))
      _ = _ := by ring
  rw [curvedDiff_forcing_eq_on_gaugedConnection S hu₁ hp₁, Fin.sum_univ_two]
  exact (norm_add_le _ _).trans (((add_le_add (norm_add_le _ _) le_rfl).trans
    (add_le_add (add_le_add (hTerm 0) (hTerm 1)) hRot)).trans_eq (by dsimp [R, r]; ring))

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
  obtain ⟨M, hM, hRaw⟩ := curvedDiff_raw_bound S hκ hκ' hT₁ hCK hA hBs hw
  obtain ⟨G, hGc, hGI, hG, hFormula⟩ :=
    curvedDiff_duhamel_of_raw_bound S hκ hκ' hA hBs hAct hv hw hq hM hRaw
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, hFlow⟩, _⟩ := hA
  have hT := hFlow.1
  refine ⟨G, hGc, ?_, hG, fun t ht x => ⟨?_, hFormula t ht x⟩⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at hGI ⊢
    exact (integrable_norm_iff (hGc.aestronglyMeasurable measurableSet_Ioc)).mp hGI
  · have hGI' := hGI.mono_set (show [[(0 : ℝ), t]] ⊆ [[0, T]] by
      rw [uIcc_of_le ht.1.le, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right ht.2)
    apply (intervalIntegrable_covariantCurvatureHeat_window_apply S S.bracket S.inner_bracket_left
      le_rfl ht.1 ht.2 hBs hq G (hGc.mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)))
      hGI' x).congr_uIoo
    rw [uIoo_of_le ht.1.le]
    intro s hs
    exact integral_congr_ae (Eventually.of_forall fun y =>
      congrArg (q s y t x) (hG s ⟨hs.1, hs.2.le.trans ht.2⟩ y))

end YangMillsGlobal.Proofs

end
