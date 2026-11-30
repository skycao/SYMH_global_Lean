/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundAdjointCovariance
import YangMillsGlobal.Gauge.HolderMultiplierExtension
import YangMillsGlobal.InvNorm.HolderGaugeOperations
import YangMillsGlobal.InvNorm.RelativeGaugeChartInitial
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# The rough adjoint one-form action of little Hölder gauges

Internal existence, uniqueness, inversion and transport for the homogeneous one-form action
in `Yang-Mills_Global.tex` L1066–1075 and L1087–1089. The initial gauge at L6294 supplies
the gauge for the heat trace comparisons at L6344 and L6357.
-/

public section

open Filter
open scoped ContDiff ENNReal NNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

private noncomputable local instance holderAdjointMatrixTopology {m : ℕ} :
    TopologicalSpace (GaugeMatrixSpace m) :=
  let space : MetricSpace (GaugeMatrixSpace m) := inferInstance
  space.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private noncomputable local instance holderAdjointOperatorTopology :
    TopologicalSpace (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  let space : MetricSpace (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) := inferInstance
  space.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private noncomputable local instance holderAdjointLieCompleteSpace : CompleteSpace 𝔤 :=
  FiniteDimensional.complete ℝ 𝔤

private theorem holderAdjointOneForm_opNorm_le_one (k : S.G) :
    ‖adjointOneFormOperator S k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [adjointOneFormOperator_norm_eq, one_mul]

private theorem exists_lipschitz_holderAdjointOneFormOperator :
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

private theorem holderAdjointOneFormOperator_bounds
    {ι : Type*} {l : Filter ι} {α : ℝ} {k : Torus2 → S.G} (hk : IsHolderGauge S α k)
    (G : ι → Torus2 → S.G)
    (hG : Tendsto (fun j => holderNormLtOne α (gaugeMatrix S k - gaugeMatrix S (G j))) l (𝓝 0)) :
    ∃ L : ℝ≥0, HolderWith L α.toNNReal (fun x => adjointOneFormOperator S (k x)) ∧
      ∀ᶠ j in l, (∀ x, ‖adjointOneFormOperator S (G j x)‖ ≤ 1) ∧
        HolderWith L α.toNNReal (fun x => adjointOneFormOperator S (G j x)) := by
  have hα : 0 < α := by linarith [hk.1]
  have hfin := hk.2.2.1.ne
  rw [holderNormLtOne, ite_eq_left ⟨hα, hk.2.1⟩] at hfin
  have hMatrix := eHolderNorm_ne_top.mp (ENNReal.add_ne_top.mp hfin).2
  let C := nnHolderNorm α.toNNReal (gaugeMatrix S k)
  obtain ⟨L, hL⟩ := exists_lipschitz_holderAdjointOneFormOperator S
  have hLift {K : Torus2 → S.G} {D : ℝ≥0} (hK : HolderWith D α.toNNReal (gaugeMatrix S K)) :
      HolderWith (L * D) α.toNNReal (fun x => adjointOneFormOperator S (K x)) := by
    intro x y
    rw [ENNReal.coe_mul, mul_assoc]
    refine le_trans ?_ (mul_le_mul' le_rfl (hK x y))
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    simpa only [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      gaugeMatrix, YMHSetting.matrixOf] using ENNReal.ofReal_le_ofReal (hL (K x) (K y))
  refine ⟨L * (C + 1), hLift (hMatrix.holderWith.mono (le_add_of_nonneg_right zero_le_one)), ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hG 1 one_pos] with j hj
  refine ⟨fun x => holderAdjointOneForm_opNorm_le_one S (G j x), ?_⟩
  rw [holderNormLtOne, ite_eq_left ⟨hα, hk.2.1⟩] at hj
  let D := gaugeMatrix S k - gaugeMatrix S (G j)
  have hD : eHolderNorm α.toNNReal D ≤ 1 := (le_add_of_nonneg_left zero_le).trans hj
  have hDH := eHolderNorm_ne_top.mp (ne_top_of_le_ne_top ENNReal.one_ne_top hD)
  have hD₁ : HolderWith 1 α.toNNReal D := hDH.holderWith.mono (by
    rw [← ENNReal.coe_le_coe, hDH.coe_nnHolderNorm_eq_eHolderNorm, ENNReal.coe_one]
    exact hD)
  have hDneg : HolderWith 1 α.toNNReal (-D) := by simpa using hD₁.smul (-1 : ℝ)
  have hEq : gaugeMatrix S (G j) = gaugeMatrix S k + -D := by
    dsimp only [D]
    abel
  apply hLift
  rw [hEq]
  exact hMatrix.holderWith.add hDneg

private theorem continuous_holderAdjointOneFormOperator {α : ℝ} {k : Torus2 → S.G}
    (hk : IsHolderGauge S α k) : Continuous (fun x => adjointOneFormOperator S (k x)) := by
  obtain ⟨ks, _, hlim⟩ := hk.2.2.2
  obtain ⟨_, hHold, _⟩ := holderAdjointOneFormOperator_bounds S hk ks hlim
  exact hHold.continuous (Real.toNNReal_pos.mpr (by linarith [hk.1]))

private theorem tendsto_holderAdjointOneFormOperator_field
    {ι : Type*} {l : Filter ι} {α : ℝ} {k : Torus2 → S.G} (hα : 0 < α) (hα₁ : α < 1)
    (G : ι → Torus2 → S.G)
    (hkC : Continuous (fun x => adjointOneFormOperator S (k x)))
    (hGC : ∀ j, Continuous (fun x => adjointOneFormOperator S (G j x)))
    (hG : Tendsto (fun j => holderNormLtOne α (gaugeMatrix S k - gaugeMatrix S (G j))) l (𝓝 0)) :
    Tendsto
      (fun j => (⟨_, hGC j⟩ : C(Torus2, OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤))) l
      (𝓝 (⟨_, hkC⟩ : C(Torus2, OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤))) := by
  obtain ⟨L, hLip⟩ := exists_lipschitz_holderAdjointOneFormOperator S
  let M (j : ι) : C(Torus2, OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) := ⟨_, hGC j⟩
  let M₀ : C(Torus2, OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) := ⟨_, hkC⟩
  change Tendsto M l (𝓝 M₀)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / ((L : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδε : (L : ℝ) * δ < ε := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (L : ℝ) + 1)]
    linarith
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hG _ (ENNReal.ofReal_pos.mpr hδ)] with j hj
  rw [holderNormLtOne, ite_eq_left ⟨hα, hα₁⟩] at hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (mul_nonneg L.coe_nonneg hδ.le)).mpr ?_) hδε
  intro x
  have hx : ‖gaugeMatrix S k x - gaugeMatrix S (G j) x‖ₑ ≤ ENNReal.ofReal δ :=
    (le_iSup (fun y : Torus2 => ‖gaugeMatrix S k y - gaugeMatrix S (G j) y‖ₑ) x)
      |>.trans (le_add_of_nonneg_right zero_le) |>.trans hj
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hδ.le] at hx
  exact (hLip (G j x) (k x)).trans <| mul_le_mul_of_nonneg_left
    (by simpa only [norm_sub_rev, gaugeMatrix, YMHSetting.matrixOf] using hx) L.coe_nonneg

private theorem holderAdjoint_reverse_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {l : Filter ι} {α : ℝ} {u : TestDual E} {v : ι → TestDual E}
    (h : Tendsto (fun j => negHolderNorm α (u - v j)) l (𝓝 0)) :
    Tendsto (fun j => negHolderNorm α (v j - u)) l (𝓝 0) :=
  h.congr fun j => by rw [← negHolderNorm_neg α (u - v j), neg_sub]

private theorem holderAdjointOneForm_product_coe
    {k : Torus2 → S.G} (hkC : Continuous (fun x => adjointOneFormOperator S (k x)))
    (f : C(Torus2, OneFormVal 𝔤)) :
    ⇑(mulContinuousField _ hkC f) = fun x =>
      WithLp.toLp 2 (fun i => S.matrixAdjointOperator (k x) (f x i)) := by
  funext x
  exact PiLp.ext fun i => adjointOneFormOperator_apply S (k x) (f x) i

private theorem tendsto_holderAdjointOneForm_products
    {ι : Type*} {l : Filter ι} {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {k : Torus2 → S.G} (hk : IsHolderGauge S (1 - κ) k)
    {U W : TestDual (OneFormVal 𝔤)} (hU : IsDistribution U) (hW : IsDistribution W)
    (hkC : Continuous (fun x => adjointOneFormOperator S (k x)))
    (f : ℕ → C(Torus2, OneFormVal 𝔤)) (u : ℕ → TestDual (OneFormVal 𝔤))
    (hf : ∀ j, IsRepresentedBy (u j) (f j))
    (hu : Tendsto (fun j => negHolderNorm (-κ) (u j - U)) atTop (𝓝 0))
    (hWlim : Tendsto (fun j => negHolderNorm (-κ)
      (continuousFieldDual (mulContinuousField _ hkC (f j)) - W)) atTop (𝓝 0))
    (G : ι → Torus2 → S.G) (hGs : ∀ j, IsHolderGauge S (1 - κ) (G j))
    (hG : Tendsto (fun j => holderNormLtOne (1 - κ) (gaugeMatrix S k - gaugeMatrix S (G j)))
      l (𝓝 0)) (q : ι → C(Torus2, OneFormVal 𝔤)) (v w : ι → TestDual (OneFormVal 𝔤))
    (hv : ∀ j, IsRepresentedBy (v j) (q j))
    (hw : ∀ j, IsRepresentedBy (w j) (fun x => WithLp.toLp 2
      (fun i => S.matrixAdjointOperator (G j x) (q j x i))))
    (hvlim : Tendsto (fun j => negHolderNorm (-κ) (U - v j)) l (𝓝 0)) :
    Tendsto (fun j => negHolderNorm (-κ) (W - w j)) l (𝓝 0) := by
  have hβ : 0 < 1 - κ := by linarith
  have hβcast := Real.coe_toNNReal _ hβ.le
  have hκβ : κ < (1 - κ).toNNReal := by rw [hβcast]; linarith
  have hβ₁ : ((1 - κ).toNNReal : ℝ) < 1 := by rw [hβcast]; exact hk.2.1
  have hGC j := continuous_holderAdjointOneFormOperator S (hGs j)
  obtain ⟨L, _, hBounds⟩ := holderAdjointOneFormOperator_bounds S hk G hG
  have hlim := tendsto_negHolderNorm_mulContinuousField_of_approximation_filter hκ hκβ hβ₁
    ⟨_, hkC⟩ (fun j => ⟨_, hGC j⟩)
    (tendsto_holderAdjointOneFormOperator_field S hβ hk.2.1 G hkC hGC hG)
    (B := 1) (L := L) hBounds f q u v hU hW hf hv hu
    (holderAdjoint_reverse_trace hvlim) hWlim
  refine hlim.congr fun j => ?_
  let p := mulContinuousField _ (hGC j) (q j)
  have hp : IsRepresentedBy (w j) p := by
    change IsRepresentedBy (w j) (mulContinuousField _ (hGC j) (q j))
    rw [holderAdjointOneForm_product_coe S]
    exact hw j
  change negHolderNorm (-κ) (continuousFieldDual p - W) = negHolderNorm (-κ) (W - w j)
  rw [← hp.testDual_eq (isRepresentedBy_continuousFieldDual p),
    ← negHolderNorm_neg (-κ) (w j - W), neg_sub]

private theorem exists_holderAdjointOneFormAction_with_transport (ι : Type*)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {k : Torus2 → S.G} (hk : IsHolderGauge S (1 - κ) k)
    {U : TestDual (OneFormVal 𝔤)} (hU : U ∈ negHolderSpace (-κ)) :
    ∃ W : TestDual (OneFormVal 𝔤), IsRoughAdjointOneFormAction S κ k U W ∧
      W ∈ negHolderSpace (-κ) ∧
      ∀ {l : Filter ι} (G : ι → Torus2 → S.G), (∀ j, IsHolderGauge S (1 - κ) (G j)) →
        Tendsto (fun j => holderNormLtOne (1 - κ) (gaugeMatrix S k - gaugeMatrix S (G j)))
          l (𝓝 0) →
        ∀ (q : ι → C(Torus2, OneFormVal 𝔤)) (v w : ι → TestDual (OneFormVal 𝔤)),
          (∀ j, IsRepresentedBy (v j) (q j)) →
          (∀ j, IsRepresentedBy (w j) (fun x => WithLp.toLp 2
            (fun i => S.matrixAdjointOperator (G j x) (q j x i)))) →
          Tendsto (fun j => negHolderNorm (-κ) (U - v j)) l (𝓝 0) →
          Tendsto (fun j => negHolderNorm (-κ) (W - w j)) l (𝓝 0) := by
  have hβ : 0 < 1 - κ := by linarith
  have hβcast := Real.coe_toNNReal _ hβ.le
  have hκβ : κ < (1 - κ).toNNReal := by rw [hβcast]; linarith
  have hβ₁ : ((1 - κ).toNNReal : ℝ) < 1 := by rw [hβcast]; exact hk.2.1
  obtain ⟨ks, _, hkslim⟩ := hk.2.2.2
  obtain ⟨L, hHold, _⟩ := holderAdjointOneFormOperator_bounds S hk ks hkslim
  have hkC := hHold.continuous (Real.toNNReal_pos.mpr hβ)
  obtain ⟨hUd, fs, u, hf, hu⟩ := hU
  let f (j : ℕ) : C(Torus2, OneFormVal 𝔤) :=
    ⟨fs j, continuous_of_continuous_comp_torusProj (hf j).1.continuous⟩
  have huF := holderAdjoint_reverse_trace hu
  obtain ⟨W, hW, hWlim⟩ := exists_negHolderSpace_mulContinuousField_limit
    hκ hκβ hβ₁ hkC (B := 1) (fun x => holderAdjointOneForm_opNorm_le_one S (k x))
    hHold hUd f u (fun j => (hf j).2) huF
  refine ⟨W, ⟨hk, ⟨hUd, fs, u, hf, hu⟩, ?_⟩, hW, ?_⟩
  · intro G qs v w hRep hG hv
    let q (j : ℕ) : C(Torus2, OneFormVal 𝔤) :=
      ⟨qs j, continuous_of_continuous_comp_torusProj (hRep j).2.1.continuous⟩
    exact tendsto_holderAdjointOneForm_products S hκ hκ' hk hUd hW.1 hkC
      f u (fun j => (hf j).2) huF hWlim G
      (fun j => S.isHolderGauge_of_isSmoothGauge hk.1 hk.2.1 (hRep j).1) hG q v w
      (fun j => (hRep j).2.2.1) (fun j => (hRep j).2.2.2) hv
  · exact tendsto_holderAdjointOneForm_products S hκ hκ' hk hUd hW.1 hkC
      f u (fun j => (hf j).2) huF hWlim

private theorem holderAdjointOneFormAction_unique
    {κ : ℝ} (hκ : 0 < κ) {k : Torus2 → S.G} {U W W' : TestDual (OneFormVal 𝔤)}
    (hAct : IsRoughAdjointOneFormAction S κ k U W) (hW : IsDistribution W)
    (hAct' : IsRoughAdjointOneFormAction S κ k U W') (hW' : IsDistribution W') :
    W' = W := by
  have hk := hAct.1
  obtain ⟨ks, hks, hkslim⟩ := hk.2.2.2
  obtain ⟨_, fs, u, hf, hu⟩ := hAct.2.1
  let f (j : ℕ) : C(Torus2, OneFormVal 𝔤) :=
    ⟨fs j, continuous_of_continuous_comp_torusProj (hf j).1.continuous⟩
  have hksC j := continuous_holderAdjointOneFormOperator S
    (S.isHolderGauge_of_isSmoothGauge hk.1 hk.2.1 (hks j))
  let p (j : ℕ) := mulContinuousField _ (hksC j) (f j)
  let w (j : ℕ) := continuousFieldDual (p j)
  have hRep (j : ℕ) :
      IsSmoothGauge S (ks j) ∧ ContDiff ℝ ∞ (fs j ∘ torusProj) ∧
        IsRepresentedBy (u j) (fs j) ∧ IsRepresentedBy (w j) (fun x => WithLp.toLp 2
          (fun i => S.matrixAdjointOperator (ks j x) (fs j x i))) := by
    refine ⟨hks j, (hf j).1, (hf j).2, ?_⟩
    have hp := isRepresentedBy_continuousFieldDual (p j)
    change IsRepresentedBy (w j) (mulContinuousField _ (hksC j) (f j)) at hp
    rw [holderAdjointOneForm_product_coe S] at hp
    exact hp
  exact eq_of_tendsto_negHolderNorm (neg_lt_zero.mpr hκ)
    (fun j => isDistribution_continuousFieldDual (p j)) hW' hW
    (holderAdjoint_reverse_trace (hAct'.2.2 ks fs u w hRep hkslim hu))
    (holderAdjoint_reverse_trace (hAct.2.2 ks fs u w hRep hkslim hu))

/-- Internal. A little Hölder gauge acts on rough one-forms in the little negative space. -/
theorem exists_isRoughAdjointOneFormAction_and_mem_negHolderSpace
    {κ : ℝ} {k : Torus2 → S.G} (hk : IsHolderGauge S (1 - κ) k)
    {U : TestDual (OneFormVal 𝔤)} (hU : U ∈ negHolderSpace (-κ)) :
    ∃ W : TestDual (OneFormVal 𝔤), IsRoughAdjointOneFormAction S κ k U W ∧
      W ∈ negHolderSpace (-κ) := by
  have hκ : 0 < κ := by linarith [hk.2.1]
  have hκ' : κ < 1 / 2 := by linarith [hk.1]
  obtain ⟨W, hAct, hW, _⟩ := exists_holderAdjointOneFormAction_with_transport S ℕ hκ hκ' hk hU
  exact ⟨W, hAct, hW⟩

/-- Internal. A little Hölder gauge has a unique rough adjoint action in the little space. -/
theorem existsUnique_isRoughAdjointOneFormAction_of_holder {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) {k : Torus2 → S.G} (hk : IsHolderGauge S (1 - κ) k)
    {U : TestDual (OneFormVal 𝔤)} (hU : U ∈ negHolderSpace (-κ)) :
    ∃! W : TestDual (OneFormVal 𝔤), IsRoughAdjointOneFormAction S κ k U W ∧
      W ∈ negHolderSpace (-κ) := by
  obtain ⟨W, hAct, hW, _⟩ := exists_holderAdjointOneFormAction_with_transport S ℕ hκ hκ' hk hU
  exact ⟨W, ⟨hAct, hW⟩,
    fun _ h => holderAdjointOneFormAction_unique S hκ hAct hW.1 h.1 h.2.1⟩

/-- Internal. Converging little Hölder gauges and continuous fields transport rough traces. -/
theorem tendsto_negHolderNorm_of_holder_adjointOneFormAction
    {ι : Type*} {l : Filter ι} {κ : ℝ} {k : Torus2 → S.G}
    {U W : TestDual (OneFormVal 𝔤)} (hk : IsHolderGauge S (1 - κ) k)
    (hAct : IsRoughAdjointOneFormAction S κ k U W) (hW : W ∈ negHolderSpace (-κ))
    (G : ι → Torus2 → S.G) (hGs : ∀ j, IsHolderGauge S (1 - κ) (G j))
    (hG : Tendsto (fun j => holderNormLtOne (1 - κ) (gaugeMatrix S k - gaugeMatrix S (G j)))
      l (𝓝 0)) (q : ι → C(Torus2, OneFormVal 𝔤)) (v w : ι → TestDual (OneFormVal 𝔤))
    (hv : ∀ j, IsRepresentedBy (v j) (q j))
    (hw : ∀ j, IsRepresentedBy (w j) (fun x => WithLp.toLp 2
      (fun i => S.matrixAdjointOperator (G j x) (q j x i))))
    (hvlim : Tendsto (fun j => negHolderNorm (-κ) (U - v j)) l (𝓝 0)) :
    Tendsto (fun j => negHolderNorm (-κ) (W - w j)) l (𝓝 0) := by
  have hκ : 0 < κ := by linarith [hk.2.1]
  have hκ' : κ < 1 / 2 := by linarith [hk.1]
  obtain ⟨W', hAct', hW', hTransport⟩ :=
    exists_holderAdjointOneFormAction_with_transport S ι hκ hκ' hk hAct.2.1
  have hEq := holderAdjointOneFormAction_unique S hκ hAct' hW'.1 hAct hW.1
  rw [hEq]
  exact hTransport G hGs hG q v w hv hw hvlim

private theorem holderAdjointOneFormOperator_inv_apply (k : S.G) (u : OneFormVal 𝔤) :
    adjointOneFormOperator S k⁻¹ (adjointOneFormOperator S k u) = u := by
  apply PiLp.ext
  intro i
  simp only [adjointOneFormOperator_apply, ← S.matrixAdjointOperator_mul, inv_mul_cancel]
  apply S.ι_injective
  rw [S.iota_matrixAdjointOperator, inv_one]
  change S.matrixOf 1 * S.ι (u i) * S.matrixOf 1 = _
  rw [S.matrixOf_one, one_mul, mul_one]

/-- Internal. Inverting a little Hölder gauge reverses its rough adjoint action. -/
theorem isRoughAdjointOneFormAction_inv_of_holder
    {κ : ℝ} {k : Torus2 → S.G} {U W : TestDual (OneFormVal 𝔤)}
    (hk : IsHolderGauge S (1 - κ) k)
    (hAct : IsRoughAdjointOneFormAction S κ k U W) (hW : W ∈ negHolderSpace (-κ)) :
    IsRoughAdjointOneFormAction S κ k⁻¹ W U := by
  have hκ : 0 < κ := by linarith [hk.2.1]
  have hkInv := S.isHolderGauge_inv hk
  obtain ⟨U', hInv, hU'⟩ := exists_isRoughAdjointOneFormAction_and_mem_negHolderSpace S hkInv hW
  obtain ⟨ks, hks, hkslim⟩ := hk.2.2.2
  obtain ⟨hUd, fs, u, hf, hu⟩ := hAct.2.1
  let f (j : ℕ) : C(Torus2, OneFormVal 𝔤) :=
    ⟨fs j, continuous_of_continuous_comp_torusProj (hf j).1.continuous⟩
  have hksH j := S.isHolderGauge_of_isSmoothGauge hk.1 hk.2.1 (hks j)
  have hksC j := continuous_holderAdjointOneFormOperator S (hksH j)
  let q (j : ℕ) := mulContinuousField _ (hksC j) (f j)
  let w (j : ℕ) := continuousFieldDual (q j)
  have hw (j : ℕ) : IsRepresentedBy (w j) (fun x => WithLp.toLp 2
      (fun i => S.matrixAdjointOperator (ks j x) (fs j x i))) := by
    have hp := isRepresentedBy_continuousFieldDual (q j)
    change IsRepresentedBy (w j) (mulContinuousField _ (hksC j) (f j)) at hp
    rw [holderAdjointOneForm_product_coe S] at hp
    exact hp
  have hWlim := hAct.2.2 ks fs u w
    (fun j => ⟨hks j, (hf j).1, (hf j).2, hw j⟩) hkslim hu
  have hksInvlim : Tendsto
      (fun j => holderNormLtOne (1 - κ) (gaugeMatrix S k⁻¹ - gaugeMatrix S (ks j)⁻¹))
      atTop (𝓝 0) := by
    refine hkslim.congr fun j => ?_
    have hEq : gaugeMatrix S k⁻¹ - gaugeMatrix S (ks j)⁻¹ =
        fun x => ((gaugeMatrix S k - gaugeMatrix S (ks j)) x).transpose := by
      funext x
      simp only [Pi.sub_apply, S.gaugeMatrix_inv_eq_transpose, Matrix.transpose_sub]
    rw [hEq, holderNormLtOne_matrix_transpose]
  have hBack (j : ℕ) : IsRepresentedBy (u j) (fun x => WithLp.toLp 2
      (fun i => S.matrixAdjointOperator ((ks j)⁻¹ x) (q j x i))) := by
    have hEq : (fun x => WithLp.toLp 2
        (fun i => S.matrixAdjointOperator ((ks j)⁻¹ x) (q j x i))) = fs j := by
      funext x
      exact holderAdjointOneFormOperator_inv_apply S (ks j x) (fs j x)
    rw [hEq]
    exact (hf j).2
  have hU'lim := tendsto_negHolderNorm_of_holder_adjointOneFormAction S hkInv hInv hU'
    (fun j => (ks j)⁻¹) (fun j => S.isHolderGauge_inv (hksH j)) hksInvlim q w u
    (fun j => isRepresentedBy_continuousFieldDual (q j)) hBack hWlim
  have hEq : U' = U := eq_of_tendsto_negHolderNorm (neg_lt_zero.mpr hκ)
    (fun j => (hf j).2.isDistribution (integrable_of_continuous_torus (f j).continuous))
    hU'.1 hUd (holderAdjoint_reverse_trace hU'lim) (holderAdjoint_reverse_trace hu)
  simpa only [hEq] using hInv

end YangMillsGlobal.Proofs

end
