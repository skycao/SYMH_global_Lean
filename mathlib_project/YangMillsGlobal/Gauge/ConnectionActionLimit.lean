/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
import YangMillsGlobal.Gauge.GaugeDerivativeLimit
import YangMillsGlobal.Gauge.MatrixGaugeAction
import YangMillsGlobal.Gauge.MatrixRepresentation
import YangMillsGlobal.Gauge.TestDualLinearMap

/-! # The affine action of a Hölder gauge on a rough connection -/

public section

open Filter
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal

noncomputable local instance connectionActionMatrixTopology {n : ℕ} :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
  let m : MetricSpace (Matrix (Fin n) (Fin n) ℝ) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section GaugeOperators

variable {F : Type*} [NormedAddCommGroup F]
variable {S : YMHSetting n 𝔤 V} {O : S.G → F} {L : ℝ≥0}

private theorem continuous_gaugeOperator
    (hO : ∀ g h : S.G, ‖O g - O h‖ ≤ (L : ℝ) * ‖S.matrixOf g - S.matrixOf h‖)
    {g : Torus2 → S.G} (hg : Continuous (gaugeMatrix S g)) : Continuous (O ∘ g) := by
  refine Metric.continuous_iff.2 fun x ε hε => ?_
  let δ := ε / ((L : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδL : (L : ℝ) * δ < ε := by
    dsimp [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (L : ℝ) + 1)]
    linarith
  obtain ⟨η, hη, hh⟩ := Metric.continuous_iff.1 hg x δ hδ
  refine ⟨η, hη, fun y hy => ?_⟩
  rw [dist_eq_norm]
  refine (hO (g y) (g x)).trans_lt (lt_of_le_of_lt ?_ hδL)
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  simpa only [gaugeMatrix, YMHSetting.matrixOf, dist_eq_norm] using (hh y hy).le

private theorem holderWith_gaugeOperator
    (hO : ∀ g h : S.G, ‖O g - O h‖ ≤ (L : ℝ) * ‖S.matrixOf g - S.matrixOf h‖)
    {C β : ℝ≥0} {g : Torus2 → S.G}
    (hg : HolderWith C β (gaugeMatrix S g)) : HolderWith (L * C) β (O ∘ g) := by
  intro x y
  have h := ENNReal.ofReal_le_ofReal (hO (g x) (g y))
  have hdist : edist (O (g x)) (O (g y)) ≤
      (L : ℝ≥0∞) * edist (gaugeMatrix S g x) (gaugeMatrix S g y) := by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    simpa only [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      gaugeMatrix, YMHSetting.matrixOf] using h
  rw [ENNReal.coe_mul, mul_assoc]
  exact hdist.trans (mul_le_mul' le_rfl (hg x y))

private theorem exists_eventually_holderWith_gaugeOperator
    (hO : ∀ g h : S.G, ‖O g - O h‖ ≤ (L : ℝ) * ‖S.matrixOf g - S.matrixOf h‖)
    {α : ℝ} {g : Torus2 → S.G} (hg : IsHolderGauge S α g)
    (gSeq : ℕ → Torus2 → S.G)
    (hlim : Tendsto (fun k => holderNormLtOne α (gaugeMatrix S g - gaugeMatrix S (gSeq k)))
      atTop (𝓝 0)) :
    ∃ C : ℝ≥0, HolderWith C α.toNNReal (O ∘ g) ∧
      ∀ᶠ k in atTop, HolderWith C α.toNNReal (O ∘ gSeq k) := by
  have hα : 0 < α := by linarith [hg.1]
  have hfin := hg.2.2.1.ne
  rw [holderNormLtOne, ite_eq_left ⟨hα, hg.2.1⟩] at hfin
  have hMatrix := eHolderNorm_ne_top.mp (ENNReal.add_ne_top.mp hfin).2
  let C := nnHolderNorm α.toNNReal (gaugeMatrix S g)
  refine ⟨L * (C + 1), holderWith_gaugeOperator hO
    (hMatrix.holderWith.mono (le_add_of_nonneg_right zero_le_one)), ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hlim 1 one_pos] with k hk
  rw [holderNormLtOne, ite_eq_left ⟨hα, hg.2.1⟩] at hk
  let D := gaugeMatrix S g - gaugeMatrix S (gSeq k)
  have hD : eHolderNorm α.toNNReal D ≤ 1 :=
    (le_add_of_nonneg_left zero_le).trans hk
  have hDH : MemHolder α.toNNReal D :=
    eHolderNorm_ne_top.mp (ne_top_of_le_ne_top ENNReal.one_ne_top hD)
  have hD₁ : HolderWith 1 α.toNNReal D := hDH.holderWith.mono (by
    rw [← ENNReal.coe_le_coe, hDH.coe_nnHolderNorm_eq_eHolderNorm, ENNReal.coe_one]
    exact hD)
  have hDneg : HolderWith 1 α.toNNReal (-D) := by
    simpa using hD₁.smul (-1 : ℝ)
  have heq : gaugeMatrix S (gSeq k) = gaugeMatrix S g + -D := by
    dsimp only [D]
    abel
  apply holderWith_gaugeOperator hO
  rw [heq]
  exact hMatrix.holderWith.add hDneg

private theorem tendsto_gaugeOperatorField_of_holderNormLtOne
    (hO : ∀ g h : S.G, ‖O g - O h‖ ≤ (L : ℝ) * ‖S.matrixOf g - S.matrixOf h‖)
    {α : ℝ} {g : Torus2 → S.G} (hα : 0 < α) (hα₁ : α < 1)
    (gSeq : ℕ → Torus2 → S.G) (hgc : Continuous (O ∘ g))
    (hgcSeq : ∀ n, Continuous (O ∘ gSeq n))
    (hlim : Tendsto (fun n => holderNormLtOne α (gaugeMatrix S g - gaugeMatrix S (gSeq n)))
      atTop (𝓝 0)) :
    Tendsto (fun n => (⟨_, hgcSeq n⟩ : C(Torus2, F))) atTop (𝓝 ⟨_, hgc⟩) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / ((L : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδL : (L : ℝ) * δ < ε := by
    dsimp [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (L : ℝ) + 1)]
    linarith
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hlim _ (ENNReal.ofReal_pos.mpr hδ)] with k hk
  rw [holderNormLtOne, ite_eq_left ⟨hα, hα₁⟩] at hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (mul_nonneg L.coe_nonneg hδ.le)).mpr ?_) hδL
  intro x
  have hx : ‖gaugeMatrix S g x - gaugeMatrix S (gSeq k) x‖ₑ ≤ ENNReal.ofReal δ :=
    (le_iSup (fun y : Torus2 => ‖gaugeMatrix S g y - gaugeMatrix S (gSeq k) y‖ₑ) x)
    |>.trans (le_add_of_nonneg_right zero_le) |>.trans hk
  have hx' : ENNReal.ofReal ‖gaugeMatrix S g x - gaugeMatrix S (gSeq k) x‖ ≤
      ENNReal.ofReal δ := by rwa [ofReal_norm]
  have hxR := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp hx'
  rw [ENNReal.toReal_ofReal hδ.le] at hxR
  exact (hO (gSeq k x) (g x)).trans <| mul_le_mul_of_nonneg_left
    (by simpa only [norm_sub_rev, gaugeMatrix, YMHSetting.matrixOf] using hxR) L.coe_nonneg

end GaugeOperators

private theorem tendsto_negHolderNorm_reverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {u : TestDual E} {v : ℕ → TestDual E}
    (h : Tendsto (fun k => negHolderNorm α (u - v k)) atTop (𝓝 0)) :
    Tendsto (fun k => negHolderNorm α (v k - u)) atTop (𝓝 0) :=
  h.congr fun k => by rw [← negHolderNorm_neg α (u - v k), neg_sub]

private theorem continuous_gaugeMatrix_of_smooth {S : YMHSetting n 𝔤 V}
    {g : Torus2 → S.G} (hg : IsSmoothGauge S g) : Continuous (gaugeMatrix S g) :=
  torusProj_isOpenQuotientMap.continuous_comp_iff.mp hg.continuous

private theorem exists_gaugeOperatorProduct_limit
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : YMHSetting n 𝔤 V} {κ : ℝ} {g : Torus2 → S.G}
    (hg : IsHolderGauge S (1 - κ) g) {O : S.G → E →L[ℝ] F}
    {L : ℝ≥0} (hO : ∀ g₁ g₂, ‖O g₁ - O g₂‖ ≤ (L : ℝ) * ‖S.matrixOf g₁ - S.matrixOf g₂‖)
    {B : ℝ} (hB : ∀ g₁, ‖O g₁‖ ≤ B)
    {u : TestDual E} (hu : IsDistribution u)
    (f : ℕ → C(Torus2, E)) (uSeq : ℕ → TestDual E)
    (hRep : ∀ k, IsRepresentedBy (uSeq k) (f k))
    (hLim : Tendsto (fun k => negHolderNorm (-κ) (uSeq k - u)) atTop (𝓝 0)) :
    ∃ v ∈ negHolderSpace (-κ), ∀ (gSeq : ℕ → Torus2 → S.G)
      (hgc : ∀ k, Continuous (O ∘ gSeq k))
      (q : ℕ → C(Torus2, E)) (wSeq : ℕ → TestDual E),
      (∀ k, IsRepresentedBy (wSeq k) (q k)) →
      Tendsto (fun k => holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S (gSeq k)))
        atTop (𝓝 0) →
      Tendsto (fun k => negHolderNorm (-κ) (wSeq k - u)) atTop (𝓝 0) →
      Tendsto (fun k => negHolderNorm (-κ)
        (continuousFieldDual (mulContinuousField (O ∘ gSeq k) (hgc k) (q k)) - v))
        atTop (𝓝 0) := by
  have hκ : 0 < κ := by linarith [hg.2.1]
  have hκβ : κ < 1 - κ := by linarith [hg.1]
  have hβ : 0 < 1 - κ := hκ.trans hκβ
  let β := (1 - κ).toNNReal
  have hβcast : (β : ℝ) = 1 - κ := Real.coe_toNNReal _ hβ.le
  have hκβ' : κ < β := by rw [hβcast]; exact hκβ
  have hβ₁ : (β : ℝ) < 1 := by rw [hβcast]; exact hg.2.1
  obtain ⟨g₀, _, hG₀⟩ := hg.2.2.2
  obtain ⟨C, hC, _⟩ := exists_eventually_holderWith_gaugeOperator hO hg g₀ hG₀
  have hMc : Continuous (O ∘ g) :=
    hC.continuous (NNReal.coe_pos.mp (hβcast.symm ▸ hβ))
  obtain ⟨v, hv, hV⟩ := exists_negHolderSpace_mulContinuousField_limit hκ hκβ' hβ₁
    hMc (fun x => hB (g x)) hC hu f uSeq hRep hLim
  refine ⟨v, hv, fun gSeq hgc q wSeq hQ hG hW => ?_⟩
  let M₀ : C(Torus2, E →L[ℝ] F) := ⟨_, hMc⟩
  let M (k : ℕ) : C(Torus2, E →L[ℝ] F) := ⟨_, hgc k⟩
  have hM : Tendsto M atTop (𝓝 M₀) :=
    tendsto_gaugeOperatorField_of_holderNormLtOne hO hβ hg.2.1 gSeq hMc hgc hG
  obtain ⟨D, _, hD⟩ := exists_eventually_holderWith_gaugeOperator hO hg gSeq hG
  have hBounds : ∀ᶠ k in atTop, (∀ x, ‖M k x‖ ≤ B) ∧ HolderWith D β (M k) :=
    hD.mono fun k hk => ⟨fun x => hB (gSeq k x), hk⟩
  exact tendsto_negHolderNorm_mulContinuousField_of_approximation
    hκ hκβ' hβ₁ M₀ M hM hBounds f q uSeq wSeq hu hv.1 hRep hQ hLim hW hV

section OneFormLimits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def oneFormProj (j : Fin 2) : OneFormVal E →L[ℝ] E :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j

private noncomputable def oneFormInsert (j : Fin 2) : E →L[ℝ] OneFormVal E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => E) j)

private theorem norm_oneFormInsert_le_one (j : Fin 2) : ‖oneFormInsert (E := E) j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(PiLp.single 2 j x : OneFormVal E)‖ ≤ 1 * ‖x‖
  rw [PiLp.norm_single, one_mul]

private noncomputable def oneFormTestDual (u : Fin 2 → TestDual E) : TestDual (OneFormVal E) :=
  testDualMapCLM (oneFormInsert 0) (u 0) + testDualMapCLM (oneFormInsert 1) (u 1)

private theorem proj_oneFormTestDual (u : Fin 2 → TestDual E) (j : Fin 2) :
    testDualMapCLM (oneFormProj j) (oneFormTestDual u) = u j := by
  apply LinearMap.ext
  intro φ
  change (Pi.single (0 : Fin 2) (u 0 φ) : Fin 2 → E) j +
    (Pi.single (1 : Fin 2) (u 1 φ) : Fin 2 → E) j = u j φ
  fin_cases j <;> simp

private theorem oneFormTestDual_proj (u : TestDual (OneFormVal E)) :
    oneFormTestDual (fun j => testDualMapCLM (oneFormProj j) u) = u := by
  apply LinearMap.ext
  intro φ
  apply PiLp.ext
  intro j
  change (Pi.single (0 : Fin 2) (u φ 0) : Fin 2 → E) j +
    (Pi.single (1 : Fin 2) (u φ 1) : Fin 2 → E) j = u φ j
  fin_cases j <;> simp

private theorem isDistribution_oneFormTestDual {u : Fin 2 → TestDual E}
    (hu : ∀ j, IsDistribution (u j)) : IsDistribution (oneFormTestDual u) := by
  let I₀ : E →L[ℝ] OneFormVal E := oneFormInsert 0
  let I₁ : E →L[ℝ] OneFormVal E := oneFormInsert 1
  let u₀ : TestDual (OneFormVal E) := testDualMapCLM I₀ (u 0)
  let u₁ : TestDual (OneFormVal E) := testDualMapCLM I₁ (u 1)
  have hd₀ : IsDistribution u₀ := (hu 0).mapCLM I₀
  have hd₁ : IsDistribution u₁ := (hu 1).mapCLM I₁
  change IsDistribution (u₀ + u₁)
  exact hd₀.add hd₁

private theorem negHolderNorm_oneForm_le [CompleteSpace E] {α : ℝ}
    (hα : α < 0) {u : TestDual (OneFormVal E)} (hu : IsDistribution u) :
    negHolderNorm α u ≤
      negHolderNorm α (testDualMapCLM (oneFormProj 0) u) +
      negHolderNorm α (testDualMapCLM (oneFormProj 1) u) := by
  let p (j : Fin 2) : TestDual E := testDualMapCLM (oneFormProj j) u
  have hp (j : Fin 2) : IsDistribution (p j) := hu.mapCLM (oneFormProj j)
  let out (j : Fin 2) : TestDual (OneFormVal E) := testDualMapCLM (oneFormInsert j) (p j)
  have hd (j : Fin 2) : IsDistribution (out j) := (hp j).mapCLM (oneFormInsert j)
  have heq : out 0 + out 1 = u := oneFormTestDual_proj u
  have hbound (j : Fin 2) : negHolderNorm α (out j) ≤ negHolderNorm α (p j) := by
    have hj : ENNReal.ofReal ‖oneFormInsert (E := E) j‖ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (norm_oneFormInsert_le_one j)
    refine (negHolderNorm_testDualMapCLM_le (oneFormInsert j) hα (hp j)).trans ?_
    simpa only [one_mul] using mul_le_mul' hj (le_refl (negHolderNorm α (p j)))
  calc
    negHolderNorm α u = negHolderNorm α (out 0 + out 1) := congrArg _ heq.symm
    _ ≤ negHolderNorm α (out 0) + negHolderNorm α (out 1) :=
      negHolderNorm_add_le_of_isDistribution hα (hd 0) (hd 1)
    _ ≤ _ := add_le_add (hbound 0) (hbound 1)

private theorem tendsto_negHolderNorm_oneForm_of_proj [CompleteSpace E] {α : ℝ}
    (hα : α < 0) {u : ℕ → TestDual (OneFormVal E)} {v : TestDual (OneFormVal E)}
    (hu : ∀ k, IsDistribution (u k)) (hv : IsDistribution v)
    (h : ∀ j, Tendsto (fun k => negHolderNorm α (testDualMapCLM (oneFormProj j) (u k - v)))
      atTop (𝓝 0)) : Tendsto (fun k => negHolderNorm α (u k - v)) atTop (𝓝 0) := by
  have hsum := (h 0).add (h 1)
  rw [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun k => negHolderNorm_oneForm_le hα ((hu k).sub hv)

end OneFormLimits

private noncomputable def oneFormComponent (j : Fin 2) (f : C(Torus2, OneFormVal 𝔤)) :
    C(Torus2, 𝔤) :=
  ⟨fun x => f x j, (oneFormProj j).continuous.comp f.continuous⟩

private theorem isRepresentedBy_oneFormComponent (j : Fin 2) (f : C(Torus2, OneFormVal 𝔤))
    {u : TestDual (OneFormVal 𝔤)} (hu : IsRepresentedBy u f) :
    IsRepresentedBy (testDualMapCLM (oneFormProj j) u) (oneFormComponent j f) := by
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  exact hu.mapCLM (oneFormProj j) (integrable_of_continuous_torus f.continuous)

private def smoothGaugeField (S : YMHSetting n 𝔤 V) (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) : C(Torus2, Matrix (Fin n) (Fin n) ℝ) :=
  ⟨gaugeMatrix S g, continuous_gaugeMatrix_of_smooth hg⟩

private theorem smoothGaugeField_contDiff (S : YMHSetting n 𝔤 V) (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) : ContDiff ℝ 1 (smoothGaugeField S g hg ∘ torusProj) :=
  hg.of_le (by simp)

private theorem eq_matrixGaugeActionConn_of_smooth (S : YMHSetting n 𝔤 V)
    {g : Torus2 → S.G} {A B : Torus2 → OneFormVal 𝔤} (h : IsSmoothGaugeActionConn S g A B) :
    B = S.matrixGaugeActionConn g A := by
  funext x
  apply PiLp.ext
  intro j
  exact S.ι_injective ((h.2 x j).trans
    ((S.isSmoothGaugeActionConn_matrixGaugeActionConn g h.1 A).2 x j).symm)

private theorem continuous_matrixGaugeActionConn (S : YMHSetting n 𝔤 V)
    {g : Torus2 → S.G} (hg : IsSmoothGauge S g) (A : C(Torus2, OneFormVal 𝔤)) :
    Continuous (S.matrixGaugeActionConn g A) := by
  obtain ⟨L, hL, hAd⟩ := S.exists_lipschitz_matrixAdjointOperator
  have had : Continuous (S.matrixAdjointOperator ∘ g) :=
    continuous_gaugeOperator (L := ⟨L, hL⟩) hAd (continuous_gaugeMatrix_of_smooth hg)
  let R (g₁ : S.G) := S.matrixRightLieOperator ((g₁⁻¹).1 : GaugeMatrixSpace n)
  have hr : Continuous (R ∘ g) :=
    continuous_gaugeOperator (L := ‖S.matrixRightLieOperatorCLM‖₊)
      S.norm_sub_matrixRightLieOperator_inv_le (continuous_gaugeMatrix_of_smooth hg)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp
  refine continuous_pi fun j => ?_
  have hd : Continuous (torusPartial j (gaugeMatrix S g)) :=
    continuous_torusPartial (hg.of_le (by simp)) j
  exact (had.clm_apply (oneFormComponent j A).continuous).sub (hr.clm_apply hd)

omit [FiniteDimensional ℝ 𝔤] in
private theorem tendsto_negHolderNorm_subtract [CompleteSpace 𝔤] {α : ℝ}
    (hα : α < 0) {u v : ℕ → TestDual 𝔤} {a b : TestDual 𝔤}
    (hu : ∀ k, IsDistribution (u k)) (hv : ∀ k, IsDistribution (v k))
    (ha : IsDistribution a) (hb : IsDistribution b)
    (hU : Tendsto (fun k => negHolderNorm α (u k - a)) atTop (𝓝 0))
    (hV : Tendsto (fun k => negHolderNorm α (v k - b)) atTop (𝓝 0)) :
    Tendsto (fun k => negHolderNorm α ((u k - v k) - (a - b))) atTop (𝓝 0) := by
  have hsum := hU.add hV
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun k => ?_)
  have hsplit : (u k - v k) - (a - b) = (u k - a) + -(v k - b) := by abel
  rw [hsplit, ← negHolderNorm_neg α (v k - b)]
  exact negHolderNorm_add_le_of_isDistribution hα ((hu k).sub ha) (((hv k).sub hb).neg)

private theorem exists_matrixGaugeActionConn_component_limit
    (S : YMHSetting n 𝔤 V) {κ : ℝ} {g : Torus2 → S.G} {A : TestDual (OneFormVal 𝔤)}
    (hg : IsHolderGauge S (1 - κ) g) (hA : A ∈ negHolderSpace (-κ)) (j : Fin 2) :
    ∃ v : TestDual 𝔤, IsDistribution v ∧
      ∀ (gSeq : ℕ → Torus2 → S.G) (hgs : ∀ k, IsSmoothGauge S (gSeq k))
        (f : ℕ → C(Torus2, OneFormVal 𝔤)) (u : ℕ → TestDual (OneFormVal 𝔤)),
        (∀ k, IsRepresentedBy (u k) (f k)) →
        Tendsto (fun k => holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S (gSeq k)))
          atTop (𝓝 0) →
        Tendsto (fun k => negHolderNorm (-κ) (u k - A)) atTop (𝓝 0) →
        Tendsto (fun k => negHolderNorm (-κ)
          (continuousFieldDual (oneFormComponent j
            ⟨S.matrixGaugeActionConn (gSeq k) (f k),
              continuous_matrixGaugeActionConn S (hgs k) (f k)⟩)
            - v)) atTop (𝓝 0) := by
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  let : CompleteSpace (GaugeMatrixSpace n) := FiniteDimensional.complete ℝ _
  have hκ : 0 < κ := by linarith [hg.2.1]
  have hκ₁ : κ < 1 := by linarith [hg.1]
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  obtain ⟨g₀, hg₀, hG₀⟩ := hg.2.2.2
  obtain ⟨hAdist, f₀, u₀, hu₀, hU₀⟩ := hA
  let fInit (k : ℕ) : C(Torus2, OneFormVal 𝔤) :=
    ⟨f₀ k, torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hu₀ k).1.continuous⟩
  let P := oneFormProj (E := 𝔤) j
  have hP₀ (k : ℕ) : IsRepresentedBy (testDualMapCLM P (u₀ k)) (oneFormComponent j (fInit k)) :=
    isRepresentedBy_oneFormComponent j (fInit k) (hu₀ k).2
  have hD₀ (k : ℕ) : IsDistribution (u₀ k) :=
    (hu₀ k).2.isDistribution (integrable_of_continuous_torus (fInit k).continuous)
  have hP₀lim := tendsto_negHolderNorm_testDualMapCLM P hα hAdist hD₀
    (tendsto_negHolderNorm_reverse hU₀)
  obtain ⟨L, hL, hAd⟩ := S.exists_lipschitz_matrixAdjointOperator
  obtain ⟨a, ha, hAlim⟩ := exists_gaugeOperatorProduct_limit hg
    (O := S.matrixAdjointOperator) (L := ⟨L, hL⟩) hAd S.norm_matrixAdjointOperator_le_one
    (hAdist.mapCLM P) (fun k => oneFormComponent j (fInit k))
    (fun k => testDualMapCLM P (u₀ k)) hP₀ hP₀lim
  let M₀ (k : ℕ) := smoothGaugeField S (g₀ k) (hg₀ k)
  have hM₀ (k : ℕ) := smoothGaugeField_contDiff S (g₀ k) (hg₀ k)
  obtain ⟨d, hd, hdlim⟩ := exists_continuousTorusPartial_limit_of_holderApproximation
    j hκ hκ₁ (gaugeMatrix S g) M₀ hM₀ hG₀
  let D₀ (k : ℕ) := continuousTorusPartial j (M₀ k) (hM₀ k)
  let R (g₁ : S.G) := S.matrixRightLieOperator ((g₁⁻¹).1 : GaugeMatrixSpace n)
  obtain ⟨b, hb, hBlim⟩ := exists_gaugeOperatorProduct_limit hg
    (O := R) (L := ‖S.matrixRightLieOperatorCLM‖₊) S.norm_sub_matrixRightLieOperator_inv_le
    S.norm_matrixRightLieOperator_inv_le hd.1 D₀ (fun k => continuousFieldDual (D₀ k))
    (fun k => isRepresentedBy_continuousFieldDual (D₀ k)) (hdlim M₀ hM₀ hG₀)
  refine ⟨a - b, ha.1.sub hb.1, fun gSeq hgs f u hu hG hU => ?_⟩
  have hdu (k : ℕ) : IsDistribution (u k) :=
    (hu k).isDistribution (integrable_of_continuous_torus (f k).continuous)
  have hPlim := tendsto_negHolderNorm_testDualMapCLM P hα hAdist hdu hU
  have hgcAd (k : ℕ) : Continuous (S.matrixAdjointOperator ∘ gSeq k) :=
    continuous_gaugeOperator (L := ⟨L, hL⟩) hAd (continuous_gaugeMatrix_of_smooth (hgs k))
  have hgcR (k : ℕ) : Continuous (R ∘ gSeq k) :=
    continuous_gaugeOperator (L := ‖S.matrixRightLieOperatorCLM‖₊)
      S.norm_sub_matrixRightLieOperator_inv_le (continuous_gaugeMatrix_of_smooth (hgs k))
  let M (k : ℕ) := smoothGaugeField S (gSeq k) (hgs k)
  have hM (k : ℕ) := smoothGaugeField_contDiff S (gSeq k) (hgs k)
  let D (k : ℕ) := continuousTorusPartial j (M k) (hM k)
  let U (k : ℕ) := mulContinuousField (S.matrixAdjointOperator ∘ gSeq k) (hgcAd k)
    (oneFormComponent j (f k))
  let W (k : ℕ) := mulContinuousField (R ∘ gSeq k) (hgcR k) (D k)
  have hUlim : Tendsto (fun k => negHolderNorm (-κ) (continuousFieldDual (U k) - a))
      atTop (𝓝 0) := hAlim gSeq hgcAd (fun k => oneFormComponent j (f k))
    (fun k => testDualMapCLM P (u k)) (fun k => isRepresentedBy_oneFormComponent j (f k) (hu k))
    hG hPlim
  have hWlim : Tendsto (fun k => negHolderNorm (-κ) (continuousFieldDual (W k) - b))
      atTop (𝓝 0) := hBlim gSeq hgcR D (fun k => continuousFieldDual (D k))
    (fun k => isRepresentedBy_continuousFieldDual (D k)) hG (hdlim M hM hG)
  have hlim := tendsto_negHolderNorm_subtract hα
    (fun k => isDistribution_continuousFieldDual (U k))
    (fun k => isDistribution_continuousFieldDual (W k)) ha.1 hb.1 hUlim hWlim
  refine hlim.congr fun k => ?_
  let target := oneFormComponent j
    ⟨S.matrixGaugeActionConn (gSeq k) (f k), continuous_matrixGaugeActionConn S (hgs k) (f k)⟩
  have hRep : IsRepresentedBy (continuousFieldDual (U k) - continuousFieldDual (W k)) target :=
    IsRepresentedBy.sub (isRepresentedBy_continuousFieldDual (U k))
    (isRepresentedBy_continuousFieldDual (W k))
    (integrable_of_continuous_torus (U k).continuous)
    (integrable_of_continuous_torus (W k).continuous)
  exact congrArg (fun z => negHolderNorm (-κ) (z - (a - b)))
    (hRep.testDual_eq (isRepresentedBy_continuousFieldDual target))

private theorem eq_of_isGaugeActionConn (S : YMHSetting n 𝔤 V)
    {κ : ℝ} {g : Torus2 → S.G} {A B B' : TestDual (OneFormVal 𝔤)}
    (hAction : IsGaugeActionConn S κ g A B) (hB' : IsGaugeActionConn S κ g A B')
    (hBd : IsDistribution B) : B' = B := by
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  have hα : -κ < 0 := by linarith [hAction.1.2.1]
  obtain ⟨gSeq, hgs, hG⟩ := hAction.1.2.2.2
  obtain ⟨_, ASeq, uA, hASeq, hU⟩ := hAction.2.1
  let f (k : ℕ) : C(Torus2, OneFormVal 𝔤) :=
    ⟨ASeq k, torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hASeq k).1.continuous⟩
  let w (k : ℕ) : C(Torus2, OneFormVal 𝔤) :=
    ⟨S.matrixGaugeActionConn (gSeq k) (f k), continuous_matrixGaugeActionConn S (hgs k) (f k)⟩
  let uB (k : ℕ) := continuousFieldDual (w k)
  have hCheck (k : ℕ) : IsSmoothGauge S (gSeq k) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ASeq k ∘ torusProj) ∧
      IsSmoothGaugeActionConn S (gSeq k) (ASeq k) (w k) ∧
      IsRepresentedBy (uA k) (ASeq k) ∧ IsRepresentedBy (uB k) (w k) :=
    ⟨hgs k, (hASeq k).1, S.isSmoothGaugeActionConn_matrixGaugeActionConn (gSeq k) (hgs k) (ASeq k),
      (hASeq k).2, isRepresentedBy_continuousFieldDual (w k)⟩
  have hl := hAction.2.2 gSeq ASeq (fun k => w k) uA uB hCheck hG hU
  have hl' := hB'.2.2 gSeq ASeq (fun k => w k) uA uB hCheck hG hU
  obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.mp hl' 1 one_pos).exists
  have hd : IsDistribution (B' - uB j) := by
    by_contra h
    exact (ne_top_of_le_ne_top ENNReal.one_ne_top hj) (by simp [negHolderNorm, h])
  have huBd (k : ℕ) : IsDistribution (uB k) := isDistribution_continuousFieldDual (w k)
  have hd' : IsDistribution B' := by
    simpa only [sub_add_cancel] using hd.add (huBd j)
  exact eq_of_tendsto_negHolderNorm hα huBd hd' hBd
    (tendsto_negHolderNorm_reverse hl') (tendsto_negHolderNorm_reverse hl)

private theorem exists_isGaugeActionConn_and_isDistribution (S : YMHSetting n 𝔤 V)
    {κ : ℝ} {g : Torus2 → S.G} {A : TestDual (OneFormVal 𝔤)}
    (hg : IsHolderGauge S (1 - κ) g) (hA : A ∈ negHolderSpace (-κ)) :
    ∃ B : TestDual (OneFormVal 𝔤), IsGaugeActionConn S κ g A B ∧ IsDistribution B := by
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  have hα : -κ < 0 := by linarith [hg.2.1]
  choose c hc hcLim using fun j => exists_matrixGaugeActionConn_component_limit S hg hA j
  let B : TestDual (OneFormVal 𝔤) := oneFormTestDual c
  have hBd : IsDistribution B := isDistribution_oneFormTestDual hc
  have hAction : IsGaugeActionConn S κ g A B := by
    refine ⟨hg, hA, ?_⟩
    intro gSeq ASeq BSeq uA uB hSeq hG hU
    have hgs (k : ℕ) := (hSeq k).1
    let f (k : ℕ) : C(Torus2, OneFormVal 𝔤) :=
      ⟨ASeq k, torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hSeq k).2.1.continuous⟩
    let w (k : ℕ) : C(Torus2, OneFormVal 𝔤) :=
      ⟨S.matrixGaugeActionConn (gSeq k) (f k), continuous_matrixGaugeActionConn S (hgs k) (f k)⟩
    have hRepA (k : ℕ) : IsRepresentedBy (uA k) (f k) := (hSeq k).2.2.2.1
    have hRepB (k : ℕ) : IsRepresentedBy (uB k) (w k) := by
      have hB : BSeq k = ⇑(w k) := eq_matrixGaugeActionConn_of_smooth S (hSeq k).2.2.1
      exact hB ▸ (hSeq k).2.2.2.2
    have huB (k : ℕ) : IsDistribution (uB k) :=
      (hRepB k).isDistribution (integrable_of_continuous_torus (w k).continuous)
    have hlim : Tendsto (fun k => negHolderNorm (-κ) (uB k - B)) atTop (𝓝 0) := by
      refine tendsto_negHolderNorm_oneForm_of_proj hα huB hBd (fun j => ?_)
      have hProj (k : ℕ) : testDualMapCLM (oneFormProj j) (uB k) =
          continuousFieldDual (oneFormComponent j (w k)) :=
        (isRepresentedBy_oneFormComponent j (w k) (hRepB k)).testDual_eq
          (isRepresentedBy_continuousFieldDual _)
      have hBproj : testDualMapCLM (oneFormProj j) B = c j := proj_oneFormTestDual c j
      have hUrev : Tendsto (fun k => negHolderNorm (-κ) (uA k - A)) atTop (𝓝 0) :=
        tendsto_negHolderNorm_reverse hU
      have hComponent : Tendsto (fun k => negHolderNorm (-κ)
          (continuousFieldDual (oneFormComponent j (w k)) - c j)) atTop (𝓝 0) :=
        hcLim j gSeq hgs f uA hRepA hG hUrev
      refine hComponent.congr fun k => ?_
      rw [testDualMapCLM_sub, hProj k, hBproj]
    exact hlim.congr fun k => by
      simpa only [neg_sub] using (negHolderNorm_neg (-κ) (uB k - B)).symm
  exact ⟨B, hAction, hBd⟩

/-- The affine matrix gauge action extends uniquely to little negative Hölder connections. -/
theorem existsUnique_isGaugeActionConn_of_multiplier (S : YMHSetting n 𝔤 V)
    {κ : ℝ} {g : Torus2 → S.G} {A : TestDual (OneFormVal 𝔤)}
    (hg : IsHolderGauge S (1 - κ) g) (hA : A ∈ negHolderSpace (-κ)) :
    ∃! B : TestDual (OneFormVal 𝔤), IsGaugeActionConn S κ g A B := by
  obtain ⟨B, hAction, hBd⟩ := exists_isGaugeActionConn_and_isDistribution S hg hA
  exact ⟨B, hAction, fun _ hB' => eq_of_isGaugeActionConn S hAction hB' hBd⟩

end YangMillsGlobal

end
