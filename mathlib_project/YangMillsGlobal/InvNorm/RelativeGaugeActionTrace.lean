/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
import YangMillsGlobal.Gauge.ConnectionActionLimit
import YangMillsGlobal.Gauge.HolderMultiplierExtension
import YangMillsGlobal.Gauge.MatrixRepresentation
import YangMillsGlobal.Gauge.NegHolderCompleteness
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.InvNorm.HolderGaugeOperations
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.Gauge.BackgroundGaugeYangMills

/-! # Composition of rough gauge actions with a common source -/

public section

open Filter Set
open scoped ContDiff ENNReal NNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal.YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

private theorem tendsto_holderNormLtOne_gaugeMatrix_relative {α : ℝ}
    {g g' : Torus2 → S.G} (hg : IsHolderGauge S α g) (hg' : IsHolderGauge S α g')
    {gs gs' : ℕ → Torus2 → S.G}
    (hl : Tendsto (fun k => holderNormLtOne α (gaugeMatrix S g - gaugeMatrix S (gs k)))
      atTop (𝓝 0))
    (hl' : Tendsto (fun k => holderNormLtOne α (gaugeMatrix S g' - gaugeMatrix S (gs' k)))
      atTop (𝓝 0)) :
    Tendsto (fun k => holderNormLtOne α
      (gaugeMatrix S (g' * g⁻¹) - gaugeMatrix S (gs' k * (gs k)⁻¹))) atTop (𝓝 0) := by
  have hα : 0 < α ∧ α < 1 := ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hg.1, hg.2.1⟩
  have hlInv : Tendsto (fun k => holderNormLtOne α (gaugeMatrix S g⁻¹ - gaugeMatrix S (gs k)⁻¹))
      atTop (𝓝 0) := by
    refine hl.congr fun k => ?_
    have hEq : gaugeMatrix S g⁻¹ - gaugeMatrix S (gs k)⁻¹ =
        fun x => ((gaugeMatrix S g - gaugeMatrix S (gs k)) x).transpose := by
      funext x
      simp only [Pi.sub_apply, S.gaugeMatrix_inv_eq_transpose, Matrix.transpose_sub]
    rw [hEq, holderNormLtOne_matrix_transpose]
  refine (tendsto_holderNormLtOne_clm_apply_sub hα (gaugeMatrixMulCLM (n := n))
    hg'.2.2.1 (S.isHolderGauge_inv hg).2.2.1 hl' hlInv).congr fun k => ?_
  apply congrArg (holderNormLtOne α)
  funext x
  simp only [Pi.sub_apply, S.gaugeMatrix_mul, gaugeMatrixMulCLM_apply]

private theorem contDiff_matrixGaugeActionConn {g : Torus2 → S.G}
    {A : Torus2 → OneFormVal 𝔤} (hg : IsSmoothGauge S g)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) :
    ContDiff ℝ (⊤ : ℕ∞) (S.matrixGaugeActionConn g A ∘ torusProj) := by
  have hGauge : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S g (torusProj z.2)) :=
    hg.comp contDiff_snd
  have hConn : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => A (torusProj z.2)) :=
    hA.comp contDiff_snd
  have hSlab := S.contDiffOn_matrixGaugeActionConn_Ioc (T := 1)
    (g := fun _ => g) (U := fun _ => A) hGauge.contDiffOn hConn.contDiffOn
  exact contDiff_torus_slice (f := fun _ => S.matrixGaugeActionConn g A)
    (I := Ioc 0 1) hSlab (t := 1) ⟨zero_lt_one, le_rfl⟩

/-- Two connection actions on the same rough datum are related by the relative gauge. -/
theorem isGaugeActionConn_relative
    {κ : ℝ} (hκ : 0 < κ) {g g' : Torus2 → S.G}
    {A₀ A A' : TestDual (OneFormVal 𝔤)}
    (h₁ : IsGaugeActionConn S κ g A₀ A) (h₂ : IsGaugeActionConn S κ g' A₀ A')
    (hA : A ∈ negHolderSpace (-κ)) (hA' : A' ∈ negHolderSpace (-κ)) :
    IsGaugeActionConn S κ (g' * g⁻¹) A A' := by
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  have hRel := S.isHolderGauge_mul h₂.1 (S.isHolderGauge_inv h₁.1)
  obtain ⟨Y, hY, _⟩ := existsUnique_isGaugeActionConn_of_multiplier S hRel hA
  obtain ⟨gs, hgs, hgl⟩ := h₁.1.2.2.2
  obtain ⟨gs', hgs', hgl'⟩ := h₂.1.2.2.2
  obtain ⟨_, seq, u, hu, hul⟩ := h₁.2.1
  let B (k : ℕ) := S.matrixGaugeActionConn (gs k) (seq k)
  let C (k : ℕ) := S.matrixGaugeActionConn (gs' k) (seq k)
  have hBs (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (B k ∘ torusProj) :=
    S.contDiff_matrixGaugeActionConn (hgs k) (hu k).1
  have hCs (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (C k ∘ torusProj) :=
    S.contDiff_matrixGaugeActionConn (hgs' k) (hu k).1
  let f (k : ℕ) : C(Torus2, OneFormVal 𝔤) :=
    ⟨B k, torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hBs k).continuous⟩
  let q (k : ℕ) : C(Torus2, OneFormVal 𝔤) :=
    ⟨C k, torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hCs k).continuous⟩
  let v (k : ℕ) := torusContinuousTestDual (f k)
  let w (k : ℕ) := torusContinuousTestDual (q k)
  have hv (k : ℕ) : IsRepresentedBy (v k) (B k) := isRepresentedBy_torusContinuousTestDual (f k)
  have hw (k : ℕ) : IsRepresentedBy (w k) (C k) := isRepresentedBy_torusContinuousTestDual (q k)
  have hB := h₁.2.2 gs seq B u v
    (fun k => ⟨hgs k, (hu k).1, S.isSmoothGaugeActionConn_matrixGaugeActionConn _ (hgs k) _,
      (hu k).2, hv k⟩) hgl hul
  have hC := h₂.2.2 gs' seq C u w
    (fun k => ⟨hgs' k, (hu k).1, S.isSmoothGaugeActionConn_matrixGaugeActionConn _ (hgs' k) _,
      (hu k).2, hw k⟩) hgl' hul
  let krel (k : ℕ) := gs' k * (gs k)⁻¹
  have hAct (k : ℕ) : IsSmoothGaugeActionConn S (krel k) (B k) (C k) := by
    have hk := S.isSmoothGauge_mul (hgs' k) (S.isSmoothGauge_inv (hgs k))
    have h := S.isSmoothGaugeActionConn_matrixGaugeActionConn (krel k) hk (B k)
    rwa [show S.matrixGaugeActionConn (krel k) (B k) = C k from
      S.matrixGaugeActionConn_relative (hgs k) (hgs' k) (seq k)] at h
  have hRelLim := S.tendsto_holderNormLtOne_gaugeMatrix_relative h₁.1 h₂.1 hgl hgl'
  have hYlim := hY.2.2 krel B C v w
    (fun k => ⟨(hAct k).1, hBs k, hAct k, hv k, hw k⟩) hRelLim hB
  obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.mp hYlim 1 one_pos).exists
  have hDiff : IsDistribution (Y - w j) := by
    by_contra h
    exact (ne_top_of_le_ne_top ENNReal.one_ne_top hj) (by simp [negHolderNorm, h])
  have hwD (k : ℕ) : IsDistribution (w k) := isDistribution_torusContinuousTestDual (q k)
  have hYD : IsDistribution Y := by simpa only [sub_add_cancel] using hDiff.add (hwD j)
  have hEq := eq_of_tendsto_negHolderNorm (neg_lt_zero.mpr hκ) hwD hYD hA'.1
    (hYlim.congr fun k => by rw [← negHolderNorm_neg (-κ) (Y - w k), neg_sub])
    (hC.congr fun k => by rw [← negHolderNorm_neg (-κ) (A' - w k), neg_sub])
  exact hEq ▸ hY

/-- Two Higgs actions on the same rough datum are related by the relative gauge. -/
theorem isGaugeActionHiggs_relative
    {κ : ℝ} (hκ : 0 < κ)
    {g g' : Torus2 → S.G} {Φ₀ Φ Φ' : TestDual V}
    (h₁ : IsGaugeActionHiggs S κ g Φ₀ Φ)
    (h₂ : IsGaugeActionHiggs S κ g' Φ₀ Φ')
    (hΦ : Φ ∈ negHolderSpace (-κ))
    (hΦ' : Φ' ∈ negHolderSpace (-κ)) :
    IsGaugeActionHiggs S κ (g' * g⁻¹) Φ Φ' := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  have hg := h₁.1
  have hg' := h₂.1
  have hrel : IsHolderGauge S (1 - κ) (g' * g⁻¹) :=
    S.isHolderGauge_mul hg' (S.isHolderGauge_inv hg)
  have hκβ : κ < 1 - κ := by linarith [hg.1]
  have hβ : 0 < 1 - κ := hκ.trans hκβ
  let β := (1 - κ).toNNReal
  have hβcast : (β : ℝ) = 1 - κ := Real.coe_toNNReal _ hβ.le
  have hκβ' : κ < β := by rw [hβcast]; exact hκβ
  have hβ₁ : (β : ℝ) < 1 := by rw [hβcast]; exact hg.2.1
  have hcont (q : Torus2 → S.G) (hq : IsSmoothGauge S q) :
      Continuous (fun x => S.representationOperator (q x)) :=
    S.continuous_representationOperator_comp
      (torusProj_isOpenQuotientMap.continuous_comp_iff.mp hq.continuous)
  -- Fixed relative multiplier and its continuous-field limit `v` on `Φ`.
  obtain ⟨L, hHolder⟩ := S.exists_holderWith_representationOperator hrel
  have hM : Continuous (fun x => S.representationOperator ((g' * g⁻¹) x)) :=
    hHolder.continuous (NNReal.coe_pos.mp (hβcast.symm ▸ hβ))
  obtain ⟨hΦd, ξ, uξ, hξ, hξlim⟩ := hΦ
  let Fξ (k : ℕ) : C(Torus2, V) := ⟨ξ k,
    torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hξ k).1.continuous⟩
  have hRepξ (k : ℕ) : IsRepresentedBy (uξ k) (Fξ k) := (hξ k).2
  have hξlim' : Tendsto (fun k => negHolderNorm (-κ) (uξ k - Φ)) atTop (𝓝 0) :=
    hξlim.congr fun k => by rw [← negHolderNorm_neg (-κ) (Φ - uξ k), neg_sub]
  obtain ⟨v, hv, hV⟩ := exists_negHolderSpace_mulContinuousField_limit hκ hκβ' hβ₁
    hM (B := 1) (fun x => S.norm_representationOperator_le _) hHolder
    hΦd Fξ uξ hRepξ hξlim'
  let M₀ : C(Torus2, V →L[ℝ] V) := ⟨fun x => S.representationOperator ((g' * g⁻¹) x), hM⟩
  -- Any smooth gauge approximation of `g' * g⁻¹` carries continuous approximants of `Φ` to `v`.
  have hKey (gSeq : ℕ → Torus2 → S.G) (hgSeq : ∀ k, IsSmoothGauge S (gSeq k))
      (hGlim : Tendsto (fun k => holderNormLtOne (1 - κ)
        (gaugeMatrix S (g' * g⁻¹) - gaugeMatrix S (gSeq k))) atTop (𝓝 0))
      (q : ℕ → C(Torus2, V)) (w : ℕ → TestDual V)
      (hRep : ∀ k, IsRepresentedBy (w k) (q k))
      (hlim : Tendsto (fun k => negHolderNorm (-κ) (w k - Φ)) atTop (𝓝 0)) :
      Tendsto (fun k => negHolderNorm (-κ) (continuousFieldDual (mulContinuousField
        (fun x => S.representationOperator (gSeq k x)) (hcont _ (hgSeq k)) (q k)) - v))
        atTop (𝓝 0) := by
    let Mk (k : ℕ) : C(Torus2, V →L[ℝ] V) :=
      ⟨fun x => S.representationOperator (gSeq k x), hcont _ (hgSeq k)⟩
    have hTc : Tendsto Mk atTop (𝓝 M₀) :=
      S.tendsto_representationOperatorField_of_holderNormLtOne hβ hg.2.1 gSeq hM
        (fun k => hcont _ (hgSeq k)) hGlim
    obtain ⟨L', _, hHold⟩ :=
      S.exists_eventually_holderWith_representationOperator hrel gSeq hGlim
    have hBounds : ∀ᶠ k in atTop, (∀ x, ‖Mk k x‖ ≤ (1 : ℝ)) ∧ HolderWith L' β (Mk k) :=
      hHold.mono fun k hk => ⟨fun x => S.norm_representationOperator_le (gSeq k x), hk⟩
    exact tendsto_negHolderNorm_mulContinuousField_of_approximation (E := V) (F := V)
      hκ hκβ' hβ₁ M₀ Mk hTc hBounds Fξ q uξ w hΦd hv.1 hRepξ hRep hξlim' hlim hV
  -- Common smooth approximants: identify `Φ' = v`.
  obtain ⟨gs, hgs, hgLim⟩ := hg.2.2.2
  obtain ⟨gs', hgs', hg'Lim⟩ := hg'.2.2.2
  let hs (k : ℕ) : Torus2 → S.G := gs' k * (gs k)⁻¹
  have hhs (k : ℕ) : IsSmoothGauge S (hs k) :=
    S.isSmoothGauge_mul (hgs' k) (S.isSmoothGauge_inv (hgs k))
  have hhLim : Tendsto (fun k => holderNormLtOne (1 - κ)
      (gaugeMatrix S (g' * g⁻¹) - gaugeMatrix S (hs k))) atTop (𝓝 0) :=
    S.tendsto_holderNormLtOne_gaugeMatrix_relative hg hg' hgLim hg'Lim
  obtain ⟨_, f₀, u₀, hf₀, hf₀lim⟩ := h₁.2.1
  let F₀ (k : ℕ) : C(Torus2, V) := ⟨f₀ k,
    torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hf₀ k).1.continuous⟩
  let q (k : ℕ) : C(Torus2, V) :=
    mulContinuousField (fun x => S.representationOperator (gs k x)) (hcont _ (hgs k)) (F₀ k)
  let q' (k : ℕ) : C(Torus2, V) :=
    mulContinuousField (fun x => S.representationOperator (gs' k x)) (hcont _ (hgs' k)) (F₀ k)
  have hΦlim : Tendsto (fun k => negHolderNorm (-κ) (Φ - continuousFieldDual (q k)))
      atTop (𝓝 0) :=
    h₁.2.2 gs f₀ u₀ (fun k => continuousFieldDual (q k))
      (fun k => ⟨hgs k, (hf₀ k).1, (hf₀ k).2, isRepresentedBy_continuousFieldDual _⟩)
      hgLim hf₀lim
  have hΦ'lim : Tendsto (fun k => negHolderNorm (-κ) (Φ' - continuousFieldDual (q' k)))
      atTop (𝓝 0) :=
    h₂.2.2 gs' f₀ u₀ (fun k => continuousFieldDual (q' k))
      (fun k => ⟨hgs' k, (hf₀ k).1, (hf₀ k).2, isRepresentedBy_continuousFieldDual _⟩)
      hg'Lim hf₀lim
  have hq'eq (k : ℕ) : mulContinuousField (fun x => S.representationOperator (hs k x))
      (hcont _ (hhs k)) (q k) = q' k := by
    ext x
    change S.representationOperator (gs' k x * (gs k x)⁻¹)
        (S.representationOperator (gs k x) (f₀ k x)) =
      S.representationOperator (gs' k x) (f₀ k x)
    rw [← mul_apply_eq_comp, ← S.representationOperator_mul, inv_mul_cancel_right]
  have hvlim₁ := hKey hs hhs hhLim q (fun k => continuousFieldDual (q k))
    (fun k => isRepresentedBy_continuousFieldDual _)
    (hΦlim.congr fun k => by rw [← negHolderNorm_neg (-κ) (Φ - _), neg_sub])
  have hvlim₂ : Tendsto (fun k => negHolderNorm (-κ) (continuousFieldDual (q' k) - v))
      atTop (𝓝 0) :=
    hvlim₁.congr fun k => by rw [hq'eq k]
  have hΦ'v : Φ' = v :=
    eq_of_tendsto_negHolderNorm hα (fun k => isDistribution_continuousFieldDual (q' k))
      hΦ'.1 hv.1
      (hΦ'lim.congr fun k => by rw [← negHolderNorm_neg (-κ) (Φ' - _), neg_sub]) hvlim₂
  rw [hΦ'v]
  -- Defining limit property of the relative action.
  refine ⟨hrel, ⟨hΦd, ξ, uξ, hξ, hξlim⟩, ?_⟩
  intro gSeq ΞSeq uΞ uΨ hSeq hGlim hΞlim
  let Ξ (k : ℕ) : C(Torus2, V) := ⟨ΞSeq k,
    torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hSeq k).2.1.continuous⟩
  have hLim := hKey gSeq (fun k => (hSeq k).1) hGlim Ξ uΞ (fun k => (hSeq k).2.2.1)
    (hΞlim.congr fun k => by rw [← negHolderNorm_neg (-κ) (Φ - uΞ k), neg_sub])
  have huΨ (k : ℕ) : uΨ k = continuousFieldDual (mulContinuousField
      (fun x => S.representationOperator (gSeq k x)) (hcont _ (hSeq k).1) (Ξ k)) :=
    (hSeq k).2.2.2.testDual_eq (isRepresentedBy_continuousFieldDual _)
  refine hLim.congr fun k => ?_
  calc
    _ = negHolderNorm (-κ) (v - continuousFieldDual (mulContinuousField
          (fun x => S.representationOperator (gSeq k x)) (hcont _ (hSeq k).1) (Ξ k))) := by
      rw [← negHolderNorm_neg (-κ) (continuousFieldDual _ - v), neg_sub]
    _ = _ := congrArg (fun u => negHolderNorm (-κ) (v - u)) (huΨ k).symm

end YangMillsGlobal.YMHSetting

end
