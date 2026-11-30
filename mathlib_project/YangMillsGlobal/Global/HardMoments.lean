/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import YangMillsGlobal.Frozen.Section11.ModifiedIterationConsumerBounds
public import YangMillsGlobal.Frozen.Section11.ModifiedIterationStatement
public import YangMillsGlobal.Frozen.Section11.ModifiedIterationStepBoundsAt
public import YangMillsGlobal.Frozen.Section11.ModifiedIterationUniformAt
public import YangMillsGlobal.Frozen.Section11.OrdinaryBasicBounds
public import YangMillsGlobal.Frozen.Section11.RestartState
public import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Frozen.Section11.ModifiedIterationConsumerEstimates
import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Heat.CovHeatPropagationLinear
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.InvNorm.GaugeInvNormSlabConnection
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundRestartIdentification

/-! # Mixed-order endpoint bounds and unconditional stopped moments -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace YangMillsGlobal

section Norms

open scoped ContDiff

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#95; M3). The global Higgs norm evaluates on the unique smooth flow. -/
private theorem hardGlobalHiggsNorm_eq (S : YMHSetting n 𝔤 V) {κ α ε₀ δ r γ₀ : ℝ}
    {A : Torus2 → OneFormVal 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsSmoothYMFlowFrom S A B) (v₀ : TestDual V) :
    globalCovHolderNorm S (higgsAct S) κ α ε₀ δ r γ₀ A v₀ =
      covHolderNorm (higgsAct S) κ α
        (min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A)).toReal B v₀ := by
  let T := (min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A)).toReal
  unfold globalCovHolderNorm
  refine le_antisymm (iInf_le_of_le B (iInf_le_of_le hB le_rfl)) ?_
  refine le_iInf fun B' => le_iInf fun hB' => ?_
  have hEq (s : ℝ) (hs : s ∈ Ioc 0 T) : B s = B' s :=
    isSmoothYMFlowFrom_unique_on_Ici S B B' hB hB' s hs.1.le
  unfold covHolderNorm
  refine le_iInf fun v => le_iInf fun hv => ?_
  have hv' : IsCovHeatPropagation (higgsAct S) κ T B v₀ v := by
    refine ⟨⟨hv.1.1, fun t ht x => ?_⟩, hv.2⟩
    change HasDerivAt _ (covLap (higgsAct S) (B t) (v t) x) t
    rw [hEq t (interior_subset ht)]
    exact hv.1.2 t ht x
  refine iInf_le_of_le v (iInf_le_of_le hv' (le_of_eq ?_))
  unfold covHolderNormOf
  congr 1
  exact iSup_congr fun s => iSup_congr fun hs => by simp only [hEq s hs]

/-- Internal (#95; M3). The weighted profile is subadditive with a stronger order
on the second summand. -/
private theorem hardProfile_add_le {E : Type*} [NormedAddCommGroup E]
    {D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E} {κ T : ℝ}
    (hκ : 0 ≤ κ) (hT : T ≤ 1) {v w : ℝ → Torus2 → E}
    (hD : ∀ s ∈ Ioc 0 T, ∀ i, D s i ((v + w) s) = D s i (v s) + D s i (w s)) :
    covHolderNormOf D (-κ) T (v + w) ≤
      covHolderNormOf D (-κ) T v + covHolderNormOf D 0 T w := by
  have hSup (f g : Torus2 → E) :
      (⨆ x, ‖(f + g) x‖ₑ) ≤ (⨆ x, ‖f x‖ₑ) + (⨆ x, ‖g x‖ₑ) := by
    refine iSup_le fun x => ?_
    have h := ENNReal.ofReal_le_ofReal (norm_add_le (f x) (g x))
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
      ofReal_norm] at h
    exact h.trans (add_le_add (le_iSup (fun x => ‖f x‖ₑ) x) (le_iSup (fun x => ‖g x‖ₑ) x))
  have hWeight {s b : ℝ} (hs : s ∈ Ioc 0 T) :
      ENNReal.ofReal (min (s ^ ((κ + b) / 2)) 1) ≤ ENNReal.ofReal (min (s ^ (b / 2)) 1) :=
    ENNReal.ofReal_le_ofReal (min_le_min
      (Real.rpow_le_rpow_of_exponent_ge hs.1 (hs.2.trans hT) (by linarith)) le_rfl)
  unfold covHolderNormOf
  simp only [neg_neg, neg_zero, zero_add, zero_div]
  refine max_le ?_ ?_
  · refine iSup₂_le fun s hs => ?_
    have h := mul_le_mul' (le_refl (ENNReal.ofReal (min (s ^ (κ / 2)) 1))) (hSup (v s) (w s))
    rw [mul_add] at h
    have hw : ENNReal.ofReal (min (s ^ (κ / 2)) 1) ≤ ENNReal.ofReal (min (s ^ (0 : ℝ)) 1) := by
      simpa only [add_zero, zero_div] using hWeight (b := 0) hs
    exact h.trans (add_le_add
      (le_max_of_le_left (le_iSup_of_le s (le_iSup_of_le hs le_rfl)))
      (le_max_of_le_left (le_iSup_of_le s (le_iSup_of_le hs (mul_le_mul' hw le_rfl)))))
  · refine iSup₂_le fun s hs => ?_
    have hsum : (∑ i : Fin 2, ⨆ x, ‖D s i ((v + w) s) x‖ₑ) ≤
        (∑ i : Fin 2, ⨆ x, ‖D s i (v s) x‖ₑ) + (∑ i : Fin 2, ⨆ x, ‖D s i (w s) x‖ₑ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by rw [hD s hs i]; exact hSup _ _
    have h := mul_le_mul' (le_refl (ENNReal.ofReal (min (s ^ ((κ + 1) / 2)) 1))) hsum
    rw [mul_add] at h
    exact h.trans (add_le_add
      (le_max_of_le_right (le_iSup_of_le s (le_iSup_of_le hs le_rfl)))
      (le_max_of_le_right (le_iSup_of_le s (le_iSup_of_le hs
        (mul_le_mul' (hWeight (b := 1) hs) le_rfl)))))

/-- Internal (#95; M3). A finite infimum over certificates supplies a certificate. -/
private theorem hard_exists_of_iInf_ne_top {ι : Type*} {P : ι → Prop} {f : ι → ℝ≥0∞}
    (h : (⨅ i, ⨅ _ : P i, f i) ≠ ⊤) : ∃ i, P i := by
  by_contra hEx
  exact h (iInf_eq_top.2 fun i => iInf_eq_top.2 fun hi => (hEx ⟨i, hi⟩).elim)

/-- Internal (#95; M3). Evaluate the linear and residual infima by uniqueness and
use the sum of their propagations as a witness for the total. -/
private theorem hardPropagation_add_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ T : ℝ} (hκ : 0 ≤ κ) (hT : T ≤ 1)
    {L : ℝ → (Torus2 → E) → Torus2 → E}
    {D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E}
    (hUnique : ∀ {u₀ v w}, IsPropagationFrom L κ T u₀ v → IsPropagationFrom L κ T u₀ w →
      EqOn v w (Ioc 0 T))
    (hAdd : ∀ {u₀ w₀ v w}, IsPropagationFrom L κ T u₀ v → IsPropagationFrom L κ T w₀ w →
      IsPropagationFrom L κ T (u₀ + w₀) (v + w) ∧
        ∀ s ∈ Ioc 0 T, ∀ i, D s i ((v + w) s) = D s i (v s) + D s i (w s))
    (u U : TestDual E) :
    let N := fun α u₀ => ⨅ v, ⨅ _ : IsPropagationFrom L κ T u₀ v, covHolderNormOf D α T v
    N (-κ) u ≤ N (-κ) U + N 0 (u - U) := by
  intro N
  by_cases hU : N (-κ) U = ⊤
  · rw [hU, top_add]
    exact le_top
  by_cases hR : N 0 (u - U) = ⊤
  · rw [hR, add_top]
    exact le_top
  obtain ⟨v, hv⟩ := hard_exists_of_iInf_ne_top hU
  obtain ⟨w, hw⟩ := hard_exists_of_iInf_ne_top hR
  have hEq {α u₀ v} (hv : IsPropagationFrom L κ T u₀ v) :
      N α u₀ = covHolderNormOf D α T v := by
    refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl)) ?_
    exact le_iInf fun w => le_iInf fun hw => (covHolderNormOf_congr_Ioc D α T (hUnique hv hw)).le
  obtain ⟨hSum, hD⟩ := hAdd hv hw
  rw [add_sub_cancel] at hSum
  rw [hEq hv, hEq hw]
  calc
    N (-κ) u ≤ covHolderNormOf D (-κ) T (v + w) :=
      iInf_le_of_le (v + w) (iInf_le_of_le hSum le_rfl)
    _ ≤ _ := hardProfile_add_le hκ hT hD

/-- Internal (#95; M3). The two negative-order rough norms are controlled by the
corresponding linear norms and order-zero remainders on the same carrier. -/
theorem hardRoughNorms_le_linear_add_remainder_internal
    (S : YMHSetting n 𝔤 V) {ϰ a ε₀ δ γ₀ : ℝ}
    (ha : 0 ≤ a) (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) (hδ : 0 < δ)
    (b : RestartState S ϰ a ε₀ δ γ₀)
    (U : TestDual (OneFormVal 𝔤)) (Z : TestDual V) :
    let z := b.val.1
    let κ := kappaOf ϰ
    let r := rOf ϰ
    let NA := fun α u =>
      globalCovHolderNormCurv S S.bracket κ α ε₀ δ r γ₀ z.Aplus u
    let NH := fun α u =>
      globalCovHolderNorm S (higgsAct S) κ α ε₀ δ r γ₀ z.Aplus u
    NA (-κ) z.Aminus ≤ NA (-κ) U + NA 0 (z.Aminus - U) ∧
    NH (-κ) z.Hminus ≤ NH (-κ) Z + NH 0 (z.Hminus - Z) := by
  intro z κ r NA NH
  let T := (min (timeScale1 S ε₀ δ r γ₀ z.Aplus 0) (timeScale2 S ε₀ z.Aplus)).toReal
  have hNA : NA (-κ) z.Aminus ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.rpow_lt_top_of_nonneg ha (by simp)).ne b.property.2.2.2.1
  obtain ⟨B, hB⟩ := hard_exists_of_iInf_ne_top hNA
  have hT : 0 < T := ENNReal.toReal_pos
    (timeScale_pos S r γ₀ hε₀ hδ b.property.2.1).ne'
    (AdmissibleRestart.min_timeScale_ne_top S ε₀ δ r γ₀ z.Aplus 0)
  have hT₁ : T ≤ 1 := calc
    T ≤ (ENNReal.ofReal ε₀).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((min_le_left _ _).trans (AdmissibleRestart.timeScale1_le_ofReal_eps S ε₀ δ r γ₀ z.Aplus 0))
    _ = ε₀ := ENNReal.toReal_ofReal hε₀.le
    _ ≤ 1 := hε₁
  have hBI : IsYMFlowOn S (Icc 0 T) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  have hBs (s : ℝ) (hs : s ∈ Ioc 0 T) := contDiff_torusLift_slice hBI.1 (Ioc_subset_Icc_self hs)
  dsimp only [NA, NH]
  constructor
  · simp only [globalCovHolderNormCurv_eq_covHolderNormCurv_of_isSmoothYMFlowFrom S _ hB]
    refine hardPropagation_add_le hκ.le hT₁
      (L := fun s => covLapCurv S S.bracket (B s))
      (D := fun s i => covDOneForm S.bracket (B s) i) ?_ ?_ _ _
    · intro u₀ v w hv hw
      exact (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ' hT hT₁ hBI
        (hv.mem_negHolderSpace_of_nonneg_horizon hT.le)).2 v w hv hw
    · intro u₀ w₀ v w hv hw
      refine ⟨IsCovHeatPropagationCurv.add S hκ (fun s hs => (hBs s hs).of_le (by simp)) hv hw, ?_⟩
      intro s hs i
      funext x
      apply PiLp.ext
      intro j
      let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
      have hv' := p.contDiff.comp (contDiff_torusLift_slice hv.1.1 hs)
      have hw' := p.contDiff.comp (contDiff_torusLift_slice hw.1.1 hs)
      change covD S.bracket (B s) i (fun y => v s y j + w s y j) x =
        covD S.bracket (B s) i (fun y => v s y j) x +
          covD S.bracket (B s) i (fun y => w s y j) x
      exact Proofs.covD_add_of_differentiable S.bracket (B s)
        (hv'.differentiable (by simp)) (hw'.differentiable (by simp)) i x
  · simp only [hardGlobalHiggsNorm_eq S hB]
    obtain ⟨W, _, hRep⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift
      (neg_lt_zero.mpr hκ) hBI.1
    have hInit := Proofs.restart_isInitialClassFlow_of_smooth_slab S hκ ⟨hT, hT₁⟩ hBI
      (hRep 0 ⟨le_rfl, hT.le⟩)
    obtain ⟨W', hW', _, hRep'⟩ := hInit.1.2.2
    refine hardPropagation_add_le hκ.le hT₁ (L := fun s => covLap (higgsAct S) (B s))
      (D := fun s i => covD (higgsAct S) (B s) i) ?_ ?_ _ _
    · intro u₀ v w hv hw
      exact (existsUnique_isCovHeatPropagation S hκ hκ' hT hInit.1.2.1
        ⟨W', hW', hRep'⟩ hInit.2.1 hInit.2.2
        (hv.mem_negHolderSpace_of_nonneg_horizon hT.le)).2 v w hv hw
    · intro u₀ w₀ v w hv hw
      refine ⟨Proofs.IsCovHeatPropagation.add hκ hBs hv hw, fun s hs i => ?_⟩
      funext x
      exact Proofs.covD_add_of_differentiable (higgsAct S) (B s)
        ((contDiff_torusLift_slice hv.1.1 hs).differentiable (by simp))
        ((contDiff_torusLift_slice hw.1.1 hs).differentiable (by simp)) i x

/-- Internal (#95; M4). A slab of lifetime at most the norm horizon parameter has
each endpoint remainder bounded by the basic constant when the parameter is at most one. -/
theorem hardRoughNorms_le_linear_add_basic_internal
    (S : YMHSetting n 𝔤 V) {ϰ a ε₀ δ γ₀ Cbasic : ℝ}
    (ha : 0 < a) (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) (hδ : 0 < δ) (hC : 0 ≤ Cbasic)
    {T τ : ℝ≥0} (hτ : (τ : ℝ) ≤ ε₀) (d : Prepared S)
    (b : RestartState S ϰ a ε₀ δ γ₀) (U : TestDual (OneFormVal 𝔤)) (Z : TestDual V)
    (hBasic : OrdinaryBasicBounds S ϰ a ε₀ δ γ₀ Cbasic T τ b.val.2 d b.val.1 U Z) :
    let z := b.val.1
    let κ := kappaOf ϰ
    let r := rOf ϰ
    let NA := fun α u =>
      globalCovHolderNormCurv S S.bracket κ α ε₀ δ r γ₀ z.Aplus u
    let NH := fun α u =>
      globalCovHolderNorm S (higgsAct S) κ α ε₀ δ r γ₀ z.Aplus u
    NA (-κ) z.Aminus ≤ NA (-κ) U + ENNReal.ofReal Cbasic ∧
    NH (-κ) z.Hminus ≤ NH (-κ) Z + ENNReal.ofReal Cbasic := by
  have hCost : ENNReal.ofReal (Cbasic * (τ : ℝ) ^ (100 * a)) ≤ ENNReal.ofReal Cbasic := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_right hC
      (Real.rpow_le_one τ.coe_nonneg (hτ.trans hε₁) (mul_nonneg (by norm_num) ha.le))
  obtain ⟨hA, hH⟩ := hardRoughNorms_le_linear_add_remainder_internal S ha.le hκ hκ' hε₀ hε₁ hδ b U Z
  exact ⟨hA.trans (add_le_add le_rfl (hBasic.2.2.2.2.2.2.2.1.trans hCost)),
    hH.trans (add_le_add le_rfl (hBasic.2.2.2.2.2.2.2.2.trans hCost))⟩

end Norms

section Unconditioning

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Internal (#95; M4). Conditional energy moment versions with a finite uniform
envelope give the unconditional supremum and limsup of the lower integrals. -/
theorem hardEnergyMoments_of_condLExp_internal {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {X M : ℕ → Ω → ℝ≥0∞} {p : ℝ} {bound limit : ℝ≥0∞} (hbound : bound ≠ ⊤)
    (hM : ∀ m, Measurable[G] (M m) ∧
      M m =ᵐ[P] condLExp G P (fun ω => X m ω ^ p))
    (hEnvelope : ∀ᵐ ω ∂P, (⨆ m, M m ω) ≤ bound ∧
      limsup (fun m => M m ω) atTop ≤ limit) :
    (⨆ m ≥ 1, ∫⁻ ω, X m ω ^ p ∂P) ≤ bound ∧
    limsup (fun m => ∫⁻ ω, X m ω ^ p ∂P) atTop ≤ limit := by
  have hIntegral (m : ℕ) : (∫⁻ ω, M m ω ∂P) = ∫⁻ ω, X m ω ^ p ∂P :=
    (lintegral_congr_ae (hM m).2).trans (lintegral_condLExp hG P _)
  have hDom (m : ℕ) : M m ≤ᵐ[P] fun _ => bound :=
    hEnvelope.mono fun ω hω => (le_iSup (fun i => M i ω) m).trans hω.1
  constructor
  · refine iSup₂_le fun m _ => ?_
    rw [← hIntegral m]
    exact (lintegral_mono_ae (hDom m)).trans_eq (by simp)
  · simp_rw [← hIntegral]
    exact (@limsup_lintegral_le Ω mΩ P M (fun _ => bound)
      (fun m => (hM m).1.mono hG le_rfl) hDom (by simpa using hbound)).trans
      ((lintegral_mono_ae (hEnvelope.mono fun _ hω => hω.2)).trans_eq (by simp))

/-- Internal (#95; M4). The same energy envelope controls the initial lower integral. -/
private theorem hardEnergyMoments_allIndices_of_condLExp_internal
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {X M : ℕ → Ω → ℝ≥0∞} {p : ℝ} {bound limit : ℝ≥0∞} (hbound : bound ≠ ⊤)
    (hM : ∀ m, Measurable[G] (M m) ∧
      M m =ᵐ[P] condLExp G P (fun ω => X m ω ^ p))
    (hEnvelope : ∀ᵐ ω ∂P, (⨆ m, M m ω) ≤ bound ∧
      limsup (fun m => M m ω) atTop ≤ limit) :
    (⨆ m : ℕ, ∫⁻ ω, X m ω ^ p ∂P) ≤ bound ∧
      limsup (fun m : ℕ => ∫⁻ ω, X m ω ^ p ∂P) atTop ≤ limit := by
  obtain ⟨hTail, hLim⟩ :=
    @hardEnergyMoments_of_condLExp_internal Ω mΩ P _ G hG X M p bound limit hbound hM hEnvelope
  refine ⟨iSup_le ?_, hLim⟩
  intro m
  cases m with
  | zero =>
    calc
      (∫⁻ ω, X 0 ω ^ p ∂P) = ∫⁻ ω, M 0 ω ∂P :=
        (lintegral_condLExp hG P _).symm.trans (lintegral_congr_ae (hM 0).2.symm)
      _ ≤ ∫⁻ _, bound ∂P :=
        lintegral_mono_ae (hEnvelope.mono fun ω hω => (le_iSup (fun j => M j ω) 0).trans hω.1)
      _ = bound := by simp
  | succ m =>
    calc
      _ ≤ ⨆ j ≥ 1, ∫⁻ ω, X j ω ^ p ∂P :=
        le_iSup_of_le (m + 1) (le_iSup_of_le (Nat.succ_pos m) le_rfl)
      _ ≤ bound := hTail

/-- Internal (#95; M4). A conditional bound on the sum of the linear powers and
a uniform remainder bound control the sum of the two endpoint moment suprema. -/
theorem hardRoughMoments_of_condLExp_internal
    {G : ℕ → MeasurableSpace Ω} (hG : ∀ m, G m ≤ mΩ)
    {A H U Z : ℕ → Ω → ℝ≥0∞} {p Cbasic Clinear : ℝ}
    (hp : 1 ≤ p) (hBasic : 0 ≤ Cbasic) (hLinear : 0 ≤ Clinear)
    (hStep : ∀ m : ℕ, ∀ᵐ ω ∂P,
      A (m + 1) ω ≤ U m ω + ENNReal.ofReal Cbasic ∧
      H (m + 1) ω ≤ Z m ω + ENNReal.ofReal Cbasic)
    (hMoment : ∀ m : ℕ,
      let F := fun ω => U m ω ^ p + Z m ω ^ p
      AEMeasurable F P ∧
        condLExp (G m) P F ≤ᵐ[P] fun _ => ENNReal.ofReal Clinear) :
    (⨆ m ≥ 1, ∫⁻ ω, A m ω ^ p ∂P) + (⨆ m ≥ 1, ∫⁻ ω, H m ω ^ p ∂P) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ p * (Clinear + Cbasic ^ p)) := by
  let F (m : ℕ) (ω : Ω) := U m ω ^ p + Z m ω ^ p
  let K : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal Clinear + ENNReal.ofReal Cbasic ^ p)
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hPoint {x y v : ℝ≥0∞} (hxy : x ≤ y + ENNReal.ofReal Cbasic) (hyv : y ^ p ≤ v) :
      x ^ p ≤ (2 : ℝ≥0∞) ^ p * (v + ENNReal.ofReal Cbasic ^ p) :=
    ((ENNReal.rpow_le_rpow hxy hp₀).trans
      (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp₀)).trans
      (mul_le_mul' le_rfl (add_le_add hyv le_rfl))
  have hIntegral (m : ℕ) :
      (∫⁻ ω, (2 : ℝ≥0∞) ^ p * (F m ω + ENNReal.ofReal Cbasic ^ p) ∂P) ≤ K := by
    have hMeas : AEMeasurable (F m) P := (hMoment m).1
    have hF : (∫⁻ ω, F m ω ∂P) ≤ ENNReal.ofReal Clinear := by
      rw [← lintegral_condLExp (hG m) P (F m)]
      exact (lintegral_mono_ae (hMoment m).2).trans_eq (by simp)
    rw [lintegral_const_mul'' _ (f := fun ω => F m ω + ENNReal.ofReal Cbasic ^ p)
      (hMeas.add aemeasurable_const), lintegral_add_left' hMeas]
    simpa [K] using mul_le_mul' (le_refl ((2 : ℝ≥0∞) ^ p))
      (add_le_add_left hF (ENNReal.ofReal Cbasic ^ p))
  have hA : (⨆ m ≥ 1, ∫⁻ ω, A m ω ^ p ∂P) ≤ K := by
    refine iSup₂_le fun m hm => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    exact (lintegral_mono_ae ((hStep j).mono fun ω hω =>
      hPoint hω.1 (le_self_add : U j ω ^ p ≤ F j ω))).trans (hIntegral j)
  have hH : (⨆ m ≥ 1, ∫⁻ ω, H m ω ^ p ∂P) ≤ K := by
    refine iSup₂_le fun m hm => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    exact (lintegral_mono_ae ((hStep j).mono fun ω hω =>
      hPoint hω.2 (le_add_self : Z j ω ^ p ≤ F j ω))).trans (hIntegral j)
  have hK : K + K = ENNReal.ofReal (2 * (2 : ℝ) ^ p * (Clinear + Cbasic ^ p)) := by
    have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [← two_mul, mul_assoc]
    simp only [K, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p),
      ENNReal.ofReal_add hLinear (Real.rpow_nonneg hBasic _),
      ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp₀,
      ENNReal.ofReal_rpow_of_nonneg hBasic hp₀, hTwo]
  exact (add_le_add hA hH).trans_eq hK

end Unconditioning

open Modified
open scoped Topology

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open scoped ContDiff in
/-- Internal (#95; M4). Smooth deterministic launch fields have finite covariant energy. -/
private theorem hardCovEnergy_lt_top_of_smooth_internal
    (S : YMHSetting n 𝔤 V) {r γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁)
    {A : Torus2 → OneFormVal 𝔤} {H : Torus2 → V}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hH : ContDiff ℝ (⊤ : ℕ∞) (H ∘ torusProj)) :
    covEnergy S r γ₁ 3 A H < ⊤ := by
  have hF := eLpNorm_twoFormNorm_curvature_lt_top S (hA.of_le (by simp))
  have hHc := continuous_of_continuous_comp_torusProj hH.continuous
  have hHlp (p : ℝ≥0∞) := hHc.memLp_of_hasCompactSupport (μ := volume) (p := p)
    (HasCompactSupport.of_compactSpace _)
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr
        ⟨ENNReal.pow_lt_top hF, ENNReal.rpow_lt_top_of_nonneg hγ₁ (hHlp 4).eLpNorm_ne_top⟩,
        ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hHlp (ENNReal.ofReal r)).eLpNorm_ne_top⟩,
      ENNReal.ofNat_lt_top⟩

section ModifiedMoments

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- Internal unconditional discrete moments. The energy supremum includes
index zero. The uniform coefficient already absorbs R-058's rounding loss. -/
@[expose] def HardIndexedMoments_internal
    (P : Measure Ω) (k : Coefficients) (R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕)
    (L₀ : ℝ) (z : Split 𝔤 V) (B : ModifiedIterationConsumerBounds) : Prop :=
  (∀ m, AEMeasurable (R.XENN k m) P) ∧
  ∀ p : ℝ, 1 ≤ p →
    (⨆ m : ℕ, ∫⁻ ω, R.XENN k m ω ^ p ∂P) ≤
      ENNReal.ofReal (B.uniform p) *
        (covEnergy S (rOf ϰ) k.γ₁ 3 z.Aplus z.Hplus ^ (4 * p) +
          ENNReal.ofReal L₀ ^ (4 * p)) ∧
    limsup (fun m : ℕ => ∫⁻ ω, R.XENN k m ω ^ p ∂P) atTop ≤
      ENNReal.ofReal (B.uniform p) ∧
    (⨆ m ≥ 1, ∫⁻ ω, (ordinaryEndpointConnectionNorm_internal S ϰ ε δ γ₀
      (R.state m ω).val.1) ^ p ∂P) +
    (⨆ m ≥ 1, ∫⁻ ω, (ordinaryEndpointHiggsNorm_internal S ϰ ε δ γ₀
      (R.state m ω).val.1) ^ p ∂P) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ p * (B.linear p + B.basic ^ p))

/-- Internal fixed-run helper. The companion supplies both rows on this run.
The real launch law supplies the smoothness used for the finite envelope. -/
theorem hardIndexedMoments_of_modifiedRows_internal
    [IsProbabilityMeasure P] {C₀ Krough : ℝ} {χ ρ : ℝ → ℝ}
    {b₀ : Ω → RestartState S ϰ a ε δ γ₀}
    (ha : 0 < a) (hκ : 0 < kappaOf ϰ) (hκsmall : kappaOf ϰ < 1 / 2)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hδ : 0 < δ)
    (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients) (hγ₁ : 0 ≤ k.γ₁)
    (R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕)
    (L₀ : ℝ) (z : Split 𝔤 V) (hz : IsModifiedInitialSplit S ϰ a ε δ γ₀ L₀ z)
    (B : ModifiedIterationConsumerBounds)
    (hRun : modifiedTimeSteps C₀ Krough χ ρ P W b₀ D k R)
    (hU : modifiedIterationUniformAt D k R P W L₀ z B.uniform)
    (hS : modifiedIterationStepBoundsAt D k R P W B.tail B.basic B.linear B.level) :
    HardIndexedMoments_internal P k R L₀ z B := by
  constructor
  · obtain ⟨_, _, _, hZn, _, _⟩ := hU.2.2 1 le_rfl
    exact fun m => (hZn m).1
  intro p hp
  obtain ⟨_, Zn, _, hZn, _, hBounds⟩ := hU.2.2 p hp
  have hEnergy := hardCovEnergy_lt_top_of_smooth_internal S (r := rOf ϰ) hγ₁ hz.2.1 hz.2.2.1
  have hPower : 0 ≤ 4 * p := mul_nonneg (by norm_num) (zero_le_one.trans hp)
  have hFinite : ENNReal.ofReal (B.uniform p) *
        (covEnergy S (rOf ϰ) k.γ₁ 3 z.Aplus z.Hplus ^ (4 * p) +
          ENNReal.ofReal L₀ ^ (4 * p)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨(ENNReal.rpow_lt_top_of_nonneg hPower hEnergy.ne).ne,
        (ENNReal.rpow_lt_top_of_nonneg hPower ENNReal.ofReal_ne_top).ne⟩)
  obtain ⟨hSup, hLim⟩ := hardEnergyMoments_allIndices_of_condLExp_internal (X := R.XENN k)
    (𝓕.le 0) hFinite (fun m => (hZn m).2) (hBounds.mono fun _ h => ⟨h.1, h.2.1⟩)
  refine ⟨hSup, hLim, ?_⟩
  let linearA (m : ℕ) (ω : Ω) :=
    globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
      ε δ (rOf ϰ) γ₀ (R.state (m + 1) ω).val.1.Aplus (endpointLinear D k (R.runInput W m ω))
  let linearH (m : ℕ) (ω : Ω) :=
    globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
      ε δ (rOf ϰ) γ₀ (R.state (m + 1) ω).val.1.Aplus
      ((D.base.path (R.runInput W m ω)).Z (R.tau D W (m + 1) ω))
  have hBasic := hS.2.1.le
  obtain ⟨hLinear, hMoment⟩ := hS.2.2.2.2.2.1 p hp
  refine hardRoughMoments_of_condLExp_internal (U := linearA) (Z := linearH) R.G.le hp hBasic
    hLinear.le ?_ hMoment
  intro m
  filter_upwards [hRun.1.2.2.2.2 m, hS.2.2.2.2.1 m] with ω hStep hRow
  have hτ : R.tau D W (m + 1) ω ≤ ε :=
    (NNReal.coe_le_coe.mpr hStep.2.1).trans
      (ordinaryRestart_cap_le_epsilon_internal hε.1.le (R.state m ω))
  exact hardRoughNorms_le_linear_add_basic_internal S ha hκ hκsmall hε.1 hε.2 hδ hBasic hτ
    (D.base.plan (R.state (m + 1) ω)) (R.state (m + 1) ω)
    (endpointLinear D k (R.runInput W m ω))
    ((D.base.path (R.runInput W m ω)).Z (R.tau D W (m + 1) ω)) hRow

end ModifiedMoments

/-- Internal data-only packet for M4, with the original bound record and the
uniform row retained for the global solution adapter. -/
theorem modifiedHardIndexedMoments_internal (S : YMHSetting n 𝔤 V) :
    modifiedIterationStatement.{u} S ModifiedIterationConsumerBounds
      (fun _ B L₀ z {_ _ _ _ _ _} [_] _𝓕 D k R P W =>
        modifiedIterationUniformAt D k R P W L₀ z B.uniform ∧
          HardIndexedMoments_internal P k R L₀ z B) := by
  have h := modifiedIterationConsumerEstimates.{u} S
  unfold modifiedIterationConsumerEstimatesStatement modifiedIterationStatement at h
  unfold modifiedIterationStatement
  have hκCont : Continuous (fun ϰ : ℝ => 2 * kappaOf ϰ) :=
    continuous_const.mul (continuous_id.pow 64)
  have hκNear : ∀ᶠ ϰ : ℝ in 𝓝 0, 2 * kappaOf ϰ < 1 / 2 :=
    hκCont.continuousAt.eventually
      (Iio_mem_nhds (show 2 * kappaOf 0 < 1 / 2 by norm_num [kappaOf]))
  intro χ hχ
  filter_upwards [h χ hχ] with C₀ h
  filter_upwards [h] with γ₀ h
  filter_upwards [h, eventually_mem_nhdsWithin (a := (4 : ℝ)) (s := Ioi 4)] with γ₁ h hγ₁
  filter_upwards [h, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with a h ha
  filter_upwards [h, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    hκNear.filter_mono nhdsWithin_le_nhds] with ϰ h hϰ hκnear
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ 64
  have hκsmall : kappaOf ϰ < 1 / 2 := by linarith
  obtain ⟨ε₀, hε₀, h⟩ := h
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε
  have hε₁ : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans (hε₀.2.trans (by norm_num))⟩
  obtain ⟨k, hγ, h₄, hᵣ, hmid, hchange, Krough, hKr, δ₀, hδ₀, h⟩ := h ε hε
  have hγnonneg : 0 ≤ k.γ₁ := by
    rw [hγ]
    exact le_trans (by norm_num) hγ₁.le
  refine ⟨k, hγ, h₄, hᵣ, hmid, hchange, Krough, hKr, δ₀, hδ₀, ?_⟩
  intro δ hδ
  obtain ⟨B, h⟩ := h δ hδ
  refine ⟨B, ?_⟩
  intro ρ hρ
  obtain ⟨D, h⟩ := h ρ hρ
  refine ⟨D, ?_⟩
  intro Ω mΩ P hP 𝓕 h𝓕 W hW hnull L₀ z hz hA hH
  obtain ⟨b₀, hb₀, hExists, hAll⟩ := h P 𝓕 W hW hnull L₀ z hz hA hH
  refine ⟨b₀, hb₀, hExists, fun R hRun => ?_⟩
  obtain ⟨_, hUniform, hStep, _⟩ := hAll R hRun
  exact ⟨hUniform, hardIndexedMoments_of_modifiedRows_internal ha hκ hκsmall hε₁ hδ.1
    W D k hγnonneg R L₀ z hz B hRun hUniform hStep⟩

end YangMillsGlobal

end
