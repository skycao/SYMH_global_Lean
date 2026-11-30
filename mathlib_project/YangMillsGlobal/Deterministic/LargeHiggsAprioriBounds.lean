/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Deterministic.LargeHiggsTraceEstimates
import YangMillsGlobal.Heat.PositiveTimeEvolution

/-! # A priori bounds for the large Higgs component

The spatial contraction, time-weighted supremum and mixed L² gradient bounds for an
existing large Higgs solution in §5 of `Yang-Mills_Global.tex` (L7032–7042).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem mixedTopNorm_le_of_pointwise_bound {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : Continuous (fun z : Ioc 0 T × Torus2 => f z.1 z.2)) {M : ℝ≥0∞}
    (hle : ∀ t ∈ Ioc 0 T, ∀ x, ‖f t x‖ₑ ≤ M) :
    eLpNorm (fun t => eLpNorm (f t) ⊤ volume) ⊤ (volume.restrict (Ioc 0 T)) ≤ M := by
  have hspace (t : Ioc 0 T) : eLpNorm (f t) ⊤ volume = ⨆ x, ‖f t x‖ₑ := by
    have hc : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
    rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
    refine le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ (le_iSup _))) ?_
    let b := eLpNormEssSup (f t) volume
    have heq : (fun x => min ‖f t x‖ₑ b) =ᵐ[volume] (fun x => ‖f t x‖ₑ) :=
      (ae_le_eLpNormEssSup (f := f t)).mono fun _ hx => min_eq_left hx
    have hn := continuous_enorm.comp hc
    have hp := (Continuous.ae_eq_iff_eq volume (hn.min continuous_const) hn).mp heq
    exact iSup_le fun x => min_eq_left_iff.mp (congrFun hp x)
  have hmeas : AEStronglyMeasurable (fun t => eLpNorm (f t) ⊤ volume)
      (volume.restrict (Ioc 0 T)) := by
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc
    change Measurable (fun t : Ioc 0 T => eLpNorm (f t) ⊤ volume)
    rw [funext hspace]
    exact (lowerSemicontinuous_iSup fun x =>
      (continuous_enorm.comp (hf.comp (continuous_id.prodMk continuous_const)) :
        Continuous (fun t : Ioc 0 T => ‖f t x‖ₑ)).lowerSemicontinuous).measurable
  rw [eLpNorm_exponent_top hmeas]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [enorm_eq_self, hspace ⟨t, ht⟩]
  exact iSup_le (hle t ht)

private theorem eLpNorm_two_sqrt_of_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → ℝ} (hg : Integrable g μ) (hn : ∀ x, 0 ≤ g x) :
    eLpNorm (fun x => Real.sqrt (g x)) 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ x, g x ∂μ)) := by
  have hm : MemLp (fun x => Real.sqrt (g x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable)).2
    simpa only [Real.sq_sqrt (hn _)] using hg
  rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, one_div, Real.rpow_two, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hn _)]

/-- Internal (S4). A priori estimates for the large Higgs component (L7032–7042). -/
theorem largeHiggs_apriori_bounds_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
          {H h : ℝ → Torus2 → V} {H₀ : TestDual V} {h₀ : Torus2 → V},
          IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
          IsLargeHiggs S r T B C h₀ h →
          (∀ p : ℝ≥0∞, 1 ≤ p → ∀ t ∈ Ioc 0 T, eLpNorm (h t) p volume ≤ eLpNorm h₀ p volume) ∧
          weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤ (fun t => t ^ (1 / r)) h 0 ≤
            ENNReal.ofReal K * eLpNorm h₀ (ENNReal.ofReal r) volume ∧
          eLpNorm (fun s => eLpNorm (fun x : Torus2 => Real.sqrt
            (∑ j : Fin 2, ‖covD (higgsAct S) (B s + C s) j (h s) x‖ ^ 2)) 2 volume)
            2 (volume.restrict (Ioc 0 T)) ≤
            ENNReal.ofReal K * eLpNorm h₀ 2 volume := by
  have hnear : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioc 0 (1 / 2) :=
    Ioc_mem_nhdsGT (by norm_num)
  filter_upwards [hnear] with ϰ hϰ
  intro κ r
  have hr : 2 ≤ r := by
    dsimp only [r]
    rw [rOf, show (-128 : ℤ) = -(128 : ℤ) by rfl, zpow_neg]
    change (2 : ℝ) ≤ (ϰ ^ (128 : ℕ))⁻¹
    rw [le_inv_comm₀ (by norm_num) (pow_pos hϰ.1 _)]
    calc
      ϰ ^ (128 : ℕ) = ϰ ^ (127 : ℕ) * ϰ := pow_succ _ _
      _ ≤ ϰ := mul_le_of_le_one_left hϰ.1.le
        (pow_le_one₀ hϰ.1.le (hϰ.2.trans (by norm_num)))
      _ ≤ _ := by simpa only [one_div] using hϰ.2
  obtain ⟨K, hK, hbounds⟩ := exists_largeHiggs_bounds_of_lp_trace S hr
  let D := Real.sqrt (1 / 2)
  refine ⟨max K D, hK.trans_le (le_max_left _ _), ?_⟩
  intro T hT hT₁ B₀ B C H h H₀ h₀ hB hC hh
  have hBC (A : ℝ → Torus2 → OneFormVal 𝔤)
      (hA : A ∈ ({B, C} : Set (ℝ → Torus2 → OneFormVal 𝔤))) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => A z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ) := by
    rcases Set.mem_insert_iff.mp hA with rfl | hA
    · exact hB.1.2.1.1
    · exact Set.mem_singleton_iff.mp hA ▸ hC.2.1.1
  obtain ⟨hcontract, hpoint, hint, henergy⟩ := hbounds hT hT₁ hBC hh
  refine ⟨?_, ?_, ?_⟩
  · intro p hp t ht
    by_cases hp₀ : MemLp h₀ p volume
    · exact hcontract p hp hp₀ t ht
    · rw [memLp_iff] at hp₀
      have htop : eLpNorm h₀ p volume = ⊤ := not_lt_top_iff.mp hp₀
      exact htop ▸ le_top
  · simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, weightedWordMixedNorm, covariantDerivativeWord]
    have hf : Continuous (fun z : Ioc 0 T × Torus2 => (z.1 : ℝ) ^ (1 / r) • h z.1 z.2) := by
      have hc := continuous_torus_slab_of_continuousOn_lift hh.1.1.continuousOn
      exact ((continuous_subtype_val.comp continuous_fst).rpow_const
        (fun z : Ioc 0 T × Torus2 => Or.inl z.1.2.1.ne')).smul hc
    refine (mixedTopNorm_le_of_pointwise_bound (M := ENNReal.ofReal K *
      eLpNorm h₀ (ENNReal.ofReal r) volume) hf ?_).trans ?_
    · intro t ht x
      simpa only [← ofReal_norm, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
        using hpoint t ht x
    · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
  · let g (s : ℝ) (x : Torus2) :=
      ∑ j : Fin 2, ‖covD (higgsAct S) (B s + C s) j (h s) x‖ ^ 2
    let diss (s : ℝ) := ∫ x, g s x
    have hgn (s : ℝ) (x : Torus2) : 0 ≤ g s x :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hg (s : ℝ) (hs : s ∈ Ioc 0 T) : Continuous (g s) := by
      have hA := (hBC B (by simp)).add (hBC C (by simp))
      exact continuous_covD_ρStar_norm_sq_sum S
        (contDiff_torus_slice_of_contDiffOn_lift (f := fun s => B s + C s)
          (m := 1) (hA.of_le (by simp)) hs)
        (contDiff_torus_slice_of_contDiffOn_lift (m := 2) (hh.1.1.of_le (by simp)) hs)
    change IntervalIntegrable diss volume 0 T at hint
    change (∫ s in 0..T, diss s) ≤ _ at henergy
    change eLpNorm (fun s => eLpNorm (fun x => Real.sqrt (g s x)) 2 volume)
      2 (volume.restrict (Ioc 0 T)) ≤ _
    have hinner : (fun s => eLpNorm (fun x => Real.sqrt (g s x)) 2 volume)
        =ᵐ[volume.restrict (Ioc 0 T)] (ENNReal.ofReal ∘ fun s => Real.sqrt (diss s)) :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
        eLpNorm_two_sqrt_of_integrable (integrable_torus_of_continuous (hg s hs)) (hgn s)
    rw [eLpNorm_congr_ae hinner, eLpNorm_ofReal _ (ae_of_all _ fun _ => Real.sqrt_nonneg _),
      eLpNorm_two_sqrt_of_integrable hint.1 (fun s => integral_nonneg (hgn s)),
      ← intervalIntegral.integral_of_le hT.le]
    have h₂ : MemLp h₀ 2 volume := hh.2.1.mono_exponent (by
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hr)
    have hn := ENNReal.toReal_nonneg (a := eLpNorm h₀ 2 volume)
    calc
      _ ≤ ENNReal.ofReal (Real.sqrt ((eLpNorm h₀ 2 volume).toReal ^ 2 / 2)) :=
        ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt henergy)
      _ = ENNReal.ofReal D * eLpNorm h₀ 2 volume := by
        rw [div_eq_mul_inv, mul_comm, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
          Real.sqrt_sq hn, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ENNReal.ofReal_toReal h₂.eLpNorm_ne_top]
        simp [D, one_div]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl

end YangMillsGlobal.Proofs

end
