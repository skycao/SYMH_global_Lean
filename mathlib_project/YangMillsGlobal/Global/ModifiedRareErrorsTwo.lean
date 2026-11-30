/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import YangMillsGlobal.Deterministic.DecreaseEnergy
import YangMillsGlobal.Deterministic.IterationParameters
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Frozen.Section5.LargeHiggsUniqueness
import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.MeasurableRestartState
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.Global.OrdinaryStepEnergyTwo
import YangMillsGlobal.Heat.CovHeatPropagationLinear
import YangMillsGlobal.Heat.CovariantHolderNormBounds
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundRestartIdentification
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Pointwise control of the actual endpoint level -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

private theorem rareErrors_contNegHolder_sub_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : α < 0) {I : Set ℝ}
    {U V : ℝ → TestDual E} (hU : IsContNegHolderOn α I U) (hV : IsContNegHolderOn α I V) :
    IsContNegHolderOn α I (U - V) := by
  have hsub {ι : Type} {l : Filter ι} {u v : ι → TestDual E}
      (hu : ∀ᶠ i in l, IsDistribution (u i)) (hv : ∀ᶠ i in l, IsDistribution (v i))
      (h₁ : Tendsto (fun i => negHolderNorm α (u i)) l (𝓝 0))
      (h₂ : Tendsto (fun i => negHolderNorm α (v i)) l (𝓝 0)) :
      Tendsto (fun i => negHolderNorm α (u i - v i)) l (𝓝 0) := by
    have hSum := h₁.add h₂
    rw [zero_add] at hSum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hu, hv] with i hui hvi
    rw [sub_eq_add_neg]
    exact (negHolderNorm_add_le_of_isDistribution hα hui hvi.neg).trans_eq
      (by rw [negHolderNorm_neg])
  have hint {f : Torus2 → E} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) : Integrable f :=
    integrable_of_continuous_torus (continuous_of_continuous_comp_torusProj hf.continuous)
  constructor
  · intro t ht
    obtain ⟨hu, f, a, ha, hA⟩ := hU.1 t ht
    obtain ⟨hv, g, b, hb, hB⟩ := hV.1 t ht
    have hfa n := hint (ha n).1
    have hgb n := hint (hb n).1
    refine ⟨hu.sub hv, f - g, a - b, fun n =>
      ⟨(ha n).1.sub (hb n).1, (ha n).2.sub (hb n).2 (hfa n) (hgb n)⟩, ?_⟩
    have h := hsub (.of_forall fun n => hu.sub ((ha n).2.isDistribution (hfa n)))
      (.of_forall fun n => hv.sub ((hb n).2.isDistribution (hgb n))) hA hB
    convert h using 1
    funext n
    exact congrArg (negHolderNorm α) (sub_sub_sub_comm (U t) (V t) (a n) (b n))
  · intro t ht
    have hDU : ∀ᶠ s in 𝓝[I] t, IsDistribution (U s - U t) :=
      eventually_mem_nhdsWithin.mono fun s hs => (hU.1 s hs).1.sub (hU.1 t ht).1
    have hDV : ∀ᶠ s in 𝓝[I] t, IsDistribution (V s - V t) :=
      eventually_mem_nhdsWithin.mono fun s hs => (hV.1 s hs).1.sub (hV.1 t ht).1
    have h := hsub hDU hDV (hU.2 t ht) (hV.2 t ht)
    convert h using 1
    funext s
    exact congrArg (negHolderNorm α) (sub_sub_sub_comm (U s) (V s) (U t) (V t))

/-- Internal (#98; F). Curvature propagations subtract on a smooth background. -/
private theorem rareErrors_curvPropagation_sub_internal (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) {B : ℝ → Torus2 → Conn}
    (hB : ∀ t ∈ Ioc 0 T, ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj))
    {u₀ v₀ : TestDual Conn} {u v : ℝ → Torus2 → Conn}
    (hu : IsCovHeatPropagationCurv S S.bracket κ T B u₀ u)
    (hv : IsCovHeatPropagationCurv S S.bracket κ T B v₀ v) :
    IsCovHeatPropagationCurv S S.bracket κ T B (u₀ - v₀) (u - v) := by
  obtain ⟨hu, ⟨U, hU, hU₀, hRepU⟩, C, hC⟩ := hu
  obtain ⟨hv, ⟨V, hV, hV₀, hRepV⟩, D, hD⟩ := hv
  refine ⟨⟨hu.1.sub hv.1, fun t ht x => ?_⟩,
    ⟨U - V, rareErrors_contNegHolder_sub_internal (neg_lt_zero.mpr hκ) hU hV,
      by simp only [Pi.sub_apply, hU₀, hV₀], fun t ht => ?_⟩, C + D, fun t ht x => ?_⟩
  · have ht' := interior_subset ht
    have hLap := covLapCurv_sub_of_spatialContDiff S S.bracket ((hB t ht').of_le (by simp))
      ((contDiff_torusLift_slice hu.1 ht').of_le (by simp))
      ((contDiff_torusLift_slice hv.1 ht').of_le (by simp)) x
    change HasDerivAt (fun r => u r x - v r x)
      (covLapCurv S S.bracket (B t) (fun y => u t y - v t y) x) t
    rw [hLap]
    exact (hu.2 t ht x).sub (hv.2 t ht x)
  · have hint {f : Torus2 → Conn} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
        Integrable f :=
      integrable_of_continuous_torus (continuous_of_continuous_comp_torusProj hf.continuous)
    exact (hRepU t ht).sub (hRepV t ht) (hint (contDiff_torusLift_slice hu.1 ht))
      (hint (contDiff_torusLift_slice hv.1 ht))
  · change t ^ (κ / 2) * ‖u t x - v t x‖ ≤ C + D
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg ht.1.le _)).trans
      (by rw [mul_add]; exact add_le_add (hC t ht x) (hD t ht x))

/-- Internal (#98; F). Evaluate the frozen scalar norm on the prepared smooth flow. -/
private theorem rareErrors_global_higgs_eq_internal (S : YMHSetting n 𝔤 V)
    {κ α ε δ r γ₀ : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn}
    (hB : IsSmoothYMFlowFrom S A B) (u₀ : TestDual V) :
    globalCovHolderNorm S (higgsAct S) κ α ε δ r γ₀ A u₀ =
      covHolderNorm (higgsAct S) κ α
        (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal B u₀ := by
  let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
  unfold globalCovHolderNorm
  refine le_antisymm (iInf_le_of_le B (iInf_le_of_le hB le_rfl)) ?_
  refine le_iInf fun B' => le_iInf fun hB' => ?_
  have hEq (s : ℝ) (hs : s ∈ Ioc 0 T) : B s = B' s :=
    isSmoothYMFlowFrom_unique_on_Ici S B B' hB hB' s hs.1.le
  unfold covHolderNorm
  refine le_iInf fun v => le_iInf fun hv => ?_
  have hv' : IsCovHeatPropagation (higgsAct S) κ T B u₀ v := by
    refine ⟨⟨hv.1.1, fun t ht x => ?_⟩, hv.2⟩
    change HasDerivAt _ (covLap (higgsAct S) (B t) (v t) x) t
    rw [hEq t (interior_subset ht)]
    exact hv.1.2 t ht x
  refine iInf_le_of_le v (iInf_le_of_le hv' ?_)
  unfold covHolderNormOf
  apply le_of_eq
  congr 1
  exact iSup_congr fun s => iSup_congr fun hs => by simp only [hEq s hs]

/-- Internal (#98; F). Recover the negative norm using the subtracted field and the
order-zero remainder. -/
private theorem rareErrors_norm_sub_internal {E : Type*} [NormedAddCommGroup E]
    {D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E} {κ T : ℝ}
    (hκ : 0 ≤ κ) (hT : T ≤ 1) {v w : ℝ → Torus2 → E}
    (hD : ∀ s ∈ Ioc 0 T, ∀ i, D s i ((v - w) s) = D s i (v s) - D s i (w s)) :
    covHolderNormOf D (-κ) T v ≤
      covHolderNormOf D (-κ) T (v - w) + covHolderNormOf D 0 T w := by
  have hSup {f g : Torus2 → E} :
      (⨆ x, ‖f x‖ₑ) ≤ (⨆ x, ‖(f - g) x‖ₑ) + (⨆ x, ‖g x‖ₑ) := by
    refine iSup_le fun x => ?_
    have hh : ‖f x‖ ≤ ‖(f - g) x‖ + ‖g x‖ := by
      simpa only [Pi.sub_apply, sub_add_cancel] using norm_add_le (f x - g x) (g x)
    have h := ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
      ofReal_norm] at h
    exact h.trans (add_le_add (le_iSup (fun x => ‖(f - g) x‖ₑ) x) (le_iSup (fun x => ‖g x‖ₑ) x))
  have hWt {s b : ℝ} (hs : s ∈ Ioc 0 T) :
      ENNReal.ofReal (min (s ^ ((κ + b) / 2)) 1) ≤ ENNReal.ofReal (min (s ^ (b / 2)) 1) :=
    ENNReal.ofReal_le_ofReal (min_le_min
      (Real.rpow_le_rpow_of_exponent_ge hs.1 (hs.2.trans hT) (by linarith)) le_rfl)
  unfold covHolderNormOf
  simp only [neg_neg, neg_zero, zero_add, zero_div]
  refine max_le ?_ ?_
  · refine iSup₂_le fun s hs => ?_
    have h := mul_le_mul' (le_refl (ENNReal.ofReal (min (s ^ (κ / 2)) 1)))
      (hSup (f := v s) (g := w s))
    rw [mul_add] at h
    have hw : ENNReal.ofReal (min (s ^ (κ / 2)) 1) ≤ ENNReal.ofReal (min (s ^ (0 : ℝ)) 1) := by
      simpa only [add_zero, zero_div] using hWt (b := 0) hs
    exact h.trans (add_le_add
      (le_max_of_le_left (le_iSup_of_le s (le_iSup_of_le hs le_rfl)))
      (le_max_of_le_left (le_iSup_of_le s (le_iSup_of_le hs (mul_le_mul' hw le_rfl)))))
  · refine iSup₂_le fun s hs => ?_
    have hsum : (∑ i : Fin 2, ⨆ x, ‖D s i (v s) x‖ₑ) ≤
        (∑ i : Fin 2, ⨆ x, ‖D s i ((v - w) s) x‖ₑ) + (∑ i : Fin 2, ⨆ x, ‖D s i (w s) x‖ₑ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by rw [hD s hs i]; exact hSup
    have h := mul_le_mul' (le_refl (ENNReal.ofReal (min (s ^ ((κ + 1) / 2)) 1))) hsum
    rw [mul_add] at h
    exact h.trans (add_le_add
      (le_max_of_le_right (le_iSup_of_le s (le_iSup_of_le hs le_rfl)))
      (le_max_of_le_right (le_iSup_of_le s (le_iSup_of_le hs
        (mul_le_mul' (hWt (b := 1) hs) le_rfl)))))

/-- Internal (#98; F). Combine the admissible datum and order-zero remainder norms. -/
private theorem rareErrors_propagation_pair_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ T : ℝ} (hκ : 0 ≤ κ) (hT : T ≤ 1)
    {L : ℝ → (Torus2 → E) → Torus2 → E}
    {D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E}
    (hUnique : ∀ {u₀ v w}, IsPropagationFrom L κ T u₀ v → IsPropagationFrom L κ T u₀ w →
      EqOn v w (Ioc 0 T))
    (hSub : ∀ {u₀ v₀ v w},
      IsPropagationFrom L κ T u₀ v → IsPropagationFrom L κ T v₀ w →
      IsPropagationFrom L κ T (u₀ - v₀) (v - w) ∧
        ∀ s ∈ Ioc 0 T, ∀ i, D s i ((v - w) s) = D s i (v s) - D s i (w s))
    {u U : TestDual E} {P Q : ℝ≥0∞} (hP : P ≠ ⊤) (hQ : Q ≠ ⊤) :
    let N := fun α u₀ => ⨅ v, ⨅ _ : IsPropagationFrom L κ T u₀ v, covHolderNormOf D α T v
    N (-κ) u ≤ P → N 0 (u - U) ≤ Q → N (-κ) u ≤ N (-κ) U + Q := by
  intro N hu hR
  have hEx {α u₀ Bnd} (hFin : Bnd ≠ ⊤) (hN : N α u₀ ≤ Bnd) :
      ∃ v, IsPropagationFrom L κ T u₀ v := by
    by_contra h
    have he : N α u₀ = ⊤ := iInf_eq_top.2 fun v =>
      iInf_eq_top.2 fun hv => (h ⟨v, hv⟩).elim
    exact hFin (top_le_iff.mp (he ▸ hN))
  obtain ⟨v, hv⟩ := hEx hP hu
  obtain ⟨w, hw⟩ := hEx hQ hR
  have hEq {α u₀ v} (hv : IsPropagationFrom L κ T u₀ v) :
      N α u₀ = covHolderNormOf D α T v := by
    change (⨅ v', ⨅ _ : IsPropagationFrom L κ T u₀ v', covHolderNormOf D α T v') = _
    refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl)) ?_
    exact le_iInf fun w => le_iInf fun hw => (covHolderNormOf_congr_Ioc D α T (hUnique hv hw)).le
  obtain ⟨hS, hD⟩ := hSub hv hw
  rw [sub_sub_cancel] at hS
  have hB := rareErrors_norm_sub_internal hκ hT hD
  rw [← hEq hS, ← hEq hv, ← hEq hw] at hB
  exact hB.trans (add_le_add le_rfl hR)

/-- Internal (#98; F). Recover both rough norms from the linear fields and the
order-zero remainders. -/
private theorem rareErrors_rough_pairs_internal (S : YMHSetting n 𝔤 V)
    {κ ε δ r γ₀ : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn}
    (hB : IsSmoothYMFlowFrom S A B) (hκ : 0 < κ) (hκ₂ : κ < 1 / 2)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ)
    {u U : TestDual Conn} {z Z : TestDual V} {P Q : ℝ≥0∞} (hP : P ≠ ⊤) (hQ : Q ≠ ⊤)
    (hu : globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A u ≤ P)
    (hz : globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ A z ≤ P)
    (hU : globalCovHolderNormCurv S S.bracket κ 0 ε δ r γ₀ A (u - U) ≤ Q)
    (hZ : globalCovHolderNorm S (higgsAct S) κ 0 ε δ r γ₀ A (z - Z) ≤ Q) :
    globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A u ≤
      globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A U + Q ∧
    globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ A z ≤
      globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ A Z + Q := by
  let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
  have hSmoothA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) := by
    rw [← hB.2]
    exact contDiff_torusLift_slice hB.1.1 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  have hT : 0 < T := ENNReal.toReal_pos
    ((timeScale_pos S r γ₀ hε hδ hSmoothA).ne')
    (AdmissibleRestart.min_timeScale_ne_top S ε δ r γ₀ A 0)
  have hT₁ : T ≤ 1 := le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((min_le_left _ _).trans (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ A 0)))
    ((ENNReal.toReal_ofReal hε.le).le.trans hε₁)
  have hBI : IsYMFlowOn S (Icc 0 T) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  have hBs (s : ℝ) (hs : s ∈ Ioc 0 T) := contDiff_torusLift_slice hBI.1 (Ioc_subset_Icc_self hs)
  constructor
  · simp only [globalCovHolderNormCurv_eq_covHolderNormCurv_of_isSmoothYMFlowFrom S _ hB]
      at hu hU ⊢
    refine rareErrors_propagation_pair_internal hκ.le hT₁
      (L := fun s => covLapCurv S S.bracket (B s))
      (D := fun s i => covDOneForm S.bracket (B s) i) ?_ ?_ hP hQ hu hU
    · intro u₀ v w hv hw
      exact (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ₂ hT hT₁ hBI
        (hv.mem_negHolderSpace_of_nonneg_horizon hT.le)).2 v w hv hw
    · intro u₀ v₀ v w hv hw
      refine ⟨rareErrors_curvPropagation_sub_internal S hκ hBs hv hw, ?_⟩
      intro s hs i
      funext x
      apply PiLp.ext
      intro j
      let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
      have hv' := p.contDiff.comp (contDiff_torusLift_slice hv.1.1 hs)
      have hw' := p.contDiff.comp (contDiff_torusLift_slice hw.1.1 hs)
      change covD S.bracket (B s) i (fun y => v s y j - w s y j) x =
        covD S.bracket (B s) i (fun y => v s y j) x -
          covD S.bracket (B s) i (fun y => w s y j) x
      exact congrFun (covD_sub_of_contDiff S.bracket (B s)
        (hv'.of_le (by simp)) (hw'.of_le (by simp)) i) x
  · simp only [rareErrors_global_higgs_eq_internal S hB] at hz hZ ⊢
    obtain ⟨W, _, hRep⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift
      (neg_lt_zero.mpr hκ) hBI.1
    have hInit := restart_isInitialClassFlow_of_smooth_slab S hκ ⟨hT, hT₁⟩ hBI
      (hRep 0 ⟨le_rfl, hT.le⟩)
    obtain ⟨W', hW', _, hRep'⟩ := hInit.1.2.2
    refine rareErrors_propagation_pair_internal hκ.le hT₁ (L := fun s => covLap (higgsAct S) (B s))
      (D := fun s i => covD (higgsAct S) (B s) i) ?_ ?_ hP hQ hz hZ
    · intro u₀ v w hv hw
      exact (existsUnique_isCovHeatPropagation S hκ hκ₂ hT hInit.1.2.1
        ⟨W', hW', hRep'⟩ hInit.2.1 hInit.2.2
        (hv.mem_negHolderSpace_of_nonneg_horizon hT.le)).2 v w hv hw
    · intro u₀ v₀ v w hv hw
      refine ⟨IsCovHeatPropagation.sub hκ hBs hv hw, fun s hs i => ?_⟩
      exact covD_sub_of_contDiff (higgsAct S) (B s)
        ((contDiff_torusLift_slice hv.1.1 hs).of_le (by simp))
        ((contDiff_torusLift_slice hw.1.1 hs).of_le (by simp)) i

universe uLaw

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
  {χ ρ : ℝ → ℝ} {b₀ : RestartState S ϰ a ε δ γ₀}
  {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- Internal (#98; F). The least admissible endpoint level has a pointwise
upper bound by the energy root and the two actual endpoint linear norms. -/
theorem rareErrors_level_upper (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    {C₀ Krough C : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hBasic : ModifiedBasicAt D k R P W C₀ C)
    (hC : 0 < C) (hγ : 0 ≤ k.γ₁) (ha : 0 < a) (hκ : kappaOf ϰ ∈ Ioo (0 : ℝ) (1 / 2))
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hδ : 0 < δ) (m : ℕ) :
    ∀ᵐ x ∂P, let j := m + 1
      let z := (R.state j x).val.1
      let i := R.runInput W m x
      let A := (globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
        ε δ (rOf ϰ) γ₀ z.Aplus (endpointLinear D k i)).toReal
      let H := (globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
        ε δ (rOf ϰ) γ₀ z.Aplus ((D.base.path i).Z (R.τ D W j x))).toReal
      R.L j x ≤ 1 + max (R.X k j x ^ (1 / 10 : ℝ)) ((max A H + C) ^ a⁻¹) := by
  filter_upwards [hRun.2.2.2.2 m, hBasic.2 m, actualEnergy_lt_top R P k hγ (m + 1)] with x hx hb hE
  let j := m + 1
  let b := R.state j x
  let z := b.val.1
  let i := R.runInput W m x
  let X := R.X k j x
  let U := endpointLinear D k i
  let Z := (D.base.path i).Z (R.τ D W j x)
  let NA := globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) ε δ (rOf ϰ) γ₀ z.Aplus
  let NH := globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) ε δ (rOf ϰ) γ₀ z.Aplus
  let Q := max (NA U).toReal (NH Z).toReal + C
  let y := max (X ^ (1 / 10 : ℝ)) (Q ^ a⁻¹)
  let L := max 1 ⌈y⌉₊
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hy : 0 ≤ y := (Real.rpow_nonneg ENNReal.toReal_nonneg _).trans (le_max_left _ _)
  have hL : y ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈y⌉₊)
  have hT : 0 < R.τ D W j x := NNReal.coe_pos.mpr hx.1
  have hT₁ : R.τ D W j x ≤ 1 := (NNReal.coe_le_coe.mpr hx.2.1).trans
    ((forecast_cap_le_min_internal S hε.1.le hδ.le _ _ _).trans ((min_le_left _ _).trans hε.2))
  have hRem : ENNReal.ofReal (C * R.τ D W j x ^ (100 * a)) ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC.le
      (Real.rpow_le_one hT.le hT₁ (by positivity)))
  have hfA : NA U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_add_of_nonneg_right zero_le).trans hb.2.2.2.2.2.1)
  have hfH : NH Z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_add_of_nonneg_right zero_le).trans hb.2.2.2.2.2.2.1)
  obtain ⟨_, _, _, _, hFlow, _⟩ := (hOrd.2.2.2.1 b).1.1
  obtain ⟨hRA, hRH⟩ := rareErrors_rough_pairs_internal S hFlow hκ.1 hκ.2 hε.1 hε.2 hδ
    (ENNReal.rpow_ne_top_of_nonneg ha.le (ENNReal.natCast_ne_top _)) ENNReal.ofReal_ne_top
    b.property.2.2.2.1 b.property.2.2.2.2
    (hb.2.2.2.2.2.2.2.1.trans hRem) (hb.2.2.2.2.2.2.2.2.trans hRem)
  have hQpow : ENNReal.ofReal Q ≤ (L : ℝ≥0∞) ^ a := by
    rw [restartIndex_rpow_eq_ofReal_internal _ ha.le]
    apply ENNReal.ofReal_le_ofReal
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hQ _) ((le_max_right _ _).trans hL) ha.le
    rwa [← Real.rpow_mul hQ, inv_mul_cancel₀ ha.ne', Real.rpow_one] at h
  have hA' : NA U + ENNReal.ofReal C ≤ ENNReal.ofReal Q := by
    rw [← ENNReal.ofReal_toReal hfA, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hC.le]
    exact ENNReal.ofReal_le_ofReal (add_le_add_left (le_max_left _ _) C)
  have hH' : NH Z + ENNReal.ofReal C ≤ ENNReal.ofReal Q := by
    rw [← ENNReal.ofReal_toReal hfH, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hC.le]
    exact ENNReal.ofReal_le_ofReal (add_le_add_left (le_max_right _ _) C)
  have hRoot : R.XENN k j x ^ (1 / 10 : ℝ) ≤ (L : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hE.ne, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (by norm_num), ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hL)
  obtain ⟨_, _, _, _, _, _, _, _, hNext, _, hLeast, _⟩ := hx
  rw [← hNext] at hLeast
  have hLeast' : b.val.2 ≤ L := hLeast.2
    ⟨⟨le_max_left _ _, b.property.2.1, b.property.2.2.1,
      hRA.trans (hA'.trans hQpow), hRH.trans (hH'.trans hQpow)⟩, hRoot⟩
  change (b.val.2 : ℝ) ≤ 1 + y
  refine (show (b.val.2 : ℝ) ≤ (L : ℝ) by exact_mod_cast hLeast').trans ?_
  dsimp only [L]
  rw [Nat.cast_max, Nat.cast_one, max_le_iff]
  exact ⟨by linarith, (Nat.ceil_lt_add_one hy).le.trans_eq (add_comm _ _)⟩

private theorem rareErrors_decrease_mono_coefficients (S : YMHSetting n 𝔤 V)
    {r γ c₄ cᵣ c₄' cᵣ' t : ℝ} {B A : ℝ → Torus2 → OneFormVal 𝔤} {H : Torus2 → V}
    {h h' : ℝ → Torus2 → V} (ht : 0 < t) (hc₄ : c₄ ≤ c₄') (hcᵣ : cᵣ ≤ cᵣ')
    (he : EqOn h h' (Ioc 0 t)) :
    deterministicDecrease S r γ c₄ cᵣ t B A H h ≤
      deterministicDecrease S r γ c₄' cᵣ' t B A H h' := by
  have hd : higgsFourDissipation S t A h = higgsFourDissipation S t A h' := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only
    rw [he hs]
  unfold deterministicDecrease
  rw [hd, he ⟨ht, le_rfl⟩]
  refine add_le_add (add_le_add_right ?_ _) ?_
  · split
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcᵣ (by positivity)) ht.le
    · exact le_rfl
  · split
    · exact max_le_max le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₄ (by positivity)) ht.le)
    · exact le_rfl

private theorem rareErrors_decrease_nonneg (S : YMHSetting n 𝔤 V)
    {r γ c₄ cᵣ t : ℝ} (ht : 0 ≤ t) (hc₄ : 0 ≤ c₄) (hcᵣ : 0 ≤ cᵣ)
    (B A : ℝ → Torus2 → OneFormVal 𝔤) (H : Torus2 → V) (h : ℝ → Torus2 → V) :
    0 ≤ deterministicDecrease S r γ c₄ cᵣ t B A H h := by
  unfold deterministicDecrease
  refine add_nonneg (add_nonneg (mul_nonneg (by norm_num)
    (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)) ?_) ?_
  · split <;> positivity
  · split
    · exact le_max_of_le_right (by positivity)
    · exact le_rfl

/-- Internal (#98; F). The prepared energy and regular-Higgs bounds use the
same ordinary slab at every elapsed endpoint. -/
theorem rareErrors_prepared_envelopes (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ∃ c₄max cᵣmax : ℝ, 0 < c₄max ∧ 0 < cᵣmax ∧ ∀ Krough > (0 : ℝ), ∃ e > (0 : ℝ),
      ∀ {ε δ : ℝ}, ε ∈ Ioc 0 e → ∀ {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients},
      k.γ₁ = γ₁ → k.c₄ ∈ Ioc 0 c₄max → k.cᵣ ∈ Ioc 0 cᵣmax →
      ∀ {χ ρ : ℝ → ℝ} {E : Set (Input S ϰ a ε δ γ₀)},
      OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
      ∀ b : RestartState S ϰ a ε δ γ₀, ∀ t ∈ Ioc 0 (stateCap S ϰ a ε δ γ₀ b : ℝ),
      (0 ≤ decrease D k b t ∧ decrease D k b t ≤
        (covEnergy S (rOf ϰ) γ₁ 3 b.val.1.Aplus b.val.1.Hplus).toReal) ∧
      ∀ {U : TestDual V} {v : ℝ → Torus2 → V}, IsRepresentedBy U b.val.1.Hplus →
        IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) t (D.base.plan b).Bplus U v →
        eLpNorm (v t) 4 volume ≤ eLpNorm b.val.1.Hplus 4 volume := by
  filter_upwards [ordinaryStep_midEnergy_internal S] with C₀ hEnergy
  filter_upwards [hEnergy, eventually_iterationParameterBounds_internal] with γ₀ hEnergy hParam
  filter_upwards [hEnergy, hParam] with γ₁ hEnergy hParam
  filter_upwards [hEnergy, hParam] with a hEnergy hParam
  filter_upwards [hEnergy, hParam, largeHiggs_eqOn S] with ϰ hEnergy hParam hLarge
  obtain ⟨c₄, hc₄, cᵣ, hcᵣ, hEnergy⟩ := hEnergy
  refine ⟨c₄, cᵣ, hc₄, hcᵣ, fun Krough hKrough => ?_⟩
  obtain ⟨_, _, e, he, hEnergy⟩ := hEnergy Krough hKrough
  refine ⟨e, he.1, ?_⟩
  intro ε δ hε D k hγ hc₄' hcᵣ' χ ρ E hOrd b t ht
  let T := stateCap S ϰ a ε δ γ₀ b
  let d := D.base.plan b
  obtain ⟨hCap, hSlab, hWitness, hChosen, _⟩ := hOrd.2.2.2.1 b
  have hT : (T : ℝ) ∈ Ioc (0 : ℝ) e :=
    ⟨ht.1.trans_le ht.2, (forecast_cap_timeScale1_internal S b.val.1.Aplus
      b.val.1.Hplus b.val.2).trans (((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ (rOf ϰ) γ₀ _ _)).trans_eq
        (ENNReal.toReal_ofReal hε.1.le)).trans hε.2)⟩
  obtain ⟨h, H, v, hh, hHRep, hTransfer, ⟨B₀, hBg⟩, hBounds⟩ :=
    hEnergy hT b.property.2.2.1 hCap.1 hSlab hWitness
  obtain ⟨_, _, hARep, _, hFlow, _, _, _, _, _, _, _, hSol, _⟩ := hCap.1
  have heq : EqOn (D.large b) h (Ioc 0 t) := fun s hs =>
    hLarge hT.1 (hT.2.trans he.2) hBg hSol hChosen hh s (Ioc_subset_Ioc_right ht.2 hs)
  constructor
  · refine ⟨rareErrors_decrease_nonneg S ht.1.le hc₄'.1.le hcᵣ'.1.le _ _ _ _, ?_⟩
    have hDec := rareErrors_decrease_mono_coefficients S (r := rOf ϰ) (γ := γ₁)
      (B := d.Bplus) (A := d.B + d.C) (H := b.val.1.Hplus) ht.1 hc₄'.2 hcᵣ'.2 heq
    have hD := (hBounds t ht).1.2.2.2.2.2.2
    change deterministicDecrease S (rOf ϰ) k.γ₁ k.c₄ k.cᵣ t d.Bplus (d.B + d.C)
      b.val.1.Hplus (D.large b) ≤ _
    rw [hγ]
    exact hDec.trans ((by simpa only [hFlow.2] using hD : _ ≤ _).trans
      (sub_le_self _ ENNReal.toReal_nonneg))
  · intro U f hU hF
    have hUH : U = H := by
      ext φ
      exact (hU φ).trans (hHRep φ).symm
    have hF' : IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) t d.Bplus H f := hUH ▸ hF
    have hRef : IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) t d.Bplus H v.hplus :=
      isPropagationFrom_of_horizon_le ht.2 hTransfer.2.1
    have hFlowI : IsYMFlowOn S (Icc 0 t) d.Bplus := hFlow.1.mono Icc_subset_Ici_self
    have hTime : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hT.2.trans he.2)⟩
    obtain ⟨⟨_, hInit, W₀, hW₀, _, hRep⟩, hFw, hDFw⟩ :=
      restart_isInitialClassFlow_of_smooth_slab S hParam.kappa_pos hTime hFlowI
        (hFlow.2.symm ▸ hARep)
    have hEq := (existsUnique_isCovHeatPropagation S hParam.kappa_pos hParam.kappa_lt_half ht.1
      hInit ⟨W₀, hW₀, hRep⟩ hFw hDFw (hRef.mem_negHolderSpace_of_nonneg_horizon ht.1.le)).2
        f v.hplus hF' hRef t (show t ∈ Ioc (0 : ℝ) t from ⟨ht.1, le_rfl⟩)
    rw [hEq]
    exact (hBounds t ht).2


/-! ## Smooth energy and the integer cap -/

/-- Internal (#98; F). Bounds for the positive integer selected from an energy root. -/
theorem rareErrors_natCeil_bound (x : ℝ) (hx : 0 ≤ x) :
    x ≤ (max 1 ⌈x⌉₊ : ℕ) ∧ ((max 1 ⌈x⌉₊ : ℕ) : ℝ) ≤ x + 1 := by
  constructor
  · exact (Nat.le_ceil x).trans (by exact_mod_cast le_max_right 1 ⌈x⌉₊)
  · rw [Nat.cast_max, Nat.cast_one, max_le_iff]
    exact ⟨by linarith, (Nat.ceil_lt_add_one hx).le⟩

section CapBounds

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem rareErrors_log_le_two_sqrt {x : ℝ} (hx : 2 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hn : 0 ≤ x := by linarith
  calc
    Real.log x ≤ x ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := Real.log_le_rpow_div hn (by norm_num)
    _ = 2 * Real.sqrt x := by rw [Real.sqrt_eq_rpow]; ring

private theorem rareErrors_curvature_cap (S : YMHSetting n 𝔤 V)
    {ε δ r γ₀ t : ℝ} {A : Torus2 → OneFormVal 𝔤} {H : Torus2 → V}
    (hε : ε ≤ 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (h : t ≤ (timeScale1 S ε δ r γ₀ A H).toReal) :
    curvatureL2 S A ≤ 4 * t ^ (-(2 : ℝ)) := by
  let F := eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume
  change F.toReal ≤ _
  by_cases hF : F.toReal ≤ 2
  · have hp : 1 ≤ t ^ (-(2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by norm_num)
    linarith
  · have hF₀ : F ≠ 0 := fun hz => hF (by simp [hz])
    have hFp : 0 < F.toReal := by linarith [lt_of_not_ge hF]
    have hFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ A H)
    have hbound : ENNReal.ofReal t ≤ ENNReal.ofReal (ε * F.toReal⁻¹ * Real.log F.toReal) := by
      refine (ENNReal.ofReal_le_ofReal h).trans ?_
      rw [ENNReal.ofReal_toReal hFin]
      unfold timeScale1
      change min (if F = 0 then ⊤ else
        ENNReal.ofReal (ε * F.toReal⁻¹ * Real.log (max F.toReal 2))) _ ≤ _
      rw [ite_eq_right hF₀, max_eq_left (le_of_not_ge hF)]
      exact min_le_left _ _
    have hpos : 0 < ε * F.toReal⁻¹ * Real.log F.toReal :=
      ENNReal.ofReal_pos.mp (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr ht.1) hbound)
    have hv := (ENNReal.ofReal_le_ofReal_iff hpos.le).mp hbound
    have hlog := rareErrors_log_le_two_sqrt (le_of_not_ge hF)
    have hlog₀ : 0 ≤ Real.log F.toReal := Real.log_nonneg (by linarith [lt_of_not_ge hF])
    have hmul : t * F.toReal ≤ 2 * Real.sqrt F.toReal := calc
      _ ≤ (ε * F.toReal⁻¹ * Real.log F.toReal) * F.toReal :=
        mul_le_mul_of_nonneg_right hv hFp.le
      _ = ε * Real.log F.toReal := by field_simp
      _ ≤ Real.log F.toReal := by linarith [mul_le_mul_of_nonneg_right hε hlog₀]
      _ ≤ _ := hlog
    have hs := Real.sqrt_pos.2 hFp
    have hsquare := Real.sq_sqrt hFp.le
    have hlin : t * Real.sqrt F.toReal ≤ 2 := by
      apply le_of_mul_le_mul_right _ hs
      rwa [mul_assoc, ← pow_two, hsquare]
    have hsqrt : Real.sqrt F.toReal ≤ 2 * t⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ ht.1]
      linarith
    calc
      _ = (Real.sqrt F.toReal) ^ 2 := hsquare.symm
      _ ≤ (2 * t⁻¹) ^ 2 := pow_le_pow_left₀ hs.le hsqrt _
      _ = _ := by rw [Real.rpow_neg ht.1.le, Real.rpow_two, mul_pow, inv_pow]; norm_num

private theorem rareErrors_higgs_four (S : YMHSetting n 𝔤 V)
    {ε δ r γ₀ t : ℝ} {A : Torus2 → OneFormVal 𝔤} {H : Torus2 → V}
    (hr : 4 ≤ r) (hγ₀ : 0 < γ₀) (ht : 0 < t) (hH : Continuous H)
    (h : t ≤ (timeScale1 S ε δ r γ₀ A H).toReal) :
    let v := (volume (univ : Set Torus2)) ^ ((4 : ℝ≥0∞).toReal⁻¹ - (ENNReal.ofReal r).toReal⁻¹)
    eLpNorm H 4 volume ≤ ENNReal.ofReal (v.toReal * t ^ (-γ₀⁻¹)) := by
  intro v
  have h₄ : 4 ≤ ENNReal.ofReal r := by
    exact_mod_cast ENNReal.ofReal_le_ofReal hr
  have hv : v ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr (inv_anti₀ (by simp)
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₄))) (measure_ne_top _ _)
  have hNorm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h₄ (μ := volume) hH.aestronglyMeasurable
  have hp := AdmissibleRestart.eLpNorm_le_of_le_timeScale1 S hγ₀ ht h
  calc
    _ ≤ eLpNorm H (ENNReal.ofReal r) volume * v := by simpa only [v, one_div] using hNorm
    _ ≤ ENNReal.ofReal (t ^ (-γ₀⁻¹)) * v := mul_le_mul' hp le_rfl
    _ = _ := by
      nth_rw 1 [← ENNReal.ofReal_toReal hv]
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm]

private theorem rareErrors_bound_power {t M q p d : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hM : 0 ≤ M) (hp : 0 ≤ p) (hd : d ≤ q * p) {x : ℝ≥0∞}
    (hx : x ≤ ENNReal.ofReal (M * t ^ q)) :
    x ^ p ≤ ENNReal.ofReal (M ^ p * t ^ d) := by
  refine (ENNReal.rpow_le_rpow hx hp).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM (Real.rpow_nonneg ht.1.le q)) hp,
    Real.mul_rpow hM (Real.rpow_nonneg ht.1.le q), ← Real.rpow_mul ht.1.le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 hd) (Real.rpow_nonneg hM p))

/-- Internal (#98; F). A positive first time scale bound controls the smooth energy by
a fourth inverse power, including when the integer entry supplies the cap. -/
theorem rareErrors_energy_le_inverseFourth (S : YMHSetting n 𝔤 V)
    {ε δ r γ₀ γ₁ : ℝ} (hε : ε ≤ 1) (hr : 4 ≤ r) (hγ₀ : 2 ≤ γ₀)
    (hγ₁ : γ₁ ∈ Icc (0 : ℝ) 5) :
    ∃ M > (0 : ℝ), ∀ {t : ℝ} {A : Torus2 → OneFormVal 𝔤} {H : Torus2 → V},
      ContDiff ℝ 1 (A ∘ torusProj) → Continuous H → t ∈ Ioc 0 1 →
      t ≤ (timeScale1 S ε δ r γ₀ A H).toReal →
      covEnergy S r γ₁ 3 A H ≤ ENNReal.ofReal (M * t ^ (-4 : ℝ)) := by
  let v := (volume (univ : Set Torus2)) ^ ((4 : ℝ≥0∞).toReal⁻¹ - (ENNReal.ofReal r).toReal⁻¹)
  let M := 16 + v.toReal ^ γ₁ + 1 + 10
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro t A H hA hH ht hcap
  have ht₀ : 0 ≤ t := ht.1.le
  have hγ₀p : 0 < γ₀ := by linarith
  have hi : γ₀⁻¹ ≤ 1 / 2 := by simpa only [one_div] using inv_anti₀ (by norm_num) hγ₀
  have hf : eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ≤
      ENNReal.ofReal (4 * t ^ (-2 : ℝ)) := by
    have hh := ENNReal.ofReal_le_ofReal (rareErrors_curvature_cap S hε ht hcap)
    simpa only [curvatureL2, ENNReal.ofReal_toReal
      (eLpNorm_twoFormNorm_curvature_lt_top S hA).ne] using hh
  have hf₂ := rareErrors_bound_power ht (M := 4) (p := 2) (d := -4)
    (by norm_num) (by norm_num) (by norm_num) hf
  have h₄ := rareErrors_higgs_four S hr hγ₀p ht.1 hH hcap
  have hProd : γ₀⁻¹ * γ₁ ≤ (1 / 2 : ℝ) * 5 :=
    mul_le_mul hi hγ₁.2 hγ₁.1 (by norm_num)
  have h₄p := rareErrors_bound_power ht ENNReal.toReal_nonneg hγ₁.1
    (show (-4 : ℝ) ≤ -γ₀⁻¹ * γ₁ by linarith) h₄
  have hᵣ := AdmissibleRestart.eLpNorm_le_of_le_timeScale1 S hγ₀p ht.1 hcap
  have hᵣp := rareErrors_bound_power ht (M := 1) (q := -γ₀⁻¹) (p := 3) (d := -4)
    (by norm_num) (by norm_num) (by linarith) (by simpa only [one_mul] using hᵣ)
  have hten : (10 : ℝ≥0∞) ≤ ENNReal.ofReal (10 * t ^ (-4 : ℝ)) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by norm_num)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by norm_num)))
  unfold covEnergy
  rw [← ENNReal.rpow_two]
  refine (add_le_add (add_le_add (add_le_add hf₂ h₄p) hᵣp) hten).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [Real.one_rpow, show (4 : ℝ) ^ (2 : ℝ) = 16 by rw [Real.rpow_two]; norm_num]
  change (16 * t ^ (-4 : ℝ) + v.toReal ^ γ₁ * t ^ (-4 : ℝ) + 1 * t ^ (-4 : ℝ) +
    10 * t ^ (-4 : ℝ)) ≤ (16 + v.toReal ^ γ₁ + 1 + 10) * t ^ (-4 : ℝ)
  ring_nf
  exact le_rfl

private theorem rareErrors_integer_bound {M L X : ℝ} (hM : 0 < M) (hL : 1 ≤ L)
    (hX : 0 ≤ X) (hLupper : L ≤ X ^ (1 / 10 : ℝ) + 1) (hcap : X ≤ M * L ^ (4 : ℝ)) :
    L ≤ (M ^ (1 / 10 : ℝ) + 1) ^ (5 / 3 : ℝ) := by
  have he : X ^ (1 / 10 : ℝ) ≤ M ^ (1 / 10 : ℝ) * L ^ (2 / 5 : ℝ) := by
    refine (Real.rpow_le_rpow hX hcap (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow hM.le (Real.rpow_nonneg (zero_le_one.trans hL) _),
      ← Real.rpow_mul (zero_le_one.trans hL)]
    norm_num
  have hLr : 1 ≤ L ^ (2 / 5 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hLmul : L ≤ (M ^ (1 / 10 : ℝ) + 1) * L ^ (2 / 5 : ℝ) := by
    linarith only [hLupper, he, hLr]
  have hcut : L ^ (3 / 5 : ℝ) ≤ M ^ (1 / 10 : ℝ) + 1 := by
    calc
      _ = L / L ^ (2 / 5 : ℝ) := by
        nth_rw 2 [← Real.rpow_one L]
        rw [← Real.rpow_sub (zero_lt_one.trans_le hL)]
        congr 1
        norm_num
      _ ≤ _ := (div_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _)).mpr hLmul
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hL) _) hcut
    (show (0 : ℝ) ≤ 5 / 3 by norm_num)
  simpa only [← Real.rpow_mul (zero_le_one.trans hL),
    show (3 / 5 : ℝ) * (5 / 3) = 1 by norm_num, Real.rpow_one] using hpow

variable {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
  {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- Internal (#98; F). The next duration is bounded by the integer cap and is
strictly below it on the complement of the integer-cap event. -/
theorem rareErrors_integer_cap_cases (m : ℕ) (x : Ω) :
    R.T (m + 1) x = (R.L m x)⁻¹ ∨ R.T (m + 1) x < (R.L m x)⁻¹ :=
  (forecast_stateCap_le_inv_index_internal S (R.state m x)).eq_or_lt

/-- Internal (#98; F). Completion with matching levels reduces the actual level
to the ceiling of the energy root. Imposing the integer-cap equality on this
event gives a level bound uniform over all runs. -/
theorem rareErrors_integer_cap_on_match (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hr : 4 ≤ rOf ϰ) (hγ₀ : 2 ≤ γ₀) (hγ₁ : k.γ₁ ∈ Icc (0 : ℝ) 5) :
    ∃ M > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      {𝓕 : Filtration ℝ≥0 mΩ} {D : ModifiedData S ϰ a ε δ γ₀}
      {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)},
      PartialData D k P 𝓕 W R → ∀ m : ℕ, ∀ᵐ x ∂P, x ∈ R.whole D W (m + 1) →
      (R.state (m + 1) x).val.2 = R.forecastLevel D k W (m + 1) x →
      R.L (m + 1) x ≤ R.X k (m + 1) x ^ (1 / 10 : ℝ) + 1 ∧
      (R.T (m + 2) x = (R.L (m + 1) x)⁻¹ → R.L (m + 1) x ≤ M) := by
  obtain ⟨C, hC, hEnergy⟩ := rareErrors_energy_le_inverseFourth S (δ := δ) hε.2 hr hγ₀ hγ₁
  let M := (C ^ (1 / 10 : ℝ) + 1) ^ (5 / 3 : ℝ)
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro Ω mΩ P 𝓕 D R W hRun m
  have hComplete := (hRun m).2.2.2.2.2.2.2.2.2
  filter_upwards [hComplete] with x hComplete hWhole hMatch
  let b := R.state (m + 1) x
  let t := R.T (m + 2) x
  let L := R.L (m + 1) x
  let X := R.X k (m + 1) x
  have hL : 1 ≤ L := by
    change (1 : ℝ) ≤ (b.val.2 : ℝ)
    exact_mod_cast b.property.1
  obtain ⟨hA, hH⟩ := hComplete hWhole
  have hX : R.Xstar D k W (m + 1) x = X := by
    rw [ModifiedRun.Xstar, ModifiedRun.XstarENN, ← hA, ← hH]
    rfl
  have hX₀ : 0 ≤ X := ENNReal.toReal_nonneg
  have hUpper : L ≤ X ^ (1 / 10 : ℝ) + 1 := by
    change ((R.state (m + 1) x).val.2 : ℝ) ≤ _
    rw [hMatch, ModifiedRun.forecastLevel, forecastIndex]
    change ((max 1 ⌈R.Xstar D k W (m + 1) x ^ (1 / 10 : ℝ)⌉₊ : ℕ) : ℝ) ≤ _
    rw [hX]
    exact (rareErrors_natCeil_bound _ (Real.rpow_nonneg hX₀ _)).2
  refine ⟨hUpper, fun hCap => ?_⟩
  have htPos : 0 < t := by
    change 0 < R.T (m + 2) x
    rw [hCap]
    exact inv_pos.mpr (zero_lt_one.trans_le hL)
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨htPos,
    (forecast_cap_timeScale1_internal S b.val.1.Aplus b.val.1.Hplus b.val.2).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ (rOf ϰ) γ₀ _ _)).trans_eq
        (ENNReal.toReal_ofReal hε.1.le) |>.trans hε.2)⟩
  have hBound := hEnergy (b.property.2.1.of_le (by simp))
    (continuous_of_continuous_comp_torusProj b.property.2.2.1.continuous) ht
    (forecast_cap_timeScale1_internal S b.val.1.Aplus b.val.1.Hplus b.val.2)
  have hBound' : X ≤ C * L ^ (4 : ℝ) := by
    have h := ENNReal.toReal_le_of_le_ofReal (by positivity) hBound
    change X ≤ C * t ^ (-4 : ℝ) at h
    rwa [show t = L⁻¹ from hCap, Real.inv_rpow (zero_le_one.trans hL),
      Real.rpow_neg (zero_le_one.trans hL), inv_inv] at h
  exact rareErrors_integer_bound hC hL hX₀ hUpper hBound'

end CapBounds

/-- Internal (#98; F). The crude degree bound for the four terms follows from
terminal curvature, connection, curl, and Higgs norm budgets. -/
theorem rareErrors_abs_iterationTerms_of_budgets (S : YMHSetting n 𝔤 V)
    {γ K t A J U H₀ H₁ H₂ : ℝ} {B : ℝ → Torus2 → Conn} {H : Torus2 → V}
    {v : TransferRows 𝔤 V} (hK : 0 ≤ K) (hA : 0 ≤ A) (hU : 0 ≤ U)
    (h₀ : 0 ≤ H₀) (h₁ : 0 ≤ H₁) (hγ : 4 ≤ γ)
    (hCurv : ∀ x, ‖curvature S (B t) x 0 1‖ ≤ A)
    (hCurl : ∀ x, ‖covariantCurl S (B t) (v.a t) x‖ ≤ J)
    (hValue : ∀ x, ‖v.a t x‖ ≤ U)
    (hInitial : lpNorm H 4 volume ≤ H₀)
    (hPlus : MemLp (v.hplus t) 4 volume) (hMinus : MemLp (v.hminus t) 4 volume)
    (hPlusBd : lpNorm (v.hplus t) 4 volume ≤ H₁) (hMinusBd : lpNorm (v.hminus t) 4 volume ≤ H₂) :
    |iterationTerms S γ K t B H v| ≤
      (volume : Measure Torus2).real univ *
        (J ^ 2 + 2 * A * J + 2 * A * ‖S.bracket.toContinuousBilinearMap‖ * U ^ 2) +
        K * H₀ ^ (γ - 4) * (H₁ ^ 3 * H₂) := by
  let F := fun x => curvature S (B t) x 0 1
  let curl := covariantCurl S (B t) (v.a t)
  let br := fun x => S.bracket (v.a t x 0) (v.a t x 1)
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let vT := (volume : Measure Torus2).real univ
  have absInt {f : Torus2 → ℝ} {c : ℝ} (hf : ∀ x, |f x| ≤ c) :
      |∫ x, f x| ≤ vT * c := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hf x)).trans_eq (mul_comm _ _)
  have hs : |∫ x, ‖curl x‖ ^ 2| ≤ vT * J ^ 2 :=
    absInt (fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hCurl x) _)
  have hc : |∫ x, inner ℝ (F x) (curl x)| ≤ vT * (A * J) := absInt fun x =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hCurv x) (hCurl x) (norm_nonneg _) hA)
  have hb (x : Torus2) : ‖br x‖ ≤ b * U ^ 2 := by
    refine (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans ?_
    rw [pow_two, ← mul_assoc]
    gcongr <;> exact (PiLp.norm_apply_le _ _).trans (hValue x)
  have hbr : |∫ x, inner ℝ (F x) (br x)| ≤ vT * (A * (b * U ^ 2)) := absInt fun x =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hCurv x) (hb x) (norm_nonneg _) hA)
  have hH := abs_integral_higgsCubicPairing_sub_le_L4 hPlus hPlus hMinus
    (show MemLp (0 : Torus2 → V) 4 volume from MemLp.zero)
  have hH' : |∫ x, ‖v.hplus t x‖ ^ 2 * inner ℝ (v.hplus t x) (v.hminus t x)| ≤ H₁ ^ 3 * H₂ := by
    have h : |∫ x, ‖v.hplus t x‖ ^ 2 * inner ℝ (v.hplus t x) (v.hminus t x)| ≤
        lpNorm (v.hplus t) 4 volume ^ 3 * lpNorm (v.hminus t) 4 volume := by
      dsimp only at hH
      simpa only [Pi.zero_apply, inner_zero_right, mul_zero, integral_zero, sub_zero, lpNorm_zero,
        sub_self, zero_mul, zero_add] using hH
    exact h.trans (mul_le_mul (pow_le_pow_left₀ lpNorm_nonneg hPlusBd _) hMinusBd lpNorm_nonneg
      (pow_nonneg h₁ _))
  have hHweight : (eLpNorm H 4 volume).toReal ^ (γ - 4) ≤ H₀ ^ (γ - 4) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg hInitial (sub_nonneg.mpr hγ)
  have hTerm := abs_add_le (∫ x, ‖curl x‖ ^ 2) (2 * ∫ x, inner ℝ (F x) (curl x))
  unfold iterationTerms
  change abs ((∫ x, ‖curl x‖ ^ 2) + 2 * (∫ x, inner ℝ (F x) (curl x)) +
    2 * (∫ x, inner ℝ (F x) (br x)) + K * (eLpNorm H 4 volume).toReal ^ (γ - 4) *
      abs (∫ x, ‖v.hplus t x‖ ^ 2 * inner ℝ (v.hplus t x) (v.hminus t x))) ≤ _
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hTerm le_rfl)) le_rfl)).trans ?_
  rw [abs_mul (2 : ℝ), abs_mul (2 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (by positivity : 0 ≤ K * (eLpNorm H 4 volume).toReal ^ (γ - 4) *
      |∫ x, ‖v.hplus t x‖ ^ 2 * inner ℝ (v.hplus t x) (v.hminus t x)|)]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hHweight hK) hH' (abs_nonneg _)
    (mul_nonneg hK (Real.rpow_nonneg h₀ _))
  linarith only [hs, hc, hbr, hh]

private theorem rareErrors_unweight {t e x M : ℝ} (ht : 0 < t) (h : t ^ e * x ≤ M) :
    x ≤ M * t ^ (-e) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht e)).mpr (by simpa only [mul_comm] using h)

/-- Internal (#98; F). Terminal value and derivative bounds from the negative
covariant Hölder norm at the same positive time. -/
theorem rareErrors_terminal_norm_budgets {E : Type*} [NormedAddCommGroup E]
    {D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E} {κ t M : ℝ}
    (hκ : 0 ≤ κ) (ht : t ∈ Ioc (0 : ℝ) 1) {v : ℝ → Torus2 → E}
    (h : covHolderNormOf D (-κ) t v ≤ ENNReal.ofReal M) (hM : 0 ≤ M) :
    (∀ x, ‖v t x‖ ≤ M * t ^ (-(κ / 2))) ∧
      ∀ i x, ‖D t i (v t) x‖ ≤ M * t ^ (-((κ + 1) / 2)) := by
  constructor
  · intro x
    have hv := weighted_norm_le_toReal_covHolderNormOf hκ ⟨ht.1, le_rfl⟩ ht.2
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h) x
    exact rareErrors_unweight ht.1 (hv.trans (ENNReal.toReal_le_of_le_ofReal hM h))
  · intro i x
    let θ := (κ + 1) / 2
    have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
    have hSup : ‖D t i (v t) x‖ₑ ≤ ∑ k : Fin 2, ⨆ y, ‖D t k (v t) y‖ₑ :=
      (le_iSup (fun y => ‖D t i (v t) y‖ₑ) x).trans
        (Finset.single_le_sum (f := fun k => ⨆ y, ‖D t k (v t) y‖ₑ)
          (fun _ _ => zero_le) (Finset.mem_univ i))
    have hWeight : ENNReal.ofReal (t ^ θ) * ‖D t i (v t) x‖ₑ ≤ ENNReal.ofReal M := by
      refine (mul_le_mul' le_rfl hSup).trans ((le_max_of_le_right
        (le_iSup_of_le t (le_iSup_of_le (show t ∈ Ioc (0 : ℝ) t from ⟨ht.1, le_rfl⟩) ?_))).trans h)
      rw [neg_neg, min_eq_left (Real.rpow_le_one ht.1.le ht.2 hθ)]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)] at hWeight
    exact rareErrors_unweight ht.1 ((ENNReal.ofReal_le_ofReal_iff hM).mp hWeight)

/-- Internal (#98; F). At an actual positive duration, J7 controls the
connection, its curl, and rough Higgs rows by a common inverse power. -/
theorem rareErrors_actual_transfer_budgets (S : YMHSetting n 𝔤 V)
    {ϰ a ε δ γ₀ C : ℝ} {b : RestartState S ϰ a ε δ γ₀} {d : Prepared S} {τ t : ℝ≥0}
    {U : TestDual Conn} {Z Hplus : TestDual V} {v : TransferRows 𝔤 V}
    (hκ : kappaOf ϰ ∈ Ioo (0 : ℝ) (1 / 2)) (ha : a ∈ Icc (0 : ℝ) 1)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hδ : 0 < δ) (hC : 0 ≤ C)
    (ht : 0 < t) (htT : t ≤ stateCap S ϰ a ε δ γ₀ b)
    (hPrep : IsPrepared S ϰ (stateCap S ϰ a ε δ γ₀ b) b.val.1 d)
    (hBasic : OrdinaryBasicBounds S ϰ a ε δ γ₀ C (stateCap S ϰ a ε δ γ₀ b) τ b.val.2 d b.val.1 U Z)
    (hTransfer : IsTransfer S (kappaOf ϰ) t d.Bplus Hplus U Z v) :
    (∀ x, ‖v.a t x‖ ≤ C * (t : ℝ) ^ (-2 : ℝ)) ∧
    (∀ x, ‖covariantCurl S (d.Bplus t) (v.a t) x‖ ≤ 2 * C * (t : ℝ) ^ (-2 : ℝ)) ∧
    ∀ x, ‖v.hminus t x‖ ≤ C * (t : ℝ) ^ (-2 : ℝ) := by
  let κ := kappaOf ϰ
  let A := b.val.1.Aplus
  let r := rOf ϰ
  let L := (b.val.2 : ℝ)
  let T := stateCap S ϰ a ε δ γ₀ b
  let H := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
  let B := d.Bplus
  let D₁ := fun s i => covDOneForm S.bracket (B s) i
  let D₂ := fun s i => covD (higgsAct S) (B s) i
  have ht₀ : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have htT' : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr htT
  have ht₁ : (t : ℝ) ≤ 1 := htT'.trans
    ((forecast_cap_le_min_internal S hε.1.le hδ.le _ _ _).trans ((min_le_left _ _).trans hε.2))
  have hT : (T : ℝ) ≤ H := by
    simpa only [T, stateCap, capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg] using
      restartHorizon_toReal_le_timeScale_zero S ε δ r γ₀ b.val.2 A b.val.1.Hplus
  have htH : (t : ℝ) ≤ H := htT'.trans hT
  have hL : 0 < L := Nat.cast_pos.mpr b.property.1
  have hLp : L ≤ (t : ℝ)⁻¹ :=
    (le_inv_comm₀ ht₀ hL).mp (htT'.trans (forecast_stateCap_le_inv_index_internal S b))
  have hBudget : C * L ^ a ≤ C * (t : ℝ) ^ (-a) := by
    rw [Real.rpow_neg ht₀.le, ← Real.inv_rpow ht₀.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hLp ha.1) hC
  obtain ⟨_, _, hArep, _, hFlow, _⟩ := hPrep
  have hFlowI : IsYMFlowOn S (Icc 0 (t : ℝ)) B := hFlow.1.mono Icc_subset_Ici_self
  have hN₁ : covHolderNormOf D₁ (-κ) t v.a ≤ ENNReal.ofReal (C * (t : ℝ) ^ (-a)) := by
    have hv := hTransfer.1
    have hSame := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ.1 hκ.2
      ht₀ ht₁ hFlowI (hv.mem_negHolderSpace_of_nonneg_horizon ht₀.le)).2
    have hNorm : covHolderNormOf D₁ (-κ) t v.a ≤ covHolderNormCurv S S.bracket κ (-κ) t B U := by
      unfold covHolderNormCurv
      exact le_iInf fun z => le_iInf fun hz => (covHolderNormOf_congr_Ioc _ _ _
        (hSame v.a z hv hz)).le
    refine hNorm.trans ((covHolderNormCurv_le_of_horizon_le S S.bracket htH B U).trans ?_)
    rw [← globalCovHolderNormCurv_eq_covHolderNormCurv_of_isSmoothYMFlowFrom S S.bracket hFlow]
    exact (le_self_add.trans hBasic.2.2.2.2.2.1).trans (ENNReal.ofReal_le_ofReal hBudget)
  have hN₂ : covHolderNormOf D₂ (-κ) t v.hminus ≤ ENNReal.ofReal (C * (t : ℝ) ^ (-a)) := by
    have hv := hTransfer.2.2
    obtain ⟨⟨_, hInit, W₀, hW₀, _, hRep⟩, hFw, hDFw⟩ :=
      restart_isInitialClassFlow_of_smooth_slab S hκ.1 ⟨ht₀, ht₁⟩ hFlowI (hFlow.2.symm ▸ hArep)
    have hSame := (existsUnique_isCovHeatPropagation S hκ.1 hκ.2 ht₀ hInit ⟨W₀, hW₀, hRep⟩
      hFw hDFw (hv.mem_negHolderSpace_of_nonneg_horizon ht₀.le)).2
    have hNorm : covHolderNormOf D₂ (-κ) t v.hminus ≤ covHolderNorm (higgsAct S) κ (-κ) t B Z := by
      unfold covHolderNorm
      exact le_iInf fun z => le_iInf fun hz => (covHolderNormOf_congr_Ioc _ _ _
        (hSame v.hminus z hv hz)).le
    refine hNorm.trans ((covHolderNorm_mono_horizon (higgsAct S) ht₀ htH).trans ?_)
    rw [← rareErrors_global_higgs_eq_internal S hFlow]
    exact (le_self_add.trans hBasic.2.2.2.2.2.2.1).trans (ENNReal.ofReal_le_ofReal hBudget)
  have hM : 0 ≤ C * (t : ℝ) ^ (-a) := by positivity
  obtain ⟨hVal, hDer⟩ := rareErrors_terminal_norm_budgets hκ.1.le ⟨ht₀, ht₁⟩ hN₁ hM
  have hHiggs := (rareErrors_terminal_norm_budgets hκ.1.le ⟨ht₀, ht₁⟩ hN₂ hM).1
  have hPow (e : ℝ) (he : -2 ≤ -a - e) :
      (C * (t : ℝ) ^ (-a)) * (t : ℝ) ^ (-e) ≤ C * (t : ℝ) ^ (-2 : ℝ) := by
    rw [mul_assoc, ← Real.rpow_add ht₀]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht₀ ht₁ he) hC
  have hValPow := hPow (κ / 2) (by linarith [ha.2, hκ.2])
  have hDerPow := hPow ((κ + 1) / 2) (by linarith [ha.2, hκ.2])
  refine ⟨fun x => (hVal x).trans hValPow, fun x => ?_, fun x => (hHiggs x).trans hValPow⟩
  have hComp (i j : Fin 2) : ‖covD S.bracket (B t) i (fun y => v.a t y j) x‖ ≤
      C * (t : ℝ) ^ (-2 : ℝ) :=
    (PiLp.norm_apply_le (D₁ t i (v.a t) x) j).trans ((hDer i x).trans hDerPow)
  unfold covariantCurl
  exact (norm_sub_le _ _).trans ((add_le_add (hComp 0 1) (hComp 1 0)).trans_eq (by ring))

private theorem rareErrors_row_degree {J γ v K b : ℝ} (hJ : 1 ≤ J) (hγ : γ ≤ 5)
    (hv : 0 ≤ v) (hK : 0 ≤ K) (hb : 0 ≤ b) :
    v * (J ^ 2 + 2 * J * J + 2 * J * b * J ^ 2) + K * J ^ (γ - 4) * (J ^ 3 * J) ≤
      (v * (3 + 2 * b) + K + 1) * J ^ 6 := by
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have h₂ : J ^ 2 ≤ J ^ 6 := pow_le_pow_right₀ hJ (by norm_num)
  have h₃ : J ^ 3 ≤ J ^ 6 := pow_le_pow_right₀ hJ (by norm_num)
  have h₅ : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ (by norm_num)
  have hγJ : J ^ (γ - 4) ≤ J := (Real.rpow_le_rpow_of_exponent_le hJ (by linarith)).trans_eq
    (Real.rpow_one _)
  calc
    _ ≤ v * (3 * J ^ 6 + 2 * b * J ^ 6) + K * J ^ 6 := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hv) ?_
      · nlinarith only [h₂, mul_le_mul_of_nonneg_left h₃ hb]
      · rw [mul_assoc K]
        refine mul_le_mul_of_nonneg_left ?_ hK
        refine (mul_le_mul_of_nonneg_right hγJ (by positivity)).trans ?_
        convert h₅ using 1
        ring
    _ ≤ _ := by nlinarith only [pow_nonneg hJ₀ 6]

/-- Internal (#98; F). A coarse bound for the actual first group at its
elapsed time, retaining the ordinary regular-Higgs contraction. -/
theorem rareErrors_first_group_polynomial (S : YMHSetting n 𝔤 V)
    {ϰ a ε δ γ₀ γ C K : ℝ} (hκ : kappaOf ϰ ∈ Ioo (0 : ℝ) (1 / 2)) (ha : a ∈ Icc (0 : ℝ) 1)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hδ : 0 < δ) (hγ₀ : 2 ≤ γ₀) (hr : 4 ≤ rOf ϰ)
    (hγ : γ ∈ Icc (4 : ℝ) 5) (hC : 0 < C) (hK : 0 ≤ K) :
    ∃ M > (0 : ℝ), ∀ {b : RestartState S ϰ a ε δ γ₀} {d : Prepared S} {τ t : ℝ≥0}
      {U : TestDual Conn} {Z Hplus : TestDual V} {v : TransferRows 𝔤 V},
      0 < t → t ≤ stateCap S ϰ a ε δ γ₀ b →
      IsPrepared S ϰ (stateCap S ϰ a ε δ γ₀ b) b.val.1 d →
      OrdinaryBasicBounds S ϰ a ε δ γ₀ C (stateCap S ϰ a ε δ γ₀ b) τ b.val.2 d b.val.1 U Z →
      IsTransfer S (kappaOf ϰ) t d.Bplus Hplus U Z v →
      eLpNorm (v.hplus t) 4 volume ≤ eLpNorm b.val.1.Hplus 4 volume →
      |iterationTerms S γ K t d.Bplus b.val.1.Hplus v| ≤ M * (t : ℝ) ^ (-12 : ℝ) := by
  let vT := (volume : Measure Torus2).real univ
  let V₄ := vT ^ (1 / 4 : ℝ)
  let Hc := ((volume : Measure Torus2) univ ^
    ((4 : ℝ≥0∞).toReal⁻¹ - (ENNReal.ofReal (rOf ϰ)).toReal⁻¹)).toReal
  let B := 1 + 2 * C + Hc + V₄ * C
  let L := vT * (3 + 2 * ‖S.bracket.toContinuousBilinearMap‖) + K + 1
  have hV₄ : 0 ≤ V₄ := by dsimp only [V₄, vT]; positivity
  have hHc : 0 ≤ Hc := ENNReal.toReal_nonneg
  have hB : 1 ≤ B := by dsimp only [B]; linarith [mul_nonneg hV₄ hC.le]
  have hL : 0 < L := by dsimp only [L, vT]; positivity
  refine ⟨L * B ^ 6, by positivity [zero_lt_one.trans_le hB], ?_⟩
  intro b d τ t U Z Hplus v ht htT hPrep hBasic hTransfer hFour
  let J := B * (t : ℝ) ^ (-2 : ℝ)
  have ht₀ : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have htT' : (t : ℝ) ≤ stateCap S ϰ a ε δ γ₀ b := NNReal.coe_le_coe.mpr htT
  have ht₁ : (t : ℝ) ≤ 1 := htT'.trans
    ((forecast_cap_le_min_internal S hε.1.le hδ.le _ _ _).trans ((min_le_left _ _).trans hε.2))
  have hJ : 1 ≤ J := one_le_mul_of_one_le_of_one_le hB
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht₀ ht₁ (by norm_num))
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hPower₀ := Real.rpow_nonneg ht₀.le (-2 : ℝ)
  have hC' : C * (t : ℝ) ^ (-2 : ℝ) ≤ J :=
    mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith [mul_nonneg hV₄ hC.le]) hPower₀
  have h2C : 2 * C * (t : ℝ) ^ (-2 : ℝ) ≤ J :=
    mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith [mul_nonneg hV₄ hC.le]) hPower₀
  obtain ⟨hValues, hCurl, hMinus⟩ := rareErrors_actual_transfer_budgets S hκ ha hε hδ hC.le
    ht htT hPrep hBasic hTransfer
  obtain ⟨_, _, _, _, hFlow, _⟩ := hPrep
  have hCF := continuous_curvature_zero_one S ((contDiff_torusLift_slice hFlow.1.1
    (show (t : ℝ) ∈ Ici 0 from ht₀.le)).of_le (by simp))
  have hRough : 0 ≤ ⨆ x, twoFormNorm (curvature S (d.B t) x) :=
    Real.iSup_nonneg fun _ => by rw [twoFormNorm_curvature_eq_norm]; exact norm_nonneg _
  have hF (x : Torus2) : ‖curvature S (d.Bplus t) x 0 1‖ ≤ J := by
    have h := hBasic.1 t ⟨ht₀, htT'⟩
    simp only [twoFormNorm_curvature_eq_norm] at h
    have hSup : ‖curvature S (d.Bplus t) x 0 1‖ ≤ ⨆ y, ‖curvature S (d.Bplus t) y 0 1‖ :=
      le_ciSup (isCompact_range hCF.norm).bddAbove x
    have hRough' : 0 ≤ ⨆ y, ‖curvature S (d.B t) y 0 1‖ := by
      simpa only [twoFormNorm_curvature_eq_norm] using hRough
    have hs := rareErrors_unweight ht₀ ((mul_le_mul_of_nonneg_left
      (hSup.trans (le_add_of_nonneg_right hRough')) (Real.rpow_nonneg ht₀.le _)).trans h)
    exact hs.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht₀ ht₁ (by linarith [ha.2])) hC.le).trans hC')
  have hH := continuous_of_continuous_comp_torusProj b.property.2.2.1.continuous
  have hH₄ := rareErrors_higgs_four S hr (by linarith) ht₀ hH (htT'.trans
    (forecast_cap_timeScale1_internal S b.val.1.Aplus b.val.1.Hplus b.val.2))
  have hHinit : lpNorm b.val.1.Hplus 4 volume ≤ J := by
    have hInit := ENNReal.toReal_le_of_le_ofReal (by positivity) hH₄
    have hExponent : (-2 : ℝ) ≤ -γ₀⁻¹ := by
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) hγ₀]
    exact hInit.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht₀ ht₁ hExponent) hHc).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith [mul_nonneg hV₄ hC.le]) hPower₀))
  have hMem {u : ℝ → Torus2 → V}
      (hu : IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) t d.Bplus Z u) :
      MemLp (u t) 4 volume :=
    (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hu.1.1 ⟨ht₀, le_rfl⟩).continuous).memLp_of_hasCompactSupport
        (.of_compactSpace _)
  have hMemH : MemLp b.val.1.Hplus 4 volume := hH.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hContPlus := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hTransfer.2.1.1.1 ⟨ht₀, le_rfl⟩).continuous
  have hPlus : MemLp (v.hplus t) 4 volume :=
    hContPlus.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hMinus' := hMem hTransfer.2.2
  have hMinus₄ : lpNorm (v.hminus t) 4 volume ≤ J := by
    have hh := eLpNorm_le_of_ae_bound (p := 4) hMinus'.aestronglyMeasurable
      (ae_of_all _ hMinus)
    have hh' : eLpNorm (v.hminus t) 4 volume ≤ (volume : Measure Torus2) univ ^ (1 / 4 : ℝ) *
        ENNReal.ofReal (C * (t : ℝ) ^ (-2 : ℝ)) := by
      simpa only [ENNReal.toReal_ofNat, one_div] using hh
    have hFin : (volume : Measure Torus2) univ ^ (1 / 4 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top hFin ENNReal.ofReal_ne_top) hh'
    have hVal : 0 ≤ C * (t : ℝ) ^ (-2 : ℝ) := mul_nonneg hC.le hPower₀
    change lpNorm (v.hminus t) 4 volume ≤ _
    refine hn.trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hVal, ← ENNReal.toReal_rpow]
    change V₄ * (C * (t : ℝ) ^ (-2 : ℝ)) ≤ J
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) hPower₀
  have h := rareErrors_abs_iterationTerms_of_budgets S hK hJ₀ hJ₀ hJ₀ hJ₀ hγ.1
    hF (fun x => (hCurl x).trans h2C) (fun x => (hValues x).trans hC') hHinit hPlus hMinus'
    ((ENNReal.toReal_mono hMemH.eLpNorm_ne_top hFour).trans hHinit) hMinus₄
  refine (h.trans (rareErrors_row_degree hJ hγ.2 (show 0 ≤ vT from ENNReal.toReal_nonneg)
    hK (norm_nonneg S.bracket.toContinuousBilinearMap))).trans_eq ?_
  change L * J ^ 6 = _
  dsimp only [J]
  rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ (-2 : ℝ)), ← Real.rpow_mul ht₀.le]
  norm_num
  ring

/-- Internal (#98; F). The first observable of a lawful run inherits the
polynomial bound at its actual positive duration. -/
theorem rareErrors_actual_first_envelope (C₀ Krough C K γ : ℝ)
    (hκ : kappaOf ϰ ∈ Ioo (0 : ℝ) (1 / 2)) (ha : a ∈ Icc (0 : ℝ) 1)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hδ : 0 < δ) (hγ₀ : 2 ≤ γ₀) (hr : 4 ≤ rOf ϰ)
    (hγ : γ ∈ Icc (4 : ℝ) 5) (hC : 0 < C) (hK : 0 ≤ K) :
    ∃ M > (0 : ℝ), ∀ {ρ : ℝ → ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      {𝓕 : Filtration ℝ≥0 mΩ} {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
      {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
      {b₀ : RestartState S ϰ a ε δ γ₀},
      k.γ₁ = γ → k.Kmid = K → IsModifiedRun D k χ ρ P 𝓕 W b₀ R →
      (∀ {E : Set (Input S ϰ a ε δ γ₀)}, OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
        ModifiedBasicAt D k R P W C₀ C →
        (∀ (b : RestartState S ϰ a ε δ γ₀) (t : ℝ), t ∈ Ioc 0 (stateCap S ϰ a ε δ γ₀ b : ℝ) →
          ∀ {U : TestDual V} {v : ℝ → Torus2 → V}, IsRepresentedBy U b.val.1.Hplus →
          IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) t (D.base.plan b).Bplus U v →
          eLpNorm (v t) 4 volume ≤ eLpNorm b.val.1.Hplus 4 volume) →
        ∀ m : ℕ, ∀ᵐ x ∂P, |R.first (m + 2) x| ≤ M * R.τ D W (m + 2) x ^ (-12 : ℝ)) := by
  obtain ⟨M, hM, hTerm⟩ := rareErrors_first_group_polynomial S hκ ha hε hδ hγ₀ hr hγ hC hK
  refine ⟨M, hM, ?_⟩
  intro ρ Ω mΩ P 𝓕 D k R W b₀ hγ' hK' hRun E hOrd hBasic hReg m
  let j := m + 1
  filter_upwards [hRun.1.2.2.2.2 j, hBasic.2 m, (hRun.2.2.2.2 m).1] with x hx hb hRow
  let b := R.state j x
  let t := R.τNN D W (j + 1) x
  obtain ⟨h, Hplus, v, vlin, hRows⟩ := hRow.1
  have hPrep := (hOrd.2.2.2.1 b).1.1
  have hFour := hReg b (t : ℝ) ⟨NNReal.coe_pos.mpr hx.1, NNReal.coe_le_coe.mpr hx.2.1⟩
    hRows.2.1 hRows.2.2.2.2.1
  have hB := hTerm hx.1 hx.2.1 hPrep hb hRows.2.2.2 hFour
  have hEq := hRow.2 h Hplus v vlin hRows
  change |R.first (j + 1) x| ≤ M * (t : ℝ) ^ (-12 : ℝ)
  rw [hEq, hγ', hK']
  exact hB

section Conditioning

variable [IsProbabilityMeasure P]

private theorem rareErrors_condIndicator {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {F : Ω → ℝ≥0∞} (hF : AEMeasurable F P) {A : Set Ω} (hA : MeasurableSet[G] A) :
    condLExp G P (A.indicator F) =ᵐ[P] A.indicator (condLExp G P F) := by
  have h := condLExp_mul_of_measurable_left hG
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA) hF
  have mask (f : Ω → ℝ≥0∞) (x : Ω) : A.indicator (fun _ => 1) x * f x = A.indicator f x := by
    by_cases hx : x ∈ A <;> simp [hx]
  simpa only [mask] using h

end Conditioning

/-- Internal (#98; F). The C3 moving-threshold tail yields both the full
inverse-duration moment and its uniform restriction to shortened steps. -/
theorem rareErrors_inverse_of_lifetime (c q : ℝ) (hc : 0 < c) (hq : 0 < q)
    (hℓ : 0 < lambda1Of ϰ) :
    ∃ K ≥ (0 : ℝ), ∀ {ρ : ℝ → ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
      {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
      {b₀ : RestartState S ϰ a ε δ γ₀},
      RunData D k χ ρ P 𝓕 W b₀ R → ∀ m : ℕ, (∀ x, R.T (m + 1) x ≤ 1) →
      LifetimeAtConclusion χ ρ c P W (R.t m) (R.stop m) (R.state m)
        (D.base.plan ∘ R.state m) (D.base.continuation ∘ R.state m) →
      (condLExp (R.G m) P (fun x => ENNReal.ofReal (R.τ D W (m + 1) x ^ (-q))) ≤ᵐ[P]
        fun x => ENNReal.ofReal (R.T (m + 1) x ^ (-q) + K)) ∧
      condLExp (R.G m) P ((R.whole D W (m + 1))ᶜ.indicator
        (fun x => ENNReal.ofReal (R.τ D W (m + 1) x ^ (-q)))) ≤ᵐ[P] fun _ => ENNReal.ofReal K := by
  obtain ⟨K, hK, hMoment⟩ := inverseTail_moments_internal c (lambda1Of ϰ) q hc hℓ hq
  refine ⟨K, hK, ?_⟩
  intro ρ Ω mΩ P hP 𝓕 D k R W b₀ hRun m hCap hLife
  let j := m + 1
  let T := R.T j
  let τ := R.τ D W j
  let τ₀ (x : Ω) := ordinaryLifetime S ϰ (R.TNN j x) χ ρ (D.base.plan (R.state m x))
    (D.base.continuation (R.state m x)) (shiftNoise W (R.t m) x)
  have hTm : Measurable[R.G m, borel ℝ] T := (hRun.2.2.2.1 m).2.1.coe_nnreal_real
  have hτm : Measurable[mΩ] (R.τNN D W j) := ((hRun.2.2.2.1 m).2.2.2.1).mono (R.G.le _) le_rfl
  have hτeq : R.τNN D W j =ᵐ[P] τ₀ := (hRun.2.2.2.2 m).mono fun _ hx => hx.2.2.1
  have hpos : ∀ᵐ x ∂P, 0 < τ x ∧ τ x ≤ T x ∧ T x ≤ 1 :=
    (hRun.2.2.2.2 m).mono fun x hx => ⟨NNReal.coe_pos.mpr hx.1, hx.2.1, hCap x⟩
  have hTail (u : ℝ) (hu : 0 < u) : ∀ᵐ x ∂P, u ≤ T x →
      condLExp (R.G m) P ({y | τ y < u}.indicator (fun _ => 1)) x ≤
        ENNReal.ofReal (c⁻¹ * Real.exp (-c * u ^ (-lambda1Of ϰ))) := by
    let A : Set Ω := {x | u ≤ T x}
    let w (x : Ω) := max (T x)⁻¹ u⁻¹
    let I : Ω → ℝ≥0∞ := {y | τ y < u}.indicator (fun _ => 1)
    let J : Ω → ℝ≥0∞ := {y | τ₀ y < Real.toNNReal (w y)⁻¹}.indicator (fun _ => 1)
    have hw : Measurable[R.G m, borel ℝ] w := hTm.inv.max measurable_const
    have hA : MeasurableSet[R.G m] A := measurableSet_le measurable_const hTm
    have he : A.indicator I =ᵐ[P] A.indicator J := by
      filter_upwards [hτeq] with x hx
      by_cases ha : x ∈ A
      · have hwu : w x = u⁻¹ := max_eq_right ((inv_le_inv₀ (hu.trans_le ha) hu).2 ha)
        rw [indicator_of_mem ha, indicator_of_mem ha]
        simp only [I, J, indicator_apply, mem_ofPred_eq, ← hx, hwu, inv_inv,
          ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu.le, τ, ModifiedRun.τ]
      · simp only [indicator_of_notMem ha]
    have hI : AEMeasurable I P := (measurable_const.indicator
      (measurableSet_lt hτm.coe_nnreal_real measurable_const)).aemeasurable
    have hJ : AEMeasurable J P := by
      have hThreshold := continuous_real_toNNReal.measurable.comp (hw.mono (R.G.le m) le_rfl).inv
      refine ((measurable_const (a := (1 : ℝ≥0∞))).indicator
        (measurableSet_lt hτm hThreshold)).aemeasurable.congr ?_
      filter_upwards [hτeq] with x hx
      simp only [J, indicator_apply, mem_ofPred_eq, hx, Function.comp_apply, Pi.inv_apply]
    have hPull := (rareErrors_condIndicator (R.G.le m) hI hA).symm.trans
      ((condLExp_congr_ae (mΩ := R.G m) he).trans (rareErrors_condIndicator (R.G.le m) hJ hA))
    have hC3 := hLife.2.2.2.2 w hw (ae_of_all _ fun _ => le_max_left _ _)
    filter_upwards [hC3, hPull] with x hx hEq huT
    have ha : x ∈ A := huT
    have hwu : w x = u⁻¹ := max_eq_right ((inv_le_inv₀ (hu.trans_le huT) hu).2 huT)
    rw [indicator_of_mem ha, indicator_of_mem ha] at hEq
    change condLExp (R.G m) P I x ≤ _
    rw [hEq]
    change condLExp (R.G m) P J x ≤ ENNReal.ofReal (c⁻¹ * Real.exp (-c * w x ^ lambda1Of ϰ)) at hx
    simpa only [hwu, Real.inv_rpow hu.le, Real.rpow_neg hu.le] using hx
  obtain ⟨hFull, hShort⟩ :=
    hMoment P ⟨R.G m, R.G.le m⟩ τ T hτm.coe_nnreal_real.aemeasurable hTm hpos hTail
  constructor
  · refine (condLExp_congr_ae (mΩ := R.G m) ?_).le.trans hFull
    filter_upwards [hpos] with x hx
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx.1.le _) hq.le,
      ← Real.rpow_mul hx.1.le, neg_one_mul]
  · refine (condLExp_congr_ae (mΩ := R.G m) ?_).le.trans hShort
    filter_upwards [hpos] with x hx
    change (R.whole D W j)ᶜ.indicator (fun y => ENNReal.ofReal (τ y ^ (-q))) x =
      ENNReal.ofReal ({y | τ y < T y}.indicator (fun y => τ y ^ (-(1 : ℝ))) x) ^ q
    by_cases hlt : τ x < T x
    · have hs : x ∈ (R.whole D W j)ᶜ := fun he => hlt.ne (congrArg NNReal.toReal he)
      rw [indicator_of_mem hs, indicator_of_mem (show x ∈ {y | τ y < T y} from hlt),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx.1.le _) hq.le,
        ← Real.rpow_mul hx.1.le, neg_one_mul]
    · have hfull : x ∈ R.whole D W j := NNReal.coe_injective (le_antisymm hx.2.1 (le_of_not_gt hlt))
      rw [indicator_of_notMem (not_not_intro hfull), indicator_of_notMem hlt,
        ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq]

private theorem rareErrors_zero_forecast_state (hκ : 0 < kappaOf ϰ)
    {A : Torus2 → OneFormVal 𝔤} {H : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hH : ContDiff ℝ (⊤ : ℕ∞) (H ∘ torusProj)) (hB : IsSmoothYMFlowFrom S A B) :
    IsLAdmissible S ϰ a ε δ γ₀ (forecastIndex S ϰ k.γ₁ A H) ⟨A, H, 0, 0⟩ := by
  let T := (min (timeScale1 S ε δ (rOf ϰ) γ₀ A 0) (timeScale2 S ε A)).toReal
  have hZ : (WithLp.toLp 2 (fun _ : Fin 2 => (0 : 𝔤)) : OneFormVal 𝔤) = 0 := rfl
  refine ⟨le_max_left _ _, hA, hH, ?_, ?_⟩
  · unfold globalCovHolderNormCurv
    refine iInf_le_of_le B (iInf_le_of_le hB ?_)
    unfold covHolderNormCurv
    have h : IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) T B 0 (fun _ _ => 0) := by
      refine ⟨⟨contDiffOn_const, fun t _ x => ?_⟩, ?_, ⟨0, fun _ _ _ => by simp⟩⟩
      · change HasDerivAt (fun _ => (0 : OneFormVal 𝔤)) (covLapCurv S S.bracket (B t) 0 x) t
        simp [covLapCurv, covLapOneForm, covLap, covD, torusPartial, curvAct, hZ,
          hasDerivAt_const]
      · refine ⟨0, ⟨fun _ _ => ?_, fun _ _ => ?_⟩, rfl, fun _ _ => ?_⟩
        · simpa only [Pi.zero_apply, map_zero] using
            torusContinuousTestDual_mem_negHolderSpace (neg_lt_zero.mpr hκ)
              (0 : C(Torus2, OneFormVal 𝔤))
        · simp only [Pi.zero_apply, sub_self]
          rw [(negHolderNorm_eq_zero_iff (neg_lt_zero.mpr hκ)).2 rfl]
          exact tendsto_const_nhds
        · intro φ
          simp
    refine iInf_le_of_le _ (iInf_le_of_le h ?_)
    simp [covHolderNormOf, covDOneForm, covD, torusPartial, hZ]
  · unfold globalCovHolderNorm
    refine iInf_le_of_le B (iInf_le_of_le hB ?_)
    unfold covHolderNorm
    refine iInf_le_of_le _ (iInf_le_of_le (Proofs.isCovHeatPropagation_zero (higgsAct S) hκ B) ?_)
    simp [covHolderNormOf, covD, torusPartial]

/-- Internal (#98; F). The deterministic inverse-cap estimate applies to the
forecast with zero rough summands and its own energy-selected integer. -/
theorem rareErrors_forecast_inverse (hκ : 0 < kappaOf ϰ)
    (hCap : ∀ b : RestartState S ϰ a ε δ γ₀,
      (stateCap S ϰ a ε δ γ₀ b : ℝ)⁻¹ ≤
        2 / ε * (covEnergy S (rOf ϰ) k.γ₁ 3 b.val.1.Aplus b.val.1.Hplus).toReal +
          δ⁻¹ + ε⁻¹ + (b.val.2 : ℝ))
    (hRun : PartialData D k P 𝓕 W R) (m : ℕ) :
    ∀ᵐ x ∂P, (R.T₂ D k W (m + 1) x)⁻¹ ≤ 2 / ε * R.Xstar D k W (m + 1) x +
      δ⁻¹ + ε⁻¹ + (R.Xstar D k W (m + 1) x) ^ (1 / 10 : ℝ) + 1 := by
  filter_upwards [(hRun m).2.2.2.2.2.2.2.2.1] with x hx
  let A := R.plannedPlus D W (m + 1) x
  let H := R.plannedHiggs D (m + 1) x
  let L := R.forecastLevel D k W (m + 1) x
  let b : RestartState S ϰ a ε δ γ₀ :=
    ⟨(⟨A, H, 0, 0⟩, L), rareErrors_zero_forecast_state hκ hx.2.1 hx.2.2.1 hx.2.2.2⟩
  have hL := (rareErrors_natCeil_bound (R.Xstar D k W (m + 1) x ^ (1 / 10 : ℝ))
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)).2
  have h := hCap b
  change (R.T₂ D k W (m + 1) x)⁻¹ ≤
    2 / ε * R.Xstar D k W (m + 1) x + δ⁻¹ + ε⁻¹ + (L : ℝ) at h
  change (L : ℝ) ≤ R.Xstar D k W (m + 1) x ^ (1 / 10 : ℝ) + 1 at hL
  linarith only [h, hL]

/-- Internal (#98; F). At every noninitial endpoint the selected integer
dominates the tenth root of the actual smooth energy. -/
theorem rareErrors_level_energy (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    ∀ᵐ x ∂P, R.X k (m + 1) x ≤ R.L (m + 1) x ^ (10 : ℝ) := by
  filter_upwards [hRun.2.2.2.2 m] with x hx
  obtain ⟨_, _, _, _, _, _, _, _, hNext, _, hLeast, _⟩ := hx
  rw [← hNext] at hLeast
  have h : R.XENN k (m + 1) x ^ (1 / 10 : ℝ) ≤
      ((R.state (m + 1) x).val.2 : ℝ≥0∞) := hLeast.1.2
  have hPow := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 10 by norm_num)
  rw [← ENNReal.rpow_mul, show (1 / 10 : ℝ) * 10 = 1 by norm_num, ENNReal.rpow_one] at hPow
  have hFin : ((R.state (m + 1) x).val.2 : ℝ≥0∞) ^ (10 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top _)
  have ht := ENNReal.toReal_mono hFin hPow
  simpa only [ModifiedRun.X, ModifiedRun.L, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast] using ht

/-- Internal (#98; F). The adjacent-time comparison of J7 gives a polynomial
envelope for the actual endpoint energy in the inverse previous duration. -/
theorem rareErrors_energy_le_inverse_previous (C₀ C : ℝ) (hC : 0 < C)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hr : 4 ≤ rOf ϰ) (hγ₀ : 2 ≤ γ₀)
    (hγ₁ : k.γ₁ ∈ Icc (0 : ℝ) 5) :
    ∃ M > (0 : ℝ), ∀ {ρ : ℝ → ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      {𝓕 : Filtration ℝ≥0 mΩ} {D : ModifiedData S ϰ a ε δ γ₀}
      {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
      {b₀ : RestartState S ϰ a ε δ γ₀},
      RunData D k χ ρ P 𝓕 W b₀ R → ModifiedBasicAt D k R P W C₀ C → ∀ m : ℕ,
      ∀ᵐ x ∂P, R.X k (m + 1) x ≤ M * R.τ D W (m + 1) x ^ (-40 : ℝ) := by
  obtain ⟨M, hM, hEnergy⟩ := rareErrors_energy_le_inverseFourth S (δ := δ) hε.2 hr hγ₀ hγ₁
  refine ⟨M * C ^ (40 : ℝ), by positivity, ?_⟩
  intro ρ Ω mΩ P 𝓕 D R W b₀ hRun hBasic m
  filter_upwards [hRun.2.2.2.2 m, hBasic.2 m] with x hx hJ
  let z := (R.state (m + 1) x).val.1
  let u := (min (timeScale1 S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus) (timeScale2 S ε z.Aplus)).toReal
  let τ := R.τ D W (m + 1) x
  let t := (τ / C) ^ (10 : ℝ)
  have hτ : 0 < τ := NNReal.coe_pos.mpr hx.1
  have hJ' : τ ≤ C * u ^ (1 / 10 : ℝ) := hJ.2.2.2.2.1
  have ht : t ≤ u := by
    have h := Real.rpow_le_rpow (div_nonneg hτ.le hC.le)
      ((div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hJ')) (show (0 : ℝ) ≤ 10 by norm_num)
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, show (1 / 10 : ℝ) * 10 = 1 by norm_num,
      Real.rpow_one] at h
    exact h
  have hu : u ≤ (timeScale1 S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ (rOf ϰ) γ₀ _ _)) (min_le_left _ _)
  have ht₁ : t ≤ 1 := (ht.trans hu).trans
    (((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ (rOf ϰ) γ₀ _ _)).trans_eq
        (ENNReal.toReal_ofReal hε.1.le)).trans hε.2)
  have ht₀ : 0 < t := Real.rpow_pos_of_pos (div_pos hτ hC) _
  have hb := (R.state (m + 1) x).property.2
  have h := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM.le (Real.rpow_nonneg ht₀.le _))
    (hEnergy (hb.1.of_le (by simp))
      (continuous_of_continuous_comp_torusProj hb.2.1.continuous) ⟨ht₀, ht₁⟩ (ht.trans hu))
  change R.X k (m + 1) x ≤ M * t ^ (-4 : ℝ) at h
  have htEq : t ^ (-4 : ℝ) = C ^ (40 : ℝ) * τ ^ (-40 : ℝ) := by
    dsimp only [t]
    rw [← Real.rpow_mul (div_nonneg hτ.le hC.le), show (10 : ℝ) * -4 = -40 by norm_num,
      Real.div_rpow hτ.le hC.le, Real.rpow_neg hC.le, div_inv_eq_mul, mul_comm]
  exact h.trans_eq (by rw [htEq, mul_assoc])

/-- Internal (#98; F). Intersect two families of modified-run parameter ranges. -/
theorem rareErrors_forModifiedRuns_prod {S : YMHSetting n 𝔤 V} {A B : Type}
    {Q₁ : _} {Q₂ : _}
    (h₁ : ForModifiedRuns.{uLaw} S A Q₁) (h₂ : ForModifiedRuns.{uLaw} S B Q₂) :
    ForModifiedRuns.{uLaw} S (A × B)
      (fun C₀ χ ρ b L₀ z {_ _ _ _ _ _} [_] 𝓕 D k R P W =>
        Q₁ C₀ χ ρ b.1 L₀ z 𝓕 D k R P W ∧ Q₂ C₀ χ ρ b.2 L₀ z 𝓕 D k R P W) := by
  intro χ hχ
  filter_upwards [h₁ χ hχ, h₂ χ hχ] with C₀ h₁ h₂
  filter_upwards [h₁, h₂] with γ₀ h₁ h₂
  filter_upwards [h₁, h₂] with γ₁ h₁ h₂
  filter_upwards [h₁, h₂] with a h₁ h₂
  filter_upwards [h₁, h₂] with ϰ h₁ h₂
  obtain ⟨c₄₁, cᵣ₁, hc₄₁, hcᵣ₁, h₁⟩ := h₁
  obtain ⟨c₄₂, cᵣ₂, hc₄₂, hcᵣ₂, h₂⟩ := h₂
  refine ⟨min c₄₁ c₄₂, min cᵣ₁ cᵣ₂, lt_min hc₄₁ hc₄₂, lt_min hcᵣ₁ hcᵣ₂, ?_⟩
  intro c₄ hc₄ cᵣ hcᵣ Krough hKrough
  obtain ⟨K₁, hK₁, h₁⟩ := h₁ c₄ (Ioc_subset_Ioc_right (min_le_left _ _) hc₄)
    cᵣ (Ioc_subset_Ioc_right (min_le_left _ _) hcᵣ) Krough hKrough
  obtain ⟨K₂, hK₂, h₂⟩ := h₂ c₄ (Ioc_subset_Ioc_right (min_le_right _ _) hc₄)
    cᵣ (Ioc_subset_Ioc_right (min_le_right _ _) hcᵣ) Krough hKrough
  refine ⟨max K₁ K₂, hK₁.trans_le (le_max_left _ _), fun Kmid hKmid => ?_⟩
  obtain ⟨e₁, he₁, h₁⟩ := h₁ Kmid ((le_max_left _ _).trans hKmid)
  obtain ⟨e₂, he₂, h₂⟩ := h₂ Kmid ((le_max_right _ _).trans hKmid)
  refine ⟨min e₁ e₂, ⟨lt_min he₁.1 he₂.1, (min_le_left _ _).trans he₁.2⟩, fun ε hε => ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ ε (Ioc_subset_Ioc_right (min_le_left _ _) hε)
  obtain ⟨C₂, _, h₂⟩ := h₂ ε (Ioc_subset_Ioc_right (min_le_right _ _) hε)
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), fun Cchange hCchange => ?_⟩
  obtain ⟨d₁, hd₁, b₁, h₁⟩ := h₁ Cchange ((le_max_left _ _).trans hCchange)
  obtain ⟨d₂, hd₂, b₂, h₂⟩ := h₂ Cchange ((le_max_right _ _).trans hCchange)
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, (b₁, b₂), ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hProb 𝓕 hRight W hW hNull L₀ hL₀ z hz hAz hHz R hRun
  exact ⟨h₁ ρ hρ δ (Ioc_subset_Ioc_right (min_le_left _ _) hδ) D E hOrd P 𝓕 W
    hW hNull L₀ hL₀ z hz hAz hHz R hRun,
    h₂ ρ hρ δ (Ioc_subset_Ioc_right (min_le_right _ _) hδ) D E hOrd P 𝓕 W
      hW hNull L₀ hL₀ z hz hAz hHz R hRun⟩

end YangMillsGlobal.Modified
