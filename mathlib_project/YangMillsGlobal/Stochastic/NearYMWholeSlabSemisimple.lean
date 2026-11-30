/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.NearYMWholeSlabCurvatureJets
public import YangMillsGlobal.Frozen.Section11.CurvatureL2

import YangMillsGlobal.Stochastic.NearYMDecay
import YangMillsGlobal.Prelim.CovariantSobolev
import YangMillsGlobal.Prelim.DiamagneticComparison
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.YMFlow.FlatHeat.SpectralEnergy
import YangMillsGlobal.YMFlow.FlatHeat.Parseval
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap

/-! # Central curvature decay and lower bounds for the curvature action -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology ContDiff

namespace YangMillsGlobal

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kern" => ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn

open Proofs

private theorem semisimple_restrict_flow (S : YMHSetting n 𝔤 V) {I J : Set ℝ}
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S I B) (hJI : J ⊆ I) :
    IsYMFlowOn S J B :=
  ⟨hB.1.mono (Set.prod_mono hJI (Subset.rfl)),
    fun t ht => hB.2 t (interior_mono hJI ht)⟩

private theorem semisimple_project_flow (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc a b) B) :
    let π := (LinearMap.ker S.bracket).starProjection
    let Bz := fun t x => WithLp.toLp 2 fun j => π (B t x j)
    IsYMFlowOn S (Icc a b) Bz ∧
      (∀ t ∈ Icc a b, ∀ x, curvature S (Bz t) x 0 1 = π (curvature S (B t) x 0 1)) ∧
      (∀ t ∈ Icc a b, ∀ x, ‖covDivCurvature S (Bz t) x‖ ^ 2 ≤
        ‖covDivCurvature S (B t) x‖ ^ 2) := by
  intro π Bz
  let p (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  let P : Conn →L[ℝ] Conn :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j => π.comp (p j))
  have hcurv (t : ℝ) (ht : t ∈ Icc a b) (x : Torus2) :
      curvature S (Bz t) x 0 1 = π (curvature S (B t) x 0 1) := by
    have hs := contDiff_torusLift_slice hB.1 ht
    symm
    exact starProjection_ker_bracket_curvature S
      (fun j => ((p j).contDiff.comp hs).differentiable (by simp)) x 0 1
  have hF := contDiffOn_curvature_torusLift S hab (m := 1) (hB.1.of_le (by simp)) 0 1
  have hgrad (t : ℝ) (ht : t ∈ Icc a b) (j : Fin 2) (x : Torus2) :
      covD S.bracket (Bz t) j (fun y => curvature S (Bz t) y 0 1) x =
        π (covD S.bracket (B t) j (fun y => curvature S (B t) y 0 1) x) := by
    rw [funext (hcurv t ht)]
    have hft := contDiff_torusLift_slice (f := fun r y => curvature S (B r) y 0 1) hF ht
    have he := starProjection_ker_bracket_covD S (B t) (hft.differentiable (by simp)) j x
    change π (covD S.bracket (B t) j (fun y => curvature S (B t) y 0 1) x) = _ at he
    rw [he]
    simp only [covD, π, bracket_starProjection_ker_bracket_right, add_zero]
  refine ⟨⟨P.contDiff.comp_contDiffOn hB.1, ?_⟩, hcurv, ?_⟩
  · intro t ht x
    have ht' := interior_subset ht
    have he : -covDivCurvature S (Bz t) x = P (-covDivCurvature S (B t) x) := by
      apply PiLp.ext
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · change -(covDivCurvature S (Bz t) x 0) = π (-(covDivCurvature S (B t) x 0))
        rw [covDivCurvature_apply_zero, covDivCurvature_apply_zero, hgrad t ht', map_neg]
      · change -(covDivCurvature S (Bz t) x 1) = π (-(covDivCurvature S (B t) x 1))
        simp only [covDivCurvature_apply_one, hgrad t ht', neg_neg]
    rw [he]
    exact P.hasFDerivAt.comp_hasDerivAt t (hB.2 t ht x)
  · intro t ht x
    simp only [norm_covDivCurvature_sq, hgrad t ht]
    exact add_le_add
      (pow_le_pow_left₀ (norm_nonneg _)
        ((LinearMap.ker S.bracket).norm_starProjection_apply_le _) 2)
      (pow_le_pow_left₀ (norm_nonneg _)
        ((LinearMap.ker S.bracket).norm_starProjection_apply_le _) 2)

private theorem semisimple_heat_evolution {a b : ℝ} (hab : a < b) {f : ℝ → Torus2 → ℂ}
    (hf : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (heq : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => f s x)
      (∑ j : Fin 2, torusPartial j (torusPartial j (f t)) x) t) :
    let fa : C(Torus2, ℂ) := ⟨f a, continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hf (left_mem_Icc.mpr hab.le)).continuous⟩
    ∀ x, flatHeatEvolution (Real.toNNReal (b - a)) fa x = f b x := by
  intro fa
  let I := Icc a b
  let Δ (t : ℝ) (x : Torus2) := ∑ j : Fin 2, torusPartial j (torusPartial j (f t)) x
  have hΔ : Continuous (fun q : I × Torus2 => Δ q.1 q.2) := by
    apply continuous_finsetSum
    intro j _
    have hj := contDiffOn_torusPartial_lift (f := f) hab (m := 1)
      (by simpa only [one_add_one_eq_two] using hf) j
    exact continuous_torusLift_slab (f := fun t => torusPartial j (torusPartial j (f t)))
      (contDiffOn_torusPartial_lift (f := fun t => torusPartial j (f t)) hab
        (m := 0) (by simpa only [zero_add] using hj) j).continuousOn
  let U : C(I, C(Torus2, ℂ)) :=
    (⟨_, continuous_torusLift_slab hf.continuousOn⟩ : C(I × Torus2, ℂ)).curry
  let D : C(I, C(Torus2, ℂ)) := (⟨_, hΔ⟩ : C(I × Torus2, ℂ)).curry
  let u := IccExtend hab.le U
  let v := IccExtend hab.le D
  have hu : Continuous u := U.continuous.Icc_extend'
  have hv : Continuous v := D.continuous.Icc_extend'
  have huval {t : ℝ} (ht : t ∈ I) : (u t : Torus2 → ℂ) = f t := by
    rw [show u = IccExtend hab.le U from rfl, IccExtend_of_mem _ _ ht]
    rfl
  have hvval {t : ℝ} (ht : t ∈ I) : (v t : Torus2 → ℂ) = Δ t := by
    rw [show v = IccExtend hab.le D from rfl, IccExtend_of_mem _ _ ht]
    rfl
  -- Integrating the continuous derivative gives differentiability in the supremum norm.
  have hdu (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt u (v t) t := by
    have hp := intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable a t)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
    refine (hp.const_add (u a)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    ext x
    let ev : C(Torus2, ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ x
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le
      (ev.continuous.comp hu).continuousOn (fun r hr => by
        have hr' : r ∈ Ioo a b := ⟨hr.1, hr.2.trans hs.2⟩
        have h := (heq r hr' x).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hr'.1 hr'.2] with q hq
          exact congrFun (huval (Ioo_subset_Icc_self hq)) x)
        change HasDerivAt (fun q => u q x) (Δ r x) r at h
        rw [← hvval (Ioo_subset_Icc_self hr')] at h
        exact h) ((ev.continuous.comp hv).intervalIntegrable a s)
    change (∫ r in a..s, ev (v r)) = u s x - u a x at hi
    rw [ev.intervalIntegral_comp_comm (hv.intervalIntegrable a s)] at hi
    change u s x = u a x + ev (∫ r in a..s, v r)
    rw [hi]
    abel
  have h := flatHeatEvolution_duhamel (F := fun _ => 0) hab.le hu.continuousOn
    continuousOn_const hdu (fun t ht => by
      rw [huval (Ioo_subset_Icc_self ht)]
      exact contDiff_torusLift_slice hf (Ioo_subset_Icc_self ht)) (fun t ht x => by
      rw [huval (Ioo_subset_Icc_self ht), hvval (Ioo_subset_Icc_self ht)]
      simp [Δ])
  simp only [map_zero, intervalIntegral.integral_zero, add_zero] at h
  have ha : u a = fa := ContinuousMap.ext (congrFun (huval (left_mem_Icc.mpr hab.le)))
  intro x
  rw [← ha, ← h]
  exact congrFun (huval (right_mem_Icc.mpr hab.le)) x

private theorem semisimple_spectral_drop (r : ℝ≥0) (f : C(Torus2, ℂ))
    (hmean : (∫ x, f x) = 0) :
    (1 - Real.exp (-(2 * (r : ℝ)))) * (∫ x, ‖f x‖ ^ 2) ≤
      (∫ x, ‖f x‖ ^ 2) - ∫ x, ‖flatHeatEvolution r f x‖ ^ 2 := by
  have hzero : torusFourierCoeff f 0 = 0 := by
    simpa [torusFourierCoeff, torusChar, fourier_zero] using hmean
  have hP := (hasSum_sq_torusFourierCoeff f).mul_left (1 - Real.exp (-(2 * (r : ℝ))))
  have hE := hasSum_flatHeatEvolution_energy_drop r f
  have h := Summable.tsum_le_tsum (fun k => ?_) hP.summable hE.summable
  · rw [hP.tsum_eq, hE.tsum_eq] at h
    apply le_of_mul_le_mul_left _ (show 0 < (2 * Real.pi) ^ 2 by positivity)
    simpa only [mul_left_comm] using h
  by_cases hk : k = 0
  · simp [hk, hzero]
  have hk' : ∃ j : Fin 2, k j ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  have hfreq : 1 ≤ (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
    obtain ⟨j, hj⟩ := hk'
    have hint : (1 : ℤ) ≤ k j ^ 2 := Int.add_one_le_iff.mpr (sq_pos_of_ne_zero hj)
    have hreal : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by exact_mod_cast hint
    fin_cases j
    · exact hreal.trans (le_add_of_nonneg_right (sq_nonneg _))
    · exact hreal.trans (le_add_of_nonneg_left (sq_nonneg _))
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [sq (Real.exp _), ← Real.exp_add]
  apply sub_le_sub_left
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg r.coe_nonneg (sub_nonneg.mpr hfreq)]

private theorem semisimple_central_energy_drop (S : YMHSetting n 𝔤 V) {a b : ℝ}
    (hab : a < b) {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc a b) B)
    (hcentral : ∀ t x j y, S.bracket (B t x j) y = 0) :
    (1 - Real.exp (-(2 * (b - a)))) * (∫ x, ‖curvature S (B a) x 0 1‖ ^ 2) ≤
      (∫ x, ‖curvature S (B a) x 0 1‖ ^ 2) - ∫ x, ‖curvature S (B b) x 0 1‖ ^ 2 := by
  let F (t : ℝ) (x : Torus2) := curvature S (B t) x 0 1
  have hF := contDiffOn_curvature_torusLift S hab (m := 2) (hB.1.of_le (by simp)) 0 1
  let e := stdOrthonormalBasis ℝ 𝔤
  let l (i : Fin (Module.finrank ℝ 𝔤)) : 𝔤 →L[ℝ] ℝ := innerSL ℝ (e i)
  let f i t x := (l i (F t x) : ℂ)
  let q := 1 - Real.exp (-(2 * (b - a)))
  have hdrop (i : Fin (Module.finrank ℝ 𝔤)) :
      q * (∫ x, ‖f i a x‖ ^ 2) ≤ (∫ x, ‖f i a x‖ ^ 2) - ∫ x, ‖f i b x‖ ^ 2 := by
    let L := Complex.ofRealCLM.comp (l i)
    have hf : ContDiffOn ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => f i z.1 (torusProj z.2))
        (Icc a b ×ˢ univ) := L.contDiff.comp_contDiffOn hF
    have heq (t : ℝ) (ht : t ∈ Ioo a b) (x : Torus2) : HasDerivAt (fun r => f i r x)
        (∑ j : Fin 2, torusPartial j (torusPartial j (f i t)) x) t := by
      have h := L.hasFDerivAt.comp_hasDerivAt t
        (hB.hasDerivAt_curvature (by rwa [interior_Icc]) x)
      change HasDerivAt (fun r => f i r x) (L (covLap S.bracket (B t) (F t) x)) t at h
      have hp (j : Fin 2) (v : Torus2 → 𝔤) : covD S.bracket (B t) j v = torusPartial j v :=
        funext fun x => by simp only [covD, hcentral, add_zero]
      simp only [covLap, hp, map_sum] at h
      convert h using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hDj := contDiffOn_torusPartial_lift (f := F) hab (m := 1)
        (by simpa only [one_add_one_eq_two] using hF) j
      have he : torusPartial j (f i t) = fun y => L (torusPartial j (F t) y) :=
        funext (torusPartial_clm_comp L
          ((contDiff_torusLift_slice hF (Ioo_subset_Icc_self ht)).of_le one_le_two) j)
      rw [he, torusPartial_clm_comp L (contDiff_torusLift_slice
        (f := fun r => torusPartial j (F r)) hDj (Ioo_subset_Icc_self ht))]
    let fa : C(Torus2, ℂ) := ⟨f i a, continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hf (left_mem_Icc.mpr hab.le)).continuous⟩
    have ha := contDiff_torusLift_slice hB.1 (left_mem_Icc.mpr hab.le)
    let g (j : Fin 2) (x : Torus2) := l i (B a x j)
    have hg (j : Fin 2) : ContDiff ℝ 1 (g j ∘ torusProj) :=
      ((l i).comp (PiLp.proj 2 _ j)).contDiff.comp (ha.of_le (by simp))
    have hg' (j : Fin 2) : ContDiff ℝ 1 ((fun x => B a x j) ∘ torusProj) :=
      (PiLp.proj 2 _ j).contDiff.comp (ha.of_le (by simp))
    have hcurl : (fun x => l i (F a x)) = fun x =>
        torusPartial 0 (g 1) x - torusPartial 1 (g 0) x := by
      funext x
      change l i (curvature S (B a) x 0 1) = _
      rw [curvature, hcentral, add_zero, map_sub, torusPartial_clm_comp _ (hg' 1),
        torusPartial_clm_comp _ (hg' 0)]
    have hmean : (∫ x, fa x) = 0 := by
      change (∫ x, (l i (F a x) : ℂ)) = 0
      rw [integral_complex_ofReal, hcurl,
        integral_sub ((continuous_torusPartial (hg 1) 0).integrable_of_hasCompactSupport
          (.of_compactSpace _)) ((continuous_torusPartial (hg 0) 1).integrable_of_hasCompactSupport
          (.of_compactSpace _)), integral_torusPartial_eq_zero (hg 1),
        integral_torusPartial_eq_zero (hg 0)]
      simp
    have h := semisimple_spectral_drop (Real.toNNReal (b - a)) fa hmean
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)] at h
    have hheat : ∀ x, flatHeatEvolution (Real.toNNReal (b - a)) fa x = f i b x :=
      semisimple_heat_evolution hab hf heq
    simp only [hheat] at h
    exact h
  have hsum (t : ℝ) (ht : t ∈ Icc a b) :
      (∑ i, ∫ x, ‖f i t x‖ ^ 2) = ∫ x, ‖F t x‖ ^ 2 := by
    have hc := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := F) hF ht).continuous
    have hint (i : Fin (Module.finrank ℝ 𝔤)) : Integrable (fun x => ‖f i t x‖ ^ 2) := by
      have hc' : Continuous (fun x => ‖f i t x‖ ^ 2) :=
        ((Complex.ofRealCLM.comp (l i)).continuous.comp hc).norm.pow 2
      exact hc'.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_finsetSum _ (fun i _ => hint i)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [f, l, Complex.norm_real, innerSL_apply_apply]
      exact e.sum_sq_norm_inner_right (F t x)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdrop i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum a (left_mem_Icc.mpr hab.le),
    hsum b (right_mem_Icc.mpr hab.le)] at h
  exact h

private theorem semisimple_dissipation_integral_le (S : YMHSetting n 𝔤 V) {a b T : ℝ}
    (hab : a < b) (hT : 0 < T) (ha : 0 ≤ a) (hb : b ≤ T)
    {U B : ℝ → Torus2 → Conn} (hU : IsYMFlowOn S (Icc a b) U)
    (hB : IsYMFlowOn S (Icc 0 T) B)
    (hpoint : ∀ s ∈ Icc a b, ∀ x, ‖covDivCurvature S (U s) x‖ ^ 2 ≤
      ‖covDivCurvature S (B s) x‖ ^ 2) :
    (∫ s in a..b, ∫ x, ‖covDivCurvature S (U s) x‖ ^ 2) ≤
      ∫ s in Ioc 0 T, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2 := by
  let d (W : ℝ → Torus2 → Conn) (s : ℝ) := ∫ x, ‖covDivCurvature S (W s) x‖ ^ 2
  have hcont {l r : ℝ} (hlr : l < r) {W : ℝ → Torus2 → Conn}
      (hW : IsYMFlowOn S (Icc l r) W) : ContinuousOn (d W) (Icc l r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun s : Icc l r => ∫ x, ‖covDivCurvature S (W s) x‖ ^ 2)
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ)
      (hW.continuous_energy_densities S hlr).2 isCompact_univ
  have hint {l r : ℝ} (hlr : l < r) {W : ℝ → Torus2 → Conn}
      (hW : IsYMFlowOn S (Icc l r) W) (s : Icc l r) :
      Integrable (fun x => ‖covDivCurvature S (W s) x‖ ^ 2) := by
    let j (x : Torus2) : Icc l r × Torus2 := (s, x)
    have hj : Continuous j := continuous_const.prodMk continuous_id
    have hc := (hW.continuous_energy_densities S hlr).2.comp hj
    change Continuous (fun x : Torus2 => ‖covDivCurvature S (W s) x‖ ^ 2) at hc
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi := ((hcont hT hB).intervalIntegrable_of_Icc (μ := volume) hT.le).1
  have hsub : Ioc a b ⊆ Ioc 0 T := Ioc_subset_Ioc ha hb
  change (∫ s in a..b, d U s) ≤ ∫ s in Ioc 0 T, d B s
  rw [intervalIntegral.integral_of_le hab.le]
  refine (setIntegral_mono_on ((hcont hab hU).intervalIntegrable_of_Icc hab.le).1
    (hi.mono_set hsub) measurableSet_Ioc (fun s hs => ?_)).trans
    (setIntegral_mono_set hi (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
      (ae_of_all _ hsub))
  have hs' := Ioc_subset_Icc_self hs
  exact integral_mono (hint hab hU ⟨s, hs'⟩) (hint hT hB ⟨s, Icc_subset_Icc ha hb hs'⟩)
    (hpoint s hs')

private theorem semisimple_central_bound (S : YMHSetting n 𝔤 V) {T C₁ t : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hC₁ : 0 < C₁) (ht : t ∈ Icc (T / 8) (2 * T / 3))
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc 0 T) B)
    (hdiss : nearYMWholeSlab_dissipation S B 0 T ≤ C₁ / Real.sqrt T) :
    Real.sqrt (∫ x : Torus2, ‖(LinearMap.ker S.bracket).starProjection
      (curvature S (B t) x 0 1)‖ ^ 2) ≤ 3 * C₁ / T := by
  let b := t + T / 4
  have htb : t < b := by dsimp [b]; linarith
  have h0t : 0 ≤ t := by linarith [ht.1]
  have hbT : b ≤ T := by dsimp [b]; linarith [ht.2]
  have hsub : Icc t b ⊆ Icc 0 T := Icc_subset_Icc h0t hbT
  obtain ⟨hBz, hFz, hDz⟩ := semisimple_project_flow S htb (semisimple_restrict_flow S hB hsub)
  let Bz (s : ℝ) (x : Torus2) : Conn := WithLp.toLp 2 fun j =>
    (LinearMap.ker S.bracket).starProjection (B s x j)
  change IsYMFlowOn S (Icc t b) Bz at hBz
  change ∀ s ∈ Icc t b, ∀ x, curvature S (Bz s) x 0 1 =
    (LinearMap.ker S.bracket).starProjection (curvature S (B s) x 0 1) at hFz
  change ∀ s ∈ Icc t b, ∀ x, ‖covDivCurvature S (Bz s) x‖ ^ 2 ≤
    ‖covDivCurvature S (B s) x‖ ^ 2 at hDz
  have hdrop := semisimple_central_energy_drop S htb hBz
    (fun s x j y => bracket_starProjection_ker_bracket_left S (B s x j) y)
  have hE := hBz.curvature_energy_identity S htb.le
  have hdec : (1 - Real.exp (-(T / 2))) * (∫ x, ‖curvature S (Bz t) x 0 1‖ ^ 2) ≤
      2 * ∫ s in t..b, ∫ x, ‖covDivCurvature S (Bz s) x‖ ^ 2 := by
    rw [show 2 * (b - t) = T / 2 by dsimp [b]; ring] at hdrop
    linarith only [hdrop, hE]
  let d (s : ℝ) := ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2
  have htotal := semisimple_dissipation_integral_le S htb hT h0t hbT hBz hB hDz
  have hnonneg : 0 ≤ ∫ s in Ioc 0 T, d s := integral_nonneg fun _ =>
    integral_nonneg fun _ => sq_nonneg _
  have hbudget := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiss 2
  change Real.sqrt (∫ s in Ioc 0 T, d s) ^ 2 ≤ (C₁ / Real.sqrt T) ^ 2 at hbudget
  rw [Real.sq_sqrt hnonneg, div_pow, Real.sq_sqrt hT.le] at hbudget
  have hgap : T / 4 ≤ 1 - Real.exp (-(T / 2)) := by
    have h := Real.add_one_le_exp (T / 2)
    have hr := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(T / 2))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hr
    have hp : 0 ≤ (T / 2 + 1) * (1 - T / 4) - 1 := by
      nlinarith [mul_nonneg hT.le (sub_nonneg.mpr hT₁)]
    have hh : 0 ≤ (T / 2 + 1) * (1 - T / 4 - Real.exp (-(T / 2))) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right hh (show 0 < T / 2 + 1 by positivity)]
  have hznonneg : 0 ≤ ∫ x, ‖curvature S (Bz t) x 0 1‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hz := (mul_le_mul_of_nonneg_right hgap hznonneg).trans
    (hdec.trans (mul_le_mul_of_nonneg_left (htotal.trans hbudget) (by norm_num)))
  have hz' : (∫ x, ‖curvature S (Bz t) x 0 1‖ ^ 2) ≤ (3 * C₁ / T) ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < T / 4 by positivity)
    refine hz.trans ?_
    apply (mul_le_mul_iff_right₀ hT).mp
    field_simp
    nlinarith [sq_nonneg C₁]
  rw [← Real.sqrt_sq (show 0 ≤ 3 * C₁ / T by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [← show (∫ x, ‖curvature S (Bz t) x 0 1‖ ^ 2) =
    ∫ x, ‖(LinearMap.ker S.bracket).starProjection (curvature S (B t) x 0 1)‖ ^ 2 from
    integral_congr_ae (ae_of_all _ fun x => by
      have hx := hFz t (left_mem_Icc.mpr htb.le) x
      exact congrArg (fun z : 𝔤 => ‖z‖ ^ 2) hx)]
  exact hz'

/-- Internal (#98; TeX L13030–13068). The operator norm of the curvature action
has a lower L² bound and a lower L¹ bound on the selected low-derivative slices. -/
theorem nearYMWholeSlab_adCurvature_lower (S : YMHSetting n 𝔤 V) :
    ∃ c𝔤 : ℝ, 0 < c𝔤 ∧
      ∀ C₁ C₂ K : ℝ, 0 < C₁ → 0 < C₂ → 0 < K →
        ∃ T₀ : ℝ, 0 < T₀ ∧
          ∀ {T : ℝ}, T ∈ Ioo 0 T₀ → ∀ {B : ℝ → Torus2 → Conn},
            IsYMFlowOn S (Icc 0 T) B →
            nearYMWholeSlab_dissipation S B 0 T ≤ C₁ / Real.sqrt T →
            C₂ * |Real.log T| / T ≤ curvatureL2 S (B T) →
            let A := fun t x =>
              ‖(S.bracket (curvature S (B t) x 0 1)).toContinuousLinearMap‖
            ∀ t ∈ Icc (T / 8) (2 * T / 3),
              c𝔤 * C₂ * |Real.log T| / T ≤ Real.sqrt (∫ x : Torus2, A t x ^ 2) ∧
              (Real.sqrt (∫ x : Torus2, ‖covDivCurvature S (B t) x‖ ^ 2) ≤
                  K * |Real.log T| ^ (1 / 100 : ℝ) / T →
                c𝔤 * C₂ * |Real.log T| / T ≤ ∫ x : Torus2, A t x) := by
  obtain ⟨c, _, hc, _, had⟩ := exists_norm_bracket_equiv_norm_sub_starProjection S
  obtain ⟨N, hN, hNash⟩ := exists_covariantNashConstant (𝔤 := 𝔤) (E := 𝔤)
  let a := min (1 / 2 : ℝ) (1 / (8 * N))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha₁ : a ≤ 1 / 2 := min_le_left _ _
  have ha₂ : a * (8 * N) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨c * a, mul_pos hc ha, ?_⟩
  intro C₁ C₂ K hC₁ hC₂ hK
  -- This logarithmic threshold controls both the central energy and the Nash gradient term.
  let M := max 1 (max (6 * C₁ / C₂) ((K / (a * C₂)) ^ 2))
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨Real.exp (-M), Real.exp_pos _, ?_⟩
  intro T hT B hB hdiss hterminal A t ht
  have hTpos : 0 < T := hT.1
  have hT₁ : T ≤ 1 := hT.2.le.trans (Real.exp_le_one_iff.mpr (by linarith))
  let L := |Real.log T|
  have hL : M ≤ L := by
    have hlog := (Real.log_le_iff_le_exp hTpos).mpr hT.2.le
    simpa only [neg_neg] using (neg_le_neg hlog).trans (neg_le_abs (Real.log T))
  have hL₁ : 1 ≤ L := hM.trans hL
  let Q := C₂ * L / T
  have hQ : 0 < Q := div_pos (mul_pos hC₂ (by linarith)) hTpos
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have htT : t ≤ T := by linarith [ht.2]
  have ht' : t ∈ Icc 0 T := ⟨ht0, htT⟩
  let Z := LinearMap.ker S.bracket
  let F (r : ℝ) (x : Torus2) := curvature S (B r) x 0 1
  let φ (x : Torus2) := F t x - Z.starProjection (F t x)
  have hF := contDiffOn_curvature_torusLift S hTpos (m := 1) (hB.1.of_le (by simp)) 0 1
  have hFt : ContDiff ℝ 1 (F t ∘ torusProj) := contDiff_torusLift_slice hF ht'
  have hFc := continuous_of_continuous_comp_torusProj hFt.continuous
  have hZc := Z.starProjection.continuous.comp hFc
  have hφ : ContDiff ℝ 1 (φ ∘ torusProj) := hFt.sub (Z.starProjection.contDiff.comp hFt)
  have hφc := continuous_of_continuous_comp_torusProj hφ.continuous
  have hAc : Continuous (A t) := (S.bracket.toContinuousBilinearMap.continuous.comp hFc).norm
  have hi {f : Torus2 → ℝ} (hf : Continuous f) : Integrable f :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  let E (r : ℝ) := ∫ x, ‖F r x‖ ^ 2
  let Ez := ∫ x, ‖Z.starProjection (F t x)‖ ^ 2
  let Eφ := ∫ x, ‖φ x‖ ^ 2
  have hEn (r : ℝ) : 0 ≤ E r := integral_nonneg fun _ => sq_nonneg _
  have hEzn : 0 ≤ Ez := integral_nonneg fun _ => sq_nonneg _
  have hEφn : 0 ≤ Eφ := integral_nonneg fun _ => sq_nonneg _
  have hET : curvatureL2 S (B T) = Real.sqrt (E T) := by
    have hcT := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := F) hF (right_mem_Icc.mpr hTpos.le)).continuous
    have he := congrArg ENNReal.toReal (eLpNorm_twoFormNorm_curvature_sq S (hcT.norm.pow 2))
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (hEn T)] at he
    change curvatureL2 S (B T) ^ 2 = E T at he
    have hn : 0 ≤ curvatureL2 S (B T) := ENNReal.toReal_nonneg
    rw [← he, Real.sqrt_sq hn]
  have hE : Q ≤ Real.sqrt (E t) := by
    have hslab := semisimple_restrict_flow S hB (Icc_subset_Icc_left ht0)
    have he := hslab.curvature_energy_identity S htT
    have hd : 0 ≤ ∫ s in t..T, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2 :=
      intervalIntegral.integral_nonneg htT (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    have hle : E T ≤ E t := by
      change E T + _ = E t at he
      linarith only [he, hd]
    exact (hterminal.trans_eq hET).trans (Real.sqrt_le_sqrt hle)
  have hEz : Real.sqrt Ez ≤ Q / 2 := by
    refine (semisimple_central_bound S hTpos hT₁ hC₁ ht hB hdiss).trans ?_
    have hm : 6 * C₁ / C₂ ≤ L :=
      (le_max_left (6 * C₁ / C₂) _).trans ((le_max_right 1 _).trans hL)
    have hmul := (div_le_iff₀ hC₂).mp hm
    apply (le_div_iff₀ (show 0 < (2 : ℝ) by norm_num)).mpr
    rw [← mul_div_right_comm, div_le_div_iff_of_pos_right hTpos]
    linarith only [hmul]
  have hsplit : E t = Ez + Eφ := by
    have hiz : Integrable (fun x => ‖Z.starProjection (F t x)‖ ^ 2) := hi (hZc.norm.pow 2)
    have hip : Integrable (fun x => ‖φ x‖ ^ 2) := hi (hφc.norm.pow 2)
    change E t = (∫ x, ‖Z.starProjection (F t x)‖ ^ 2) + ∫ x, ‖φ x‖ ^ 2
    rw [← integral_add hiz hip]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simpa only [Z.starProjection_orthogonal_val, φ] using
        Submodule.norm_sq_eq_add_norm_sq_starProjection (F t x) Z
  have hφlower : Q / 2 ≤ Real.sqrt Eφ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hEφn]
    have h₁ := pow_le_pow_left₀ hQ.le hE 2
    have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hEz 2
    rw [Real.sq_sqrt (hEn t)] at h₁
    rw [Real.sq_sqrt hEzn] at h₂
    nlinarith only [h₁, h₂, hsplit, sq_nonneg Q]
  have hpoint (x : Torus2) : c * ‖φ x‖ ≤ A t x := (had (F t x)).1
  have htarget : c * a * C₂ * |Real.log T| / T = c * (a * Q) := by dsimp [Q, L]; ring
  rw [htarget]
  constructor
  · have hcomp := integral_mono (hi ((continuous_const.mul hφc.norm).pow 2))
      (hi (hAc.pow 2)) (fun x => pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _)) (hpoint x) 2)
    change (∫ x, (c * ‖φ x‖) ^ 2) ≤ ∫ x, A t x ^ 2 at hcomp
    simp_rw [mul_pow, integral_const_mul] at hcomp
    have hs := Real.sqrt_le_sqrt hcomp
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le] at hs
    exact (mul_le_mul_of_nonneg_left
      ((show a * Q ≤ Q / 2 by linarith [mul_le_mul_of_nonneg_right ha₁ hQ.le]).trans hφlower)
      hc.le).trans hs
  intro hlow
  let G := ∑ j : Fin 2, ∫ x, ‖covD S.bracket (B t) j φ x‖ ^ 2
  let mass := ∫ x, ‖φ x‖
  have hGn : 0 ≤ G := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hBt : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 ht').of_le (by simp)
  have hgrad (j : Fin 2) (x : Torus2) : ‖covD S.bracket (B t) j φ x‖ ≤
      ‖covD S.bracket (B t) j (F t) x‖ := by
    rw [show φ = F t - (fun y => Z.starProjection (F t y)) from rfl,
      covD_sub_of_contDiff _ _ hFt (Z.starProjection.contDiff.comp hFt), Pi.sub_apply,
      ← starProjection_ker_bracket_covD S (B t) (hFt.differentiable (by simp)),
      ← Z.starProjection_orthogonal_val]
    exact Zᗮ.norm_starProjection_apply_le _
  have hG : G ≤ ∫ x, ‖covDivCurvature S (B t) x‖ ^ 2 := by
    have hcont {f : Torus2 → 𝔤} (hf : ContDiff ℝ 1 (f ∘ torusProj)) (j : Fin 2) :=
      continuous_of_continuous_comp_torusProj
        (contDiff_covD_comp_torusProj S.bracket (m := 0) (hBt.of_le zero_le)
          (by simpa only [zero_add] using hf) j).continuous
    simp_rw [norm_covDivCurvature_sq]
    change G ≤ ∫ x, ‖covD S.bracket (B t) 0 (F t) x‖ ^ 2 +
      ‖covD S.bracket (B t) 1 (F t) x‖ ^ 2
    have hint (j : Fin 2) : Integrable (fun x => ‖covD S.bracket (B t) j (F t) x‖ ^ 2) :=
      hi ((hcont hFt j).norm.pow 2)
    rw [integral_add (hint 0) (hint 1)]
    simp only [G, Fin.sum_univ_two]
    apply add_le_add <;>
      exact integral_mono (hi ((hcont hφ _).norm.pow 2)) (hi ((hcont hFt _).norm.pow 2))
        (fun x => pow_le_pow_left₀ (norm_nonneg _) (hgrad _ x) 2)
  have hGsmall : Real.sqrt G ≤ a * Q := by
    have hratio : (K / (a * C₂)) ^ 2 ≤ L :=
      (le_max_right (6 * C₁ / C₂) _).trans ((le_max_right 1 _).trans hL)
    have hratio' : K / (a * C₂) ≤ Real.sqrt L := by
      simpa only [Real.sqrt_sq (show 0 ≤ K / (a * C₂) by positivity)] using
        Real.sqrt_le_sqrt hratio
    have hK' := (div_le_iff₀ (mul_pos ha hC₂)).mp hratio'
    have hpow : L ^ (1 / 100 : ℝ) ≤ Real.sqrt L := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
    refine (Real.sqrt_le_sqrt hG).trans (hlow.trans ?_)
    apply (div_le_iff₀ hTpos).mpr
    change K * L ^ (1 / 100 : ℝ) ≤ a * (C₂ * L / T) * T
    rw [← mul_div_assoc, div_mul_cancel₀ _ hTpos.ne']
    calc
      K * L ^ (1 / 100 : ℝ) ≤ K * Real.sqrt L := mul_le_mul_of_nonneg_left hpow hK.le
      _ ≤ (Real.sqrt L * (a * C₂)) * Real.sqrt L :=
        mul_le_mul_of_nonneg_right hK' (Real.sqrt_nonneg _)
      _ = a * (C₂ * L) := by
        rw [show Real.sqrt L * (a * C₂) * Real.sqrt L = a * (C₂ * (Real.sqrt L ^ 2)) by ring,
          Real.sq_sqrt (abs_nonneg _)]
  have hmass : a * Q ≤ mass := by
    by_contra! hsmall
    have hNash' : Real.sqrt Eφ ≤ N * (mass + Real.sqrt mass * G ^ (1 / 4 : ℝ)) :=
      hNash S.bracket S.inner_bracket_left (B t) φ hBt hφ
    have hquarter : G ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt G) := by
      rw [Real.sqrt_eq_rpow (Real.sqrt G), Real.sqrt_eq_rpow G, ← Real.rpow_mul hGn]
      norm_num
    have hmix : Real.sqrt mass * G ^ (1 / 4 : ℝ) ≤ a * Q := by
      rw [hquarter]
      have h := mul_le_mul (Real.sqrt_le_sqrt hsmall.le) (Real.sqrt_le_sqrt hGsmall)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rwa [← sq, Real.sq_sqrt (mul_nonneg ha.le hQ.le)] at h
    have hbound := mul_le_mul_of_nonneg_left (add_le_add hsmall.le hmix) hN.le
    have hbound' := mul_le_mul_of_nonneg_right ha₂ hQ.le
    linarith only [hφlower, hNash', hbound, hbound', hQ]
  exact (mul_le_mul_of_nonneg_left hmass hc.le).trans (by
    rw [← integral_const_mul]
    exact integral_mono (hi (continuous_const.mul hφc.norm)) (hi hAc) hpoint)

end YangMillsGlobal

end
