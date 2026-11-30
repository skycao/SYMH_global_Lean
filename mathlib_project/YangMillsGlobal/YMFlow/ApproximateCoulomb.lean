/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
public import YangMillsGlobal.Heat.PositiveTimeParametrix

import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Heat tests for the approximate Coulomb estimate -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem integral_rpow_le_of_le {t r σ p : ℝ} (ht : 0 ≤ t) (htr : t ≤ r)
    (hrσ : r ≤ σ) (hp : p < 1) :
    (∫ s in t..r, s ^ (-p)) ≤ σ ^ (1 - p) / (1 - p) := by
  have hExp : 0 < 1 - p := sub_pos.mpr hp
  rw [integral_rpow (Or.inl (by linarith only [hp])), ← sub_eq_neg_add]
  apply div_le_div_of_nonneg_right _ hExp.le
  exact (sub_le_self _ (Real.rpow_nonneg ht _)).trans
    (Real.rpow_le_rpow (ht.trans htr) hrσ hExp.le)

private theorem weighted_integral_rpow_le {t r σ p a M : ℝ} (ht : 0 ≤ t) (htr : t ≤ r)
    (hσ : σ ∈ Ioc 0 1) (hrσ : r ≤ σ) (hp : p < 1) (ha : 0 ≤ a + (1 - p))
    (hM : 0 ≤ M) : σ ^ a * (∫ s in t..r, M * s ^ (-p)) ≤ M / (1 - p) := by
  rw [intervalIntegral.integral_const_mul]
  calc
    _ ≤ σ ^ a * (M * (σ ^ (1 - p) / (1 - p))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (integral_rpow_le_of_le ht htr hrσ hp) hM)
        (Real.rpow_nonneg hσ.1.le _)
    _ = (M / (1 - p)) * σ ^ (a + (1 - p)) := by rw [Real.rpow_add hσ.1]; ring
    _ ≤ M / (1 - p) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.rpow_le_one hσ.1.le hσ.2 ha)
        (div_nonneg hM (sub_nonneg.mpr hp.le))

section HeatTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem norm_flatHeatEvolution_apply_le (r : ℝ≥0) (f : C(Torus2, E)) :
    ‖flatHeatEvolution r f‖ ≤ ‖f‖ :=
  ((flatHeatEvolution r).le_opNorm f).trans (by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (norm_flatHeatEvolution_le_one (E := E) r) (norm_nonneg f))

private theorem flatHeatEvolution_of_divergence {σ : ℝ} (hσ : 0 < σ)
    (d G : C(Torus2, E)) (P : Fin 2 → C(Torus2, E))
    (hP : ∀ j, ContDiff ℝ 1 (P j ∘ torusProj))
    (hd : ∀ x, d x = (∑ j, torusPartial j (P j) x) + G x) :
    flatHeatEvolution (Real.toNNReal σ) d =
      (∑ j, flatHeatEvolutionPartial j σ (P j)) + flatHeatEvolution (Real.toNNReal σ) G := by
  let r := Real.toNNReal σ
  have hr : (r : ℝ) = σ := Real.coe_toNNReal _ hσ.le
  let D (j : Fin 2) : C(Torus2, E) :=
    ⟨torusPartial j (P j), continuous_torusPartial (hP j) j⟩
  have hD : d = (∑ j, D j) + G := by
    apply ContinuousMap.ext
    intro x
    rw [ContinuousMap.add_apply, ContinuousMap.sum_apply]
    exact hd x
  have hJ (j : Fin 2) :
      flatHeatEvolution r (D j) = flatHeatEvolutionPartial j σ (P j) := by
    exact (flatHeatEvolution_torusPartial_eq j (hr.symm ▸ hσ) (P j) (hP j)).trans
      (congrArg (fun s => flatHeatEvolutionPartial j s (P j)) hr)
  change flatHeatEvolution r d = _ + flatHeatEvolution r G
  rw [hD, map_add, map_sum]
  simp only [hJ]

private theorem norm_heat_divergence_le {σ t p q M P₀ : ℝ} (hσ : 0 < σ)
    (d G : C(Torus2, E)) (P : Fin 2 → C(Torus2, E))
    (hP : ∀ j, ContDiff ℝ 1 (P j ∘ torusProj))
    (hd : ∀ x, d x = (∑ j, torusPartial j (P j) x) + G x)
    (hPnorm : ∀ j, ‖P j‖ ≤ M * t ^ (-p)) (hG : ‖G‖ ≤ P₀ * t ^ (-q))
    (A : Fin 2 → ℝ) (hA : ∀ j, 0 ≤ A j)
    (hK : ∀ j, ‖flatHeatEvolutionPartial (E := E) j σ‖ ≤ A j * σ ^ (-(1 / 2 : ℝ))) :
    ‖flatHeatEvolution (Real.toNNReal σ) d‖ ≤
      (∑ j, A j) * σ ^ (-(1 / 2 : ℝ)) * M * t ^ (-p) + P₀ * t ^ (-q) := by
  rw [flatHeatEvolution_of_divergence hσ d G P hP hd]
  have hNorm (j : Fin 2) : ‖flatHeatEvolutionPartial j σ (P j)‖ ≤
      A j * σ ^ (-(1 / 2 : ℝ)) * (M * t ^ (-p)) :=
    ((flatHeatEvolutionPartial j σ).le_opNorm (P j)).trans
      (mul_le_mul (hK j) (hPnorm j) (norm_nonneg _)
        (mul_nonneg (hA j) (Real.rpow_nonneg hσ.le _)))
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_flatHeatEvolution_apply_le _ _).trans hG))
  rw [mul_assoc ((∑ j, A j) * σ ^ (-(1 / 2 : ℝ))), Finset.sum_mul, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hNorm j)

private theorem intervalIntegral_field_eq_sub {t r T : ℝ} (ht : t ∈ Ioc 0 T)
    (htr : t ≤ r) (hrT : r ≤ T) (u d : ℝ → C(Torus2, E)) (hu : ContinuousOn u (Ioc 0 T))
    (hd : ContinuousOn d (Ioc 0 T))
    (hDeriv : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun z => u z x) (d s x) s) :
    (∫ s in t..r, d s) = u r - u t := by
  have hSub : Icc t r ⊆ Ioc 0 T := fun _ hs => ⟨ht.1.trans_le hs.1, hs.2.trans hrT⟩
  have hD : IntervalIntegrable d volume t r := (hd.mono hSub).intervalIntegrable_of_Icc htr
  apply ContinuousMap.ext
  intro x
  let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
  change ev (∫ s in t..r, d s) = ev (u r) - ev (u t)
  rw [← ev.intervalIntegral_comp_comm hD]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htr
    (ev.continuous.comp_continuousOn (hu.mono hSub))
    (fun s (hs : s ∈ Ioo t r) => hDeriv s ⟨ht.1.trans hs.1, hs.2.trans_le hrT⟩ x)
    ((ev.continuous.comp_continuousOn (hd.mono hSub)).intervalIntegrable_of_Icc htr)

private theorem norm_heat_slice_le_endpoint {γ σ t r T : ℝ}
    (hσ : σ ∈ Ioc 0 1) (ht : t ∈ Ioc 0 T) (htr : t ≤ r) (hrT : r ≤ T)
    (u d : ℝ → C(Torus2, E)) (hu : ContinuousOn u (Ioc 0 T))
    (hd : ContinuousOn d (Ioc 0 T))
    (hDeriv : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun z => u z x) (d s x) s) :
    σ ^ γ * ‖flatHeatEvolution (Real.toNNReal σ) (u t)‖ ≤
      σ ^ γ * ‖flatHeatEvolution (Real.toNNReal σ) (u r)‖ +
        σ ^ γ * ∫ s in t..r, ‖flatHeatEvolution (Real.toNNReal σ) (d s)‖ := by
  let H := flatHeatEvolution (E := E) (Real.toNNReal σ)
  have hSub : Icc t r ⊆ Ioc 0 T := fun _ hs => ⟨ht.1.trans_le hs.1, hs.2.trans hrT⟩
  have hI : IntervalIntegrable d volume t r := (hd.mono hSub).intervalIntegrable_of_Icc htr
  have hEq : (∫ s in t..r, H (d s)) = H (u r) - H (u t) := by
    rw [H.intervalIntegral_comp_comm hI, intervalIntegral_field_eq_sub ht htr hrT u d hu hd hDeriv,
      map_sub]
  have htEq : H (u t) = H (u r) - ∫ s in t..r, H (d s) := by
    rw [hEq, sub_sub_cancel]
  change σ ^ γ * ‖H (u t)‖ ≤ σ ^ γ * ‖H (u r)‖ + σ ^ γ * _
  rw [← mul_add, htEq]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl
    (intervalIntegral.norm_integral_le_integral_norm htr))) (Real.rpow_nonneg hσ.1.le _)

/-- The heat-test estimate behind the negative Hölder bound. The stage
with positive times integrates the divergence part against the first heat
derivative and the remaining force against the heat kernel itself. -/
theorem exists_bound_weighted_heat_of_divergence_timeDeriv :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {κ T N M Q : ℝ}, 0 < κ → κ < 1 / 2 →
      0 ≤ M → 0 ≤ Q →
      ∀ (u d G : ℝ → C(Torus2, E)) (P : Fin 2 → ℝ → C(Torus2, E)),
        ContinuousOn u (Ioc 0 T) → ContinuousOn d (Ioc 0 T) →
        (∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun z => u z x) (d s x) s) →
        (∀ s ∈ Ioc 0 T, ∀ j, ContDiff ℝ 1 (P j s ∘ torusProj)) →
        (∀ s ∈ Ioc 0 T, ∀ x, d s x = (∑ j, torusPartial j (P j s) x) + G s x) →
        ‖u T‖ ≤ N → (∀ s ∈ Ioc 0 T, s ^ (κ / 2) * ‖u s‖ ≤ N) →
        (∀ s ∈ Ioc 0 T, ∀ j, ‖P j s‖ ≤ M * s ^ (-((1 + κ) / 2))) →
        (∀ s ∈ Ioc 0 T, ‖G s‖ ≤ Q * s ^ (-(1 / 2 + κ))) →
        ∀ t ∈ Ioc 0 T, ∀ σ ∈ Ioc (0 : ℝ) 1,
          σ ^ (κ / 2) * ‖flatHeatEvolution (Real.toNNReal σ) (u t)‖ ≤
            N + A * M / (1 - (1 + κ) / 2) + Q / (1 - (1 / 2 + κ)) := by
  choose A hA hK using fun j : Fin 2 => exists_norm_flatHeatEvolutionPartial_le (E := E) j
  let L := ∑ j, A j
  have hL : 0 ≤ L := Finset.sum_nonneg (fun j _ => hA j)
  refine ⟨L, hL, fun {κ T N M Q} hκ hκ' hM hQ u d G P hu hd hDeriv hP hEq
    hEnd hNu hNp hNg t ht σ hσ => ?_⟩
  let γ := κ / 2
  let p := (1 + κ) / 2
  let q := 1 / 2 + κ
  let H := flatHeatEvolution (E := E) (Real.toNNReal σ)
  have hγ : 0 ≤ γ := (half_pos hκ).le
  have hp : p < 1 := by dsimp only [p]; linarith only [hκ']
  have hq : q < 1 := by dsimp only [q]; linarith only [hκ']
  have hErr₁ : 0 ≤ L * M / (1 - p) := div_nonneg (mul_nonneg hL hM) (sub_nonneg.mpr hp.le)
  have hErr₂ : 0 ≤ Q / (1 - q) := div_nonneg hQ (sub_nonneg.mpr hq.le)
  change σ ^ γ * ‖H (u t)‖ ≤ N + L * M / (1 - p) + Q / (1 - q)
  by_cases hst : σ ≤ t
  · have hs : σ ^ γ * ‖H (u t)‖ ≤ N :=
      (mul_le_mul (Real.rpow_le_rpow hσ.1.le hst hγ) (norm_flatHeatEvolution_apply_le _ _)
        (norm_nonneg _) (Real.rpow_nonneg ht.1.le _)).trans (hNu t ht)
    rw [add_assoc]
    exact hs.trans (le_add_of_nonneg_right (add_nonneg hErr₁ hErr₂))
  · let r := min σ T
    have htr : t ≤ r := le_min (le_of_lt (lt_of_not_ge hst)) ht.2
    have hrT : r ≤ T := min_le_right _ _
    have hrσ : r ≤ σ := min_le_left _ _
    have hInitial : σ ^ γ * ‖H (u r)‖ ≤ N := by
      rcases le_total σ T with h | h
      · have hr' : r = σ := min_eq_left h
        rw [hr']
        exact (mul_le_mul_of_nonneg_left (norm_flatHeatEvolution_apply_le _ _)
          (Real.rpow_nonneg hσ.1.le _)).trans (hNu σ ⟨hσ.1, h⟩)
      · have hr' : r = T := min_eq_right h
        rw [hr']
        exact (mul_le_mul (Real.rpow_le_one hσ.1.le hσ.2 hγ)
          (norm_flatHeatEvolution_apply_le _ _) (norm_nonneg _) zero_le_one).trans
            (by simpa only [one_mul] using hEnd)
    have hs : Icc t r ⊆ Ioc 0 T := fun _ h => ⟨ht.1.trans_le h.1, h.2.trans hrT⟩
    let a := L * σ ^ (-(1 / 2 : ℝ)) * M
    have hForce (s : ℝ) (hs' : s ∈ Icc t r) : ‖H (d s)‖ ≤ a * s ^ (-p) + Q * s ^ (-q) :=
      norm_heat_divergence_le hσ.1 (d s) (G s) (fun j => P j s)
        (hP s (hs hs')) (hEq s (hs hs')) (hNp s (hs hs')) (hNg s (hs hs'))
        A hA (fun j => hK j σ hσ.1)
    have hPower (b : ℝ) : IntervalIntegrable (fun s : ℝ => s ^ (-b)) volume t r := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le htr]
      exact continuousOn_id.rpow_const fun s hs' => Or.inl (ne_of_gt (ht.1.trans_le hs'.1))
    have hAbs : IntervalIntegrable (fun s => ‖H (d s)‖) volume t r := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le htr]
      exact (H.continuous.comp_continuousOn (hd.mono hs)).norm
    have hIntegral := intervalIntegral.integral_mono_on htr hAbs
      (((hPower p).const_mul a).add ((hPower q).const_mul Q)) hForce
    rw [intervalIntegral.integral_add ((hPower p).const_mul a) ((hPower q).const_mul Q)]
      at hIntegral
    have hGain₁ : σ ^ γ * (∫ s in t..r, a * s ^ (-p)) ≤ L * M / (1 - p) := by
      have hW : 0 ≤ γ - 1 / 2 + (1 - p) := by dsimp only [γ, p]; linarith
      have h := weighted_integral_rpow_le ht.1.le htr hσ hrσ hp hW (mul_nonneg hL hM)
      rw [intervalIntegral.integral_const_mul] at h ⊢
      convert h using 1
      have hPow : σ ^ (γ - 1 / 2) = σ ^ γ * σ ^ (-(1 / 2 : ℝ)) := by
        rw [sub_eq_add_neg, Real.rpow_add hσ.1]
      rw [hPow]
      unfold a
      ring
    have hGain₂ : σ ^ γ * (∫ s in t..r, Q * s ^ (-q)) ≤ Q / (1 - q) :=
      weighted_integral_rpow_le ht.1.le htr hσ hrσ hq (add_nonneg hγ (sub_nonneg.mpr hq.le)) hQ
    calc
      _ ≤ σ ^ γ * ‖H (u r)‖ + σ ^ γ * ∫ s in t..r, ‖H (d s)‖ :=
        norm_heat_slice_le_endpoint hσ ht htr hrT u d hu hd hDeriv
      _ ≤ N + σ ^ γ * ((∫ s in t..r, a * s ^ (-p)) + ∫ s in t..r, Q * s ^ (-q)) :=
        add_le_add hInitial (mul_le_mul_of_nonneg_left hIntegral (Real.rpow_nonneg hσ.1.le _))
      _ ≤ _ := by rw [mul_add, ← add_assoc]; exact add_le_add (add_le_add le_rfl hGain₁) hGain₂

/-- Uniform heat-tests on the smooth positive slices give a bound for the
frozen negative Hölder norm on the closed interval, including its trace. -/
theorem negHolderNorm_le_on_Icc_of_weighted_heat_bound {κ T N : ℝ} (hκ : 0 < κ) (hT : 0 < T)
    (W : ℝ → TestDual E) (hW : IsContNegHolderOn (-κ) (Icc 0 T) W)
    (u : ℝ → C(Torus2, E)) (hRep : ∀ t ∈ Ioc 0 T, IsRepresentedBy (W t) (u t))
    (hBound : ∀ t ∈ Ioc 0 T, ∀ σ ∈ Ioc (0 : ℝ) 1,
      σ ^ (κ / 2) * ‖flatHeatEvolution (Real.toNNReal σ) (u t)‖ ≤ N) :
    ∀ t ∈ Icc 0 T, negHolderNorm (-κ) (W t) ≤ ENNReal.ofReal N := by
  have ha := neg_lt_zero.mpr hκ
  have hPos (t : ℝ) (ht : t ∈ Ioc 0 T) : negHolderNorm (-κ) (W t) ≤ ENNReal.ofReal N := by
    have hDist := (hW.1 t (Ioc_subset_Icc_self ht)).1
    rw [negHolderNorm, ite_eq_left ⟨ha, hDist⟩]
    refine iSup₂_le fun σ hσ => iSup_le fun x => ?_
    have hIdent := flatHeatEvolution_eq_heatFlow hσ.1 (u t) (hRep t ht) x
    rw [neg_neg, ← hIdent, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hσ.1.le _)]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left ((flatHeatEvolution (Real.toNNReal σ) (u t)).norm_coe_le_norm x)
        (Real.rpow_nonneg hσ.1.le _)).trans (hBound t ht σ hσ))
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · subst t
    let l := 𝓝[Ioc (0 : ℝ) T] 0
    have : NeBot l := by
      apply mem_closure_iff_nhdsWithin_neBot.mp
      rw [closure_Ioc hT.ne]
      exact ⟨le_rfl, hT.le⟩
    have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hTrace : Tendsto (fun s => negHolderNorm (-κ) (W s - W 0)) l (𝓝 0) :=
      (hW.2 0 hz).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
    have hLim : Tendsto (fun s => ENNReal.ofReal N + negHolderNorm (-κ) (W s - W 0)) l
        (𝓝 (ENNReal.ofReal N)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := ENNReal.ofReal N)).add hTrace
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hLim
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T)] with s hs
    have hsDist := (hW.1 s (Ioc_subset_Icc_self hs)).1
    have h0Dist := (hW.1 0 hz).1
    calc
      negHolderNorm (-κ) (W 0) = negHolderNorm (-κ) (W s + -(W s - W 0)) := by
        rw [show W s + -(W s - W 0) = W 0 by abel]
      _ ≤ negHolderNorm (-κ) (W s) + negHolderNorm (-κ) (-(W s - W 0)) :=
        negHolderNorm_add_le_of_isDistribution ha hsDist (hsDist.sub h0Dist).neg
      _ ≤ _ := by rw [negHolderNorm_neg]; exact add_le_add (hPos s hs) le_rfl
  · exact hPos t ⟨h, ht.2⟩

end HeatTest

section YangMillsFlow

private abbrev TimeSpace := ℝ × (Fin 2 → ℝ)

private theorem continuousOn_positive_of_closedSlabs {E : Type*} [TopologicalSpace E]
    {f : TimeSpace → E} {T : ℝ}
    (h : ∀ a, 0 < a → a < T → ContinuousOn f (Icc a T ×ˢ univ)) :
    ContinuousOn f (Ioc 0 T ×ˢ univ) := by
  intro z hz
  obtain ⟨a, ha, haz⟩ := exists_between hz.1.1
  let U : Set TimeSpace := {p | a < p.1}
  have hU : U ∈ 𝓝 z := (isOpen_lt continuous_const continuous_fst).mem_nhds haz
  have hSub : (Ioc 0 T ×ˢ (univ : Set (Fin 2 → ℝ))) ∩ U ⊆ Icc a T ×ˢ univ :=
    fun _ hp => ⟨⟨hp.2.le, hp.1.1.2⟩, hp.1.2⟩
  exact (continuousWithinAt_inter hU).mp
    ((h a ha (haz.trans_le hz.1.2) z ⟨⟨haz.le, hz.1.2⟩, hz.2⟩).mono hSub)

private noncomputable def positiveTimeField {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun q : TimeSpace => f q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ))
    (t : ℝ) : C(Torus2, E) :=
  if ht : t ∈ Ioc 0 T then
    (⟨fun q : Ioc (0 : ℝ) T × Torus2 => f q.1 q.2, continuous_torusLift_slab hf⟩ :
      C(Ioc (0 : ℝ) T × Torus2, E)).curry ⟨t, ht⟩
  else 0

private theorem positiveTimeField_apply {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun q : TimeSpace => f q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) : positiveTimeField hf t x = f t x := by
  rw [positiveTimeField, dite_eq_left ht]
  rfl

private theorem continuousOn_positiveTimeField {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun q : TimeSpace => f q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ)) :
    ContinuousOn (positiveTimeField hf) (Ioc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let F : C(Ioc (0 : ℝ) T × Torus2, E) := ⟨_, continuous_torusLift_slab hf⟩
  apply F.curry.continuous.congr
  intro t
  change _ = positiveTimeField hf (t : ℝ)
  rw [positiveTimeField, dite_eq_left t.property]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def curvatureColumn (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (j : Fin 2) (x : Torus2) : OneFormVal 𝔤 :=
  WithLp.toLp 2 (curvature S A x j)

private noncomputable def connectionCurvatureProduct (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) : OneFormVal 𝔤 :=
  WithLp.toLp 2 fun i => ∑ j : Fin 2, S.bracket (A x j) (curvature S A x j i)

private theorem contDiffOn_curvatureColumn (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {a b : ℝ} (hab : a < b) {m : ℕ∞ω}
    (hB : ContDiffOn ℝ (m + 1) (fun q : TimeSpace => B q.1 (torusProj q.2)) (Icc a b ×ˢ univ))
    (j : Fin 2) :
    ContDiffOn ℝ m (fun q : TimeSpace => curvatureColumn S (B q.1) j (torusProj q.2))
      (Icc a b ×ˢ univ) := by
  have hF := contDiffOn_curvature S hab hB
  apply contDiffOn_piLp'
  intro i
  change ContDiffOn ℝ m (fun q : TimeSpace => curvature S (B q.1) (torusProj q.2) j i) _
  fin_cases j <;> fin_cases i
  · simpa only [curvature_self] using (contDiffOn_const (c := (0 : 𝔤)))
  · exact hF
  · change ContDiffOn ℝ m (fun q : TimeSpace => curvature S (B q.1) (torusProj q.2) 1 0) _
    simpa only [curvature_swap S _ _ 0 1] using hF.neg
  · simpa only [curvature_self] using (contDiffOn_const (c := (0 : 𝔤)))

private theorem contDiffOn_connectionCurvatureProduct (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {a b : ℝ} (hab : a < b) {m : ℕ∞ω}
    (hB : ContDiffOn ℝ (m + 1) (fun q : TimeSpace => B q.1 (torusProj q.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ m (fun q : TimeSpace => connectionCurvatureProduct S (B q.1) (torusProj q.2))
      (Icc a b ×ˢ univ) := by
  let L (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  apply contDiffOn_piLp'
  intro i
  have hTerm (j : Fin 2) : ContDiffOn ℝ m (fun q : TimeSpace =>
      S.bracket (B q.1 (torusProj q.2) j) (curvature S (B q.1) (torusProj q.2) j i))
      (Icc a b ×ˢ univ) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn
      ((L j).contDiff.comp_contDiffOn (hB.of_le (by simp)))).clm_apply
      ((L i).contDiff.comp_contDiffOn (contDiffOn_curvatureColumn S hab hB j))
  change ContDiffOn ℝ m (fun q : TimeSpace =>
    ∑ j : Fin 2, S.bracket (B q.1 (torusProj q.2) j) (curvature S (B q.1) (torusProj q.2) j i)) _
  simpa only [Fin.sum_univ_two] using (hTerm 0).add (hTerm 1)

omit [FiniteDimensional ℝ 𝔤] in
private theorem torusPartial_oneForm_component {f : Torus2 → OneFormVal 𝔤}
    (hf : Differentiable ℝ (f ∘ torusProj)) (j i : Fin 2) (x : Torus2) :
    torusPartial j f x i = torusPartial j (fun y => f y i) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hd := L.hasFDerivAt.comp y (hf y).hasFDerivAt
  change HasFDerivAt ((fun z => f z i) ∘ torusProj) _ y at hd
  rw [torusPartial_torusProj (hf y), torusPartial_torusProj hd.differentiableAt, hd.fderiv]
  rfl

private theorem ym_velocity_eq_divergence_curvature (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤}
    (hP : ∀ j, Differentiable ℝ (curvatureColumn S A j ∘ torusProj)) (x : Torus2) :
    -covDivCurvature S A x =
      (∑ j, torusPartial j (curvatureColumn S A j) x) + connectionCurvatureProduct S A x := by
  ext i
  have hSum : (∑ j, torusPartial j (curvatureColumn S A j) x) i =
      ∑ j, torusPartial j (curvatureColumn S A j) x i := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, PiLp.add_apply]
  have hTerm (j : Fin 2) : torusPartial j (curvatureColumn S A j) x i =
      torusPartial j (fun y => curvature S A y j i) x :=
    torusPartial_oneForm_component (hP j) j i x
  simp only [PiLp.neg_apply, PiLp.add_apply, hSum, hTerm]
  change -(-∑ j, covD S.bracket A j (fun y => curvature S A y j i) x) =
    (∑ j, torusPartial j (fun y => curvature S A y j i) x) +
      ∑ j, S.bracket (A x j) (curvature S A x j i)
  simp only [neg_neg, covD, Finset.sum_add_distrib]

omit [FiniteDimensional ℝ 𝔤] in
private theorem oneForm_norm_le_two_mul {v : OneFormVal 𝔤} {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ i, ‖v i‖ ≤ M) : ‖v‖ ≤ 2 * M := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (mul_nonneg (by norm_num) hM), Fin.sum_univ_two]
  have h0 := pow_le_pow_left₀ (norm_nonneg (v 0)) (hv 0) 2
  have h1 := pow_le_pow_left₀ (norm_nonneg (v 1)) (hv 1) 2
  nlinarith only [h0, h1, sq_nonneg M]

private theorem curvature_component_norm_le (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) (j i : Fin 2) : ‖curvature S A x j i‖ ≤ twoFormNorm (curvature S A x) := by
  rw [twoFormNorm_curvature_eq_norm]
  fin_cases j <;> fin_cases i
  · simp only [curvature_self, norm_zero, norm_nonneg]
  · exact le_rfl
  · change ‖curvature S A x 1 0‖ ≤ _
    rw [curvature_swap S A x 0 1, norm_neg]
  · simp only [curvature_self, norm_zero, norm_nonneg]

private theorem norm_connectionCurvatureProduct_le (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    ‖connectionCurvatureProduct S A x‖ ≤
      4 * ‖S.bracket.toContinuousBilinearMap‖ * ‖A x‖ * twoFormNorm (curvature S A x) := by
  let C := S.bracket.toContinuousBilinearMap
  let N := twoFormNorm (curvature S A x)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hTerm (j i : Fin 2) : ‖S.bracket (A x j) (curvature S A x j i)‖ ≤ ‖C‖ * ‖A x‖ * N :=
    (((C (A x j)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (C.le_opNorm _) (norm_nonneg _))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (A x) j) (norm_nonneg C))
        (curvature_component_norm_le S A x j i) (norm_nonneg _)
        (mul_nonneg (norm_nonneg C) (norm_nonneg (A x))))
  have hComp (i : Fin 2) : ‖connectionCurvatureProduct S A x i‖ ≤ 2 * (‖C‖ * ‖A x‖ * N) := by
    change ‖∑ j, S.bracket (A x j) (curvature S A x j i)‖ ≤ _
    rw [Fin.sum_univ_two, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hTerm 0 i) (hTerm 1 i))
  calc
    _ ≤ 2 * (2 * (‖C‖ * ‖A x‖ * N)) := oneForm_norm_le_two_mul
      (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (norm_nonneg C) (norm_nonneg _)) hN)) hComp
    _ = _ := by ring

private theorem curvatureColumn_regular_at_positive_slabs (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {a : ℝ} (ha : 0 < a) (hab : a < T) (j : Fin 2) :
    ContDiffOn ℝ 1 (fun q : TimeSpace => curvatureColumn S (B q.1) j (torusProj q.2))
      (Icc a T ×ˢ univ) :=
  contDiffOn_curvatureColumn S hab (m := 1)
    ((hB.1.of_le (by simp)).mono
      (Set.prod_mono (fun _ hp => ⟨ha.trans_le hp.1, hp.2⟩) Subset.rfl)) j

private theorem continuousOn_ymVelocity_positive_lift (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B) :
    ContinuousOn (fun q : TimeSpace => -covDivCurvature S (B q.1) (torusProj q.2))
      (Ioc 0 T ×ˢ univ) := by
  apply continuousOn_positive_of_closedSlabs
  intro a ha hab
  have hP (j : Fin 2) := curvatureColumn_regular_at_positive_slabs S hB ha hab j
  have hPart (j : Fin 2) : ContinuousOn (fun q : TimeSpace =>
      torusPartial j (curvatureColumn S (B q.1) j) (torusProj q.2)) (Icc a T ×ˢ univ) :=
    (contDiffOn_torusPartial hab (m := 0) (f := fun t => curvatureColumn S (B t) j)
      (by simpa only [zero_add] using hP j) j).continuousOn
  have hG := (contDiffOn_connectionCurvatureProduct S hab (m := 0)
    ((hB.1.of_le (by simp)).mono
      (Set.prod_mono (fun _ hp => ⟨ha.trans_le hp.1, hp.2⟩) Subset.rfl))).continuousOn
  refine (((hPart 0).add (hPart 1)).add hG).congr fun q hq => ?_
  have hSlice (j : Fin 2) : ContDiff ℝ 1 (curvatureColumn S (B q.1) j ∘ torusProj) :=
    contDiff_torus_slice (f := fun t => curvatureColumn S (B t) j) (hP j) hq.1
  simpa only [Fin.sum_univ_two, Pi.add_apply] using ym_velocity_eq_divergence_curvature S
    (fun j => (hSlice j).differentiable (by norm_num)) (torusProj q.2)

private theorem weighted_norm_le_of_integral_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T γ M N : ℝ} (hγ : 0 < γ) (hT : T ≤ 1)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (u : ℝ → E) (hu : ContinuousOn u (Ioc 0 T))
    (hDeriv : ∀ s ∈ Ioo 0 T, ∃ d : E, HasDerivAt u d s ∧ s ^ (γ + 1) * ‖d‖ ≤ M)
    (hEnd : ‖u T‖ ≤ N) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    t ^ γ * ‖u t‖ ≤ N + M / γ := by
  have hInt : IntervalIntegrable (fun r : ℝ => M * r ^ (-(γ + 1))) volume t T := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht.2
    have hPower : ContinuousOn (fun r : ℝ => r ^ (-(γ + 1))) (Icc t T) :=
      continuousOn_id.rpow_const fun _ hs => Or.inl (ht.1.trans_le hs.1).ne'
    exact continuousOn_const.mul hPower
  have hSub : Icc t T ⊆ Ioc 0 T := fun _ hs => ⟨ht.1.trans_le hs.1, hs.2⟩
  have hDiff (s : ℝ) (hs : s ∈ Ioo t T) := hDeriv s ⟨ht.1.trans hs.1, hs.2⟩
  have hEst := norm_sub_le_integral_of_norm_deriv_le_of_le ht.2 (hu.mono hSub)
    (fun s hs => ((hDiff s hs).choose_spec.1.differentiableAt).differentiableWithinAt)
    (Filter.Eventually.of_forall fun s hs => by
      have hs₀ := ht.1.trans hs.1
      rw [(hDiff s hs).choose_spec.1.deriv, Real.rpow_neg hs₀.le, ← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hs₀ _)).mpr
      simpa only [mul_comm] using (hDiff s hs).choose_spec.2) hInt
  have hz : (0 : ℝ) ∉ uIcc t T := by rw [uIcc_of_le ht.2]; exact fun hs => ht.1.not_ge hs.1
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, hz⟩),
    show -(γ + 1) + 1 = -γ by ring] at hEst
  have hSubNorm : ‖u t - u T‖ ≤ (M / γ) * t ^ (-γ) := by
    rw [norm_sub_rev]
    calc
      _ ≤ M * ((T ^ (-γ) - t ^ (-γ)) / (-γ)) := hEst
      _ = (M / γ) * (t ^ (-γ) - T ^ (-γ)) := by rw [div_neg]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sub_le_self _ (Real.rpow_nonneg (ht.1.trans_le ht.2).le _)) (div_nonneg hM hγ.le)
  have hCancel : t ^ γ * t ^ (-γ) = 1 := by
    rw [← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero]
  calc
    _ = t ^ γ * ‖(u t - u T) + u T‖ := by rw [sub_add_cancel]
    _ ≤ t ^ γ * ((M / γ) * t ^ (-γ) + N) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hSubNorm hEnd))
        (Real.rpow_nonneg ht.1.le _)
    _ = t ^ γ * N + (M / γ) * (t ^ γ * t ^ (-γ)) := by ring
    _ ≤ _ := by
      rw [hCancel, mul_one]
      have hWt : t ^ γ * N ≤ N := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (Real.rpow_le_one ht.1.le (ht.2.trans hT) hγ.le) hN
      exact add_le_add hWt le_rfl

/-- Backward integration gives the quantitative first connection bound in
the approximate Coulomb lemma (TeX L6164 and L6175–6179). -/
theorem weighted_norm_ymFlow_le_terminal (S : YMHSetting n 𝔤 V) {κ T N M : ℝ}
    (hκ : 0 < κ) (hT : T ≤ 1) (hM : 0 ≤ M) (hN : 0 ≤ N)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hEnd : ∀ x, ‖B T x‖ ≤ N)
    (hVel : ∀ s ∈ Ioc 0 T, ∀ x,
      s ^ ((2 + κ) / 2) * ‖covDivCurvature S (B s) x‖ ≤ M) :
    ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖B t x‖ ≤ N + M / (κ / 2) := by
  intro t ht x
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  refine weighted_norm_le_of_integral_deriv (half_pos hκ) hT hM hN (fun s => B s (torusProj y))
    (hB.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs, mem_univ _⟩)) ?_ (hEnd _) ht
  intro s hs
  exact ⟨-covDivCurvature S (B s) (torusProj y),
    hB.2 s (by rwa [interior_Ioc]) (torusProj y),
    by simpa only [norm_neg, show κ / 2 + 1 = (2 + κ) / 2 by ring] using
      hVel s (Ioo_subset_Ioc_self hs) (torusProj y)⟩

private theorem norm_le_of_weighted_le {s p N n : ℝ} (hs : 0 < s) (h : s ^ p * n ≤ N) :
    n ≤ N * s ^ (-p) := by
  rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hs p)]
  simpa only [mul_comm] using h

/-- Quantitative negative Hölder control on a closed slab of Yang–Mills
flow, including the distributional trace at zero (TeX L6165 and L6181–6197). -/
theorem exists_negHolderNorm_le_ymFlow_of_terminal_bound (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ {T N M₀ M₁ : ℝ}, 0 < T → T ≤ 1 → 0 ≤ N → 0 ≤ M₀ → 0 ≤ M₁ →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
        (∀ x, ‖B T x‖ ≤ N) →
        (∀ s ∈ Ioc 0 T, ∀ x,
          s ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B s) x) ≤ M₀) →
        (∀ s ∈ Ioc 0 T, ∀ x,
          s ^ ((2 + κ) / 2) * ‖covDivCurvature S (B s) x‖ ≤ M₁) →
        ∀ W : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Icc 0 T) W →
          (∀ t ∈ Ioc 0 T, IsRepresentedBy (W t) (B t)) →
          ∀ t ∈ Icc 0 T,
            let K := N + M₁ / (κ / 2)
            negHolderNorm (-κ) (W t) ≤ ENNReal.ofReal (K + C₀ * M₀ + C₁ * K * M₀) := by
  obtain ⟨A, hA, hHeat⟩ := exists_bound_weighted_heat_of_divergence_timeDeriv (E := OneFormVal 𝔤)
  let p := (1 + κ) / 2
  let q := 1 / 2 + κ
  let L := ‖S.bracket.toContinuousBilinearMap‖
  have hL : 0 ≤ L := norm_nonneg S.bracket.toContinuousBilinearMap
  have hp : 0 ≤ 1 - p := by dsimp only [p]; linarith only [hκ']
  have hq : 0 ≤ 1 - q := by dsimp only [q]; linarith only [hκ']
  refine ⟨2 * A / (1 - p), 4 * L / (1 - q), div_nonneg (mul_nonneg zero_le_two hA) hp,
    div_nonneg (mul_nonneg (by norm_num) hL) hq, ?_⟩
  intro T N M₀ M₁ hT hT₁ hN hM₀ hM₁ B hB hEnd hF hVel W hW hRep
  let K := N + M₁ / (κ / 2)
  have hK : 0 ≤ K := add_nonneg hN (div_nonneg hM₁ (half_pos hκ).le)
  have hBN := weighted_norm_ymFlow_le_terminal S hκ hT₁ hM₁ hN hB hEnd hVel
  let u := positiveTimeField (f := B) hB.1.continuousOn
  let v (s : ℝ) (x : Torus2) := -covDivCurvature S (B s) x
  have hDlift : ContinuousOn (fun q : TimeSpace => v q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ) :=
    continuousOn_ymVelocity_positive_lift S hB
  let d := positiveTimeField (f := v) hDlift
  have hPlift (j : Fin 2) : ContinuousOn (fun q : TimeSpace =>
      curvatureColumn S (B q.1) j (torusProj q.2)) (Ioc 0 T ×ˢ univ) :=
    continuousOn_positive_of_closedSlabs fun _ ha hab =>
      (curvatureColumn_regular_at_positive_slabs S hB ha hab j).continuousOn
  let P (j : Fin 2) := positiveTimeField (f := fun t => curvatureColumn S (B t) j) (hPlift j)
  let g (s : ℝ) := connectionCurvatureProduct S (B s)
  have hGlift : ContinuousOn (fun q : TimeSpace => g q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ) := by
    apply continuousOn_positive_of_closedSlabs
    intro a ha hab
    exact (contDiffOn_connectionCurvatureProduct S hab (m := 0)
      ((hB.1.of_le (by simp)).mono
        (Set.prod_mono (fun _ h => ⟨ha.trans_le h.1, h.2⟩) Subset.rfl))).continuousOn
  let G := positiveTimeField (f := g) hGlift
  have hUval (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) : u s x = B s x :=
    positiveTimeField_apply (f := B) hB.1.continuousOn hs x
  have hPval (s : ℝ) (hs : s ∈ Ioc 0 T) (j : Fin 2) :
      (P j s : Torus2 → OneFormVal 𝔤) = curvatureColumn S (B s) j :=
    funext (positiveTimeField_apply (f := fun t => curvatureColumn S (B t) j) (hPlift j) hs)
  have hDval (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) : d s x = v s x :=
    positiveTimeField_apply (f := v) hDlift hs x
  have hGval (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) : G s x = g s x :=
    positiveTimeField_apply (f := g) hGlift hs x
  have hsmooth (s : ℝ) (hs : s ∈ Ioc 0 T) (j : Fin 2) :
      ContDiff ℝ 1 (P j s ∘ torusProj) := by
    obtain ⟨a, ha, has⟩ := exists_between hs.1
    rw [hPval s hs j]
    exact contDiff_torus_slice (f := fun t => curvatureColumn S (B t) j)
      (curvatureColumn_regular_at_positive_slabs S hB ha (has.trans_le hs.2) j)
      (show s ∈ Icc a T from ⟨has.le, hs.2⟩)
  have hDecomp (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) :
      d s x = (∑ j, torusPartial j (P j s) x) + G s x := by
    rw [hDval s hs x, hGval s hs x]
    simp only [hPval s hs]
    apply ym_velocity_eq_divergence_curvature S
    intro j
    rw [← hPval s hs j]
    exact (hsmooth s hs j).differentiable (by norm_num)
  have hD (s : ℝ) (hs : s ∈ Ioo 0 T) (x : Torus2) :
      HasDerivAt (fun r => u r x) (d s x) s := by
    rw [hDval s (Ioo_subset_Ioc_self hs) x]
    apply (hB.2 s (by rwa [interior_Ioc]) x).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact hUval r (Ioo_subset_Ioc_self hr) x
  have hUT : ‖u T‖ ≤ K := (ContinuousMap.norm_le _ hN |>.mpr (fun x => by
    rw [hUval T ⟨hT, le_rfl⟩ x]
    exact hEnd x)).trans (le_add_of_nonneg_right (div_nonneg hM₁ (half_pos hκ).le))
  have hUN (s : ℝ) (hs : s ∈ Ioc 0 T) : s ^ (κ / 2) * ‖u s‖ ≤ K := by
    have hn := Real.rpow_nonneg hs.1.le (κ / 2)
    rw [← Real.norm_of_nonneg hn, ← norm_smul]
    refine (ContinuousMap.norm_le _ hK).mpr fun x => ?_
    rw [ContinuousMap.smul_apply, norm_smul, Real.norm_of_nonneg hn, hUval s hs x]
    exact hBN s hs x
  have hPN (s : ℝ) (hs : s ∈ Ioc 0 T) (j : Fin 2) :
      ‖P j s‖ ≤ (2 * M₀) * s ^ (-p) := by
    have hMp := mul_nonneg hM₀ (Real.rpow_nonneg hs.1.le (-p))
    refine (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg zero_le_two hM₀)
      (Real.rpow_nonneg hs.1.le _))).mpr fun x => ?_
    rw [show P j s x = curvatureColumn S (B s) j x from congrFun (hPval s hs j) x, mul_assoc]
    exact oneForm_norm_le_two_mul hMp fun i => (curvature_component_norm_le S (B s) x j i).trans
      (norm_le_of_weighted_le hs.1 (hF s hs x))
  let Q := 4 * L * K * M₀
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) hK) hM₀
  have hGN (s : ℝ) (hs : s ∈ Ioc 0 T) : ‖G s‖ ≤ Q * s ^ (-q) := by
    refine (ContinuousMap.norm_le _ (mul_nonneg hQ (Real.rpow_nonneg hs.1.le _))).mpr fun x => ?_
    rw [hGval s hs x]
    have hFn := norm_le_of_weighted_le hs.1 (hF s hs x)
    have hBn := norm_le_of_weighted_le hs.1 (hBN s hs x)
    calc
      _ ≤ 4 * L * ‖B s x‖ * twoFormNorm (curvature S (B s) x) :=
        norm_connectionCurvatureProduct_le S (B s) x
      _ ≤ 4 * L * (K * s ^ (-(κ / 2))) * (M₀ * s ^ (-p)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBn (mul_nonneg (by norm_num) hL))
          hFn (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hL)
            (mul_nonneg hK (Real.rpow_nonneg hs.1.le _)))
      _ = Q * s ^ (-q) := by
        have hExponent : -(κ / 2) + -p = -q := by dsimp only [p, q]; ring
        rw [show 4 * L * (K * s ^ (-(κ / 2))) * (M₀ * s ^ (-p)) =
            Q * (s ^ (-(κ / 2)) * s ^ (-p)) by dsimp only [Q]; ring,
          ← Real.rpow_add hs.1, hExponent]
  have hHeatBound := hHeat hκ hκ' (mul_nonneg zero_le_two hM₀) hQ u d G P
    (continuousOn_positiveTimeField (f := B) hB.1.continuousOn)
    (continuousOn_positiveTimeField (f := v) hDlift)
    hD hsmooth hDecomp hUT hUN hPN hGN
  have hTraceRep (t : ℝ) (ht : t ∈ Ioc 0 T) : IsRepresentedBy (W t) (u t) := by
    rw [show (u t : Torus2 → OneFormVal 𝔤) = B t from funext (hUval t ht)]
    exact hRep t ht
  have hBound := negHolderNorm_le_on_Icc_of_weighted_heat_bound hκ hT W hW u hTraceRep hHeatBound
  intro t ht
  have hRewrite : K + A * (2 * M₀) / (1 - p) + Q / (1 - q) =
      K + (2 * A / (1 - p)) * M₀ + (4 * L / (1 - q)) * K * M₀ := by
    dsimp only [Q]
    ring
  change _ ≤ ENNReal.ofReal (K + (2 * A / (1 - p)) * M₀ + (4 * L / (1 - q)) * K * M₀)
  rw [← hRewrite]
  exact hBound t ht

end YangMillsFlow

end YangMillsGlobal

end
