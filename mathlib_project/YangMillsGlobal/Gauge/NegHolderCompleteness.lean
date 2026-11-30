/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Gauge.FourierDensity
public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Completeness for the negative Hölder norm -/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem isDistribution_of_negHolderNorm_ne_top {α : ℝ} {u : TestDual E}
    (hu : negHolderNorm α u ≠ ⊤) : IsDistribution u := by
  by_contra h
  exact hu (by simp [negHolderNorm, h])

private theorem norm_angle_smul_add_le (θ : Real.Angle) (u v : E) :
    ‖θ.cos • u + θ.sin • v‖ ≤ ‖u‖ + ‖v‖ := by
  have hc : |θ.cos| ≤ 1 := Real.Angle.induction_on θ fun x => by
    rw [Real.Angle.cos_coe]
    exact Real.abs_cos_le_one x
  have hs : |θ.sin| ≤ 1 := Real.Angle.induction_on θ fun x => by
    rw [Real.Angle.sin_coe]
    exact Real.abs_sin_le_one x
  calc
    _ ≤ ‖θ.cos • u‖ + ‖θ.sin • v‖ := norm_add_le _ _
    _ = |θ.cos| * ‖u‖ + |θ.sin| * ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ _ := by
      simpa only [one_mul] using
        add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg u))
          (mul_le_mul_of_nonneg_right hs (norm_nonneg v))

variable [CompleteSpace E]

/-- At positive time the frozen heat series respects pointwise test convergence
along an eventually bounded sequence in the negative Hölder norm. -/
theorem tendsto_heatFlow_of_tendsto_testDual_apply {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {u : ℕ → TestDual E} {v : TestDual E}
    (hv : ∀ φ : testFunctions, Tendsto (fun n => u n φ) atTop (𝓝 (v φ)))
    {R : ℝ≥0∞} (hR : R ≠ ⊤) (hB : ∀ᶠ n in atTop, negHolderNorm (-κ) (u n) ≤ R)
    {t : ℝ} (ht : 0 < t) (x : Torus2) :
    Tendsto (fun n => heatFlow t (u n) x) atTop (𝓝 (heatFlow t v x)) := by
  unfold heatFlow
  apply Tendsto.const_smul
  let C := Real.exp 1 * MeasureTheory.volume.real (Set.univ : Set Torus2) * R.toReal
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine tendsto_tsum_of_dominated_convergence
    ((summable_torusHeatFourierWeight_mul_pow 2 ht).mul_left (2 * C)) ?_ ?_
  · intro k
    exact (((hv (trigCos k)).const_smul _).add ((hv (trigSin k)).const_smul _)).const_smul _
  · filter_upwards [hB] with n hn k
    have hnfin : negHolderNorm (-κ) (u n) ≠ ⊤ := ne_top_of_le_ne_top hR hn
    obtain ⟨ha, hb⟩ := norm_apply_trig_le_negHolderNorm hκ hκ₂ hnfin k
    have hnR := ENNReal.toReal_mono hR hn
    let W := (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ 2
    have hCW : Real.exp 1 * MeasureTheory.volume.real (Set.univ : Set Torus2) *
          (negHolderNorm (-κ) (u n)).toReal * W ≤ C * W := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnR (by positivity)) (by dsimp [W]; positivity)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) *
          (‖u n (trigCos k)‖ + ‖u n (trigSin k)‖) :=
        mul_le_mul_of_nonneg_left (norm_angle_smul_add_le _ _ _) (Real.exp_pos _).le
      _ ≤ Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) * (C * W + C * W) :=
        mul_le_mul_of_nonneg_left (add_le_add (ha.trans hCW) (hb.trans hCW)) (Real.exp_pos _).le
      _ = _ := by dsimp only [W]; ring

/-- A Cauchy sequence for the frozen negative Hölder norm has a limit in that norm
among periodic distributions of finite norm. The range includes all exponents
used in the rough gauge action. -/
theorem exists_negHolderNorm_limit_of_cauchy {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    (u : ℕ → TestDual E) (hf : ∀ n, negHolderNorm (-κ) (u n) ≠ ⊤)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      negHolderNorm (-κ) (u n - u m) ≤ ENNReal.ofReal ε) :
    ∃ v : TestDual E, IsDistribution v ∧ negHolderNorm (-κ) v ≠ ⊤ ∧
      Tendsto (fun n => negHolderNorm (-κ) (u n - v)) atTop (𝓝 0) := by
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  have hd (n : ℕ) : IsDistribution (u n) := isDistribution_of_negHolderNorm_ne_top (hf n)
  have htest (φ : testFunctions) : CauchySeq (fun n => u n φ) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    let D := |negNormOrderConst * cNorm 6 φ|
    let δ := ε / (D + 1)
    have hD : 0 ≤ D := abs_nonneg _
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hδD : δ * D < ε := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < D + 1)]
      linarith
    obtain ⟨N, hN⟩ := hc δ hδ
    refine ⟨N, fun n hn m hm => ?_⟩
    have hNm := hN n hn m hm
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNm
    have hbound := norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hfin φ
    have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNm).trans_eq
      (ENNReal.toReal_ofReal hδ.le)
    rw [dist_eq_norm]
    change ‖(u n - u m) φ‖ < ε
    calc
      _ ≤ negNormOrderConst * (negHolderNorm (-κ) (u n - u m)).toReal * cNorm 6 φ := hbound
      _ = (negHolderNorm (-κ) (u n - u m)).toReal * (negNormOrderConst * cNorm 6 φ) := by ring
      _ ≤ (negHolderNorm (-κ) (u n - u m)).toReal * D :=
        mul_le_mul_of_nonneg_left (le_abs_self _) ENNReal.toReal_nonneg
      _ ≤ δ * D := mul_le_mul_of_nonneg_right hreal hD
      _ < ε := hδD
  choose v₀ hv₀ using fun φ => cauchySeq_tendsto_of_complete (htest φ)
  let v : TestDual E :=
    { toFun := v₀
      map_add' := fun φ ψ => tendsto_nhds_unique (hv₀ (φ + ψ))
        (by simpa only [map_add] using (hv₀ φ).add (hv₀ ψ))
      map_smul' := fun r φ => tendsto_nhds_unique (hv₀ (r • φ))
        (by simpa only [map_smul, RingHom.id_apply] using (hv₀ φ).const_smul r) }
  obtain ⟨N, hN⟩ := hc 1 one_pos
  let R := ENNReal.ofReal 1 + negHolderNorm (-κ) (u N)
  have hR : R ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hf N⟩
  have hB : ∀ᶠ n in atTop, negHolderNorm (-κ) (u n) ≤ R := by
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    calc
      _ = negHolderNorm (-κ) ((u n - u N) + u N) := by rw [sub_add_cancel]
      _ ≤ negHolderNorm (-κ) (u n - u N) + negHolderNorm (-κ) (u N) :=
        negHolderNorm_add_le_of_isDistribution hα ((hd n).sub (hd N)) (hd N)
      _ ≤ R := add_le_add (hN n hn N le_rfl) le_rfl
  have hdv : IsDistribution v := by
    refine ⟨6, |negNormOrderConst| * R.toReal, fun φ => ?_⟩
    apply le_of_tendsto (tendsto_norm.comp (hv₀ φ))
    filter_upwards [hB] with n hn
    exact (norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ (hf n) φ).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_abs_self _) (ENNReal.toReal_mono hR hn)
          ENNReal.toReal_nonneg (abs_nonneg _))
        (cNorm_nonneg _ _))
  have hH {t : ℝ} (ht : 0 < t) (x : Torus2) :=
    tendsto_heatFlow_of_tendsto_testDual_apply hκ hκ₂ (v := v) hv₀ hR hB ht x
  have hlim (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      negHolderNorm (-κ) (u n - v) ≤ ENNReal.ofReal ε := by
    obtain ⟨M, hM⟩ := hc ε hε
    refine eventually_atTop.mpr ⟨M, fun n hn => ?_⟩
    rw [negHolderNorm, ite_eq_left ⟨hα, (hd n).sub hdv⟩]
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    have heq (w : TestDual E) (hw : IsDistribution w) :
        heatFlow t (u n - w) x = heatFlow t (u n) x - heatFlow t w x := by
      rw [sub_eq_add_neg, heatFlow_add_of_isDistribution (hd n) hw.neg ht.1,
        heatFlow_neg, ← sub_eq_add_neg]
    rw [heq v hdv]
    have hT : Tendsto (fun m => ENNReal.ofReal (t ^ (-(-κ) / 2)) *
          ‖heatFlow t (u n) x - heatFlow t (u m) x‖ₑ) atTop
        (𝓝 (ENNReal.ofReal (t ^ (-(-κ) / 2)) * ‖heatFlow t (u n) x - heatFlow t v x‖ₑ)) :=
      ENNReal.Tendsto.const_mul (tendsto_const_nhds.sub (hH ht.1 x)).enorm
        (Or.inr ENNReal.ofReal_ne_top)
    apply le_of_tendsto hT
    filter_upwards [eventually_ge_atTop M] with m hm
    rw [← heq (u m) (hd m)]
    exact (le_negHolderNorm_of_isDistribution hα ((hd n).sub (hd m)) ht x).trans (hM n hn m hm)
  obtain ⟨n, hn⟩ := (hlim 1 one_pos).exists
  have hfv : negHolderNorm (-κ) v ≠ ⊤ := by
    have ha := negHolderNorm_add_le_of_isDistribution hα (hd n) ((hd n).sub hdv).neg
    have heq : u n + -(u n - v) = v := by abel
    rw [heq, negHolderNorm_neg] at ha
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨hf n, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn⟩) ha
  refine ⟨v, hdv, hfv, ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_⟩
  obtain ⟨δ, _, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hδpos : 0 < δ := ENNReal.ofReal_pos.mp hδ
  exact (hlim δ hδpos).mono fun _ h => h.trans (le_of_lt hδε)

/-- Every element of the little negative Hölder space has finite negative norm. -/
theorem negHolderNorm_ne_top_of_mem_negHolderSpace {α : ℝ} (hα : α < 0)
    {u : TestDual E} (hu : u ∈ negHolderSpace α) : negHolderNorm α u ≠ ⊤ := by
  obtain ⟨hd, f, v, hv, hlim⟩ := hu
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.mp hlim 1 one_pos).exists
  let fn : C(Torus2, E) := ⟨f n,
    torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hv n).1.continuous⟩
  have hrep : IsRepresentedBy (v n) fn := (hv n).2
  have hvfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hrep.negHolderNorm_le hα fn)
  have hdv := isDistribution_of_negHolderNorm_ne_top hvfin
  have h := negHolderNorm_add_le_of_isDistribution hα (hd.sub hdv) hdv
  rw [sub_add_cancel] at h
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.one_ne_top hn, hvfin⟩) h

/-- Norm convergence of distributions preserves membership in the little space,
using one smooth approximant from each sequence member. -/
theorem mem_negHolderSpace_of_tendsto_negHolderNorm {α : ℝ} (hα : α < 0)
    {u : ℕ → TestDual E} {v : TestDual E} (hu : ∀ n, u n ∈ negHolderSpace α)
    (hv : IsDistribution v)
    (hlim : Tendsto (fun n => negHolderNorm α (u n - v)) atTop (𝓝 0)) :
    v ∈ negHolderSpace α := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ENNReal.ofReal (ε n) := by
    exact ENNReal.ofReal_pos.mpr (by dsimp [ε]; positivity)
  have hApprox (n : ℕ) : ∃ (f : Torus2 → E) (w : TestDual E),
      (ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) ∧ IsRepresentedBy w f) ∧
        negHolderNorm α (u n - w) ≤ ENNReal.ofReal (ε n) := by
    obtain ⟨_, f, w, hw, ht⟩ := hu n
    obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.mp ht _ (hε n)).exists
    exact ⟨f m, w m, hw m, hm⟩
  choose f w hw using hApprox
  refine ⟨hv, f, w, fun n => (hw n).1, ?_⟩
  have hd (n : ℕ) : IsDistribution (u n) := (hu n).1
  have hdist (n : ℕ) : IsDistribution (w n) :=
    (hw n).1.2.isDistribution
      (integrable_of_continuous_torus
        (torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hw n).1.1.continuous))
  have hεlim : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto ε atTop (𝓝 0))
  have hSum : Tendsto (fun n => negHolderNorm α (u n - v) + ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    simpa only [zero_add] using hlim.add hεlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ => zero_le) fun n => ?_
  have h := negHolderNorm_add_le_of_isDistribution hα ((hd n).sub hv).neg
    ((hd n).sub (hdist n))
  have heq : -(u n - v) + (u n - w n) = v - w n := by abel
  rw [heq, negHolderNorm_neg] at h
  exact h.trans (add_le_add le_rfl (hw n).2)

/-- Every negative-norm Cauchy sequence in the little Hölder space converges
to an element of the same frozen space. -/
theorem exists_mem_negHolderSpace_limit_of_cauchy {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    (u : ℕ → TestDual E) (hu : ∀ n, u n ∈ negHolderSpace (-κ))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      negHolderNorm (-κ) (u n - u m) ≤ ENNReal.ofReal ε) :
    ∃ v ∈ negHolderSpace (-κ),
      Tendsto (fun n => negHolderNorm (-κ) (u n - v)) atTop (𝓝 0) := by
  have hα := neg_lt_zero.mpr hκ
  obtain ⟨v, hv, _, hlim⟩ := exists_negHolderNorm_limit_of_cauchy hκ hκ₂ u
    (fun n => negHolderNorm_ne_top_of_mem_negHolderSpace hα (hu n)) hc
  exact ⟨v, mem_negHolderSpace_of_tendsto_negHolderNorm hα hu hv hlim, hlim⟩

/-- Every continuous field belongs to the little negative Hölder space,
by positive-time flat heat smoothing and uniform convergence through time zero. -/
theorem IsRepresentedBy.mem_negHolderSpace {α : ℝ} (hα : α < 0)
    (f : C(Torus2, E)) {u : TestDual E} (hu : IsRepresentedBy u f) :
    u ∈ negHolderSpace α := by
  let τ (n : ℕ) : ℝ≥0 := (4 : ℝ≥0)⁻¹ ^ n
  let F (n : ℕ) := flatHeatEvolution (τ n) f
  let U (n : ℕ) := integralTestDual (F n) (integrable_of_continuous_torus (F n).continuous)
  have hRep (n : ℕ) : IsRepresentedBy (U n) (F n) := isRepresentedBy_integralTestDual _ _
  have hτ₀ (n : ℕ) : 0 < τ n := by dsimp [τ]; positivity
  have hSmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (F n ∘ torusProj) := by
    have hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 2 → ℝ => ((τ n : ℝ), x)) :=
      contDiff_const.prodMk contDiff_id
    have hcomp := (contDiffOn_flatHeatEvolution_positive f).comp hp.contDiffOn
      (s := Set.univ) (fun _ _ => ⟨NNReal.coe_pos.mpr (hτ₀ n), Set.mem_univ _⟩)
    simpa only [contDiffOn_univ, Function.comp_def, Real.toNNReal_coe, F] using hcomp
  have hτ : Tendsto τ atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hF : Tendsto F atTop (𝓝 f) := by
    have h := (continuousAt_flatHeatEvolution_zero f).tendsto.comp hτ
    simpa only [F, Function.comp_def, flatHeatEvolution_zero, ContinuousLinearMap.id_apply] using h
  have hlim := tendsto_negHolderNorm_sub_of_isRepresentedBy hα hF hRep hu
  refine ⟨hu.isDistribution (integrable_of_continuous_torus f.continuous),
    fun n => F n, U, fun n => ⟨hSmooth n, hRep n⟩, ?_⟩
  exact hlim.congr fun n => by
    rw [← negHolderNorm_neg α (U n - u), neg_sub]

/-- Limits of distributions in the frozen negative Hölder norm are unique. -/
theorem eq_of_tendsto_negHolderNorm {α : ℝ} (hα : α < 0) {u : ℕ → TestDual E}
    (hu : ∀ n, IsDistribution (u n)) {v w : TestDual E}
    (hv : IsDistribution v) (hw : IsDistribution w)
    (hvlim : Tendsto (fun n => negHolderNorm α (u n - v)) atTop (𝓝 0))
    (hwlim : Tendsto (fun n => negHolderNorm α (u n - w)) atTop (𝓝 0)) : v = w := by
  have hSum : Tendsto (fun n => negHolderNorm α (u n - v) + negHolderNorm α (u n - w))
      atTop (𝓝 0) := by simpa only [zero_add] using hvlim.add hwlim
  have hzero : negHolderNorm α (v - w) ≤ 0 := by
    apply ge_of_tendsto hSum
    apply Eventually.of_forall
    intro n
    have h := negHolderNorm_add_le_of_isDistribution hα ((hu n).sub hv).neg ((hu n).sub hw)
    have heq : -(u n - v) + (u n - w) = v - w := by abel
    simpa only [heq, negHolderNorm_neg] using h
  exact sub_eq_zero.mp ((negHolderNorm_eq_zero_iff hα).mp (le_antisymm hzero bot_le))

end YangMillsGlobal

end
