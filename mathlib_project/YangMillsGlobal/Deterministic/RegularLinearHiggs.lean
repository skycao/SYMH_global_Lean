/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import YangMillsGlobal.Gauge.NegHolderCompleteness
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Regular linear Higgs propagation

Construct the covariant heat evolution of the regular Higgs datum and prove its strong
`L^r` trace for §5 of `Yang-Mills_Global.tex` (L6742, L6815–6816).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

section FlatHeat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem exists_continuous_eLpNorm_sub_tendsto
    {p : ℝ≥0∞} (hp : p ≠ ⊤) {f : Torus2 → E} (hf : MemLp f p volume) :
    ∃ g : ℕ → C(Torus2, E),
      Tendsto (fun n => eLpNorm (f - ⇑(g n)) p volume) atTop (𝓝 0) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : ENNReal.ofReal (ε n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by dsimp [ε]; positivity)).ne'
  choose g hg _ using fun n => hf.exists_boundedContinuous_eLpNorm_sub_le hp (hε n)
  refine ⟨fun n => (g n).toContinuousMap, ?_⟩
  have hLim : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
    (fun _ => zero_le) hg

private theorem heatFlow_sub_represented {t : ℝ} (ht : 0 < t) {u v : TestDual E}
    {f g : Torus2 → E} (hf : Integrable f) (hg : Integrable g)
    (hu : IsRepresentedBy u f) (hv : IsRepresentedBy v g) :
    heatFlow t (u - v) = heatFlow t u - heatFlow t v := by
  funext x
  rw [sub_eq_add_neg u v, heatFlow_add_of_isDistribution (hu.isDistribution hf)
    (hv.isDistribution hg).neg ht, heatFlow_neg, Pi.sub_apply, sub_eq_add_neg]

private theorem exists_norm_heatFlow_le_eLpNorm_rpow :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {r t : ℝ}, 1 ≤ r → 0 < t → t ≤ 1 →
      ∀ {f : Torus2 → E} {u : TestDual E}, MemLp f (ENNReal.ofReal r) volume →
        IsRepresentedBy u f → ∀ x : Torus2,
        ‖heatFlow t u x‖ ≤
          C * t ^ (-(1 / r)) * (eLpNorm f (ENNReal.ofReal r) volume).toReal := by
  obtain ⟨C, hC, hSmooth⟩ := exists_integral_torusHeatKernel_smul_norm_le_rpow
  refine ⟨C, hC, ?_⟩
  intro r t hr ht ht₁ f u hf hu x
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hp : 1 ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  have hNorm :
      (eLpNorm f (ENNReal.ofReal r) volume).toReal = (∫ y, ‖f y‖ ^ r) ^ (1 / r) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr₀)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr₀.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _), one_div]
  rw [hNorm, ← torusHeatKernel_convolution_eq_heatFlow ht (hf.integrable hp) hu x]
  refine ((norm_integral_le_integral_norm _).trans_eq ?_).trans (hSmooth hr ht ht₁ hf x)
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change ‖torusHeatKernel t (x - y) • f y‖ = torusHeatKernel t (x - y) • ‖f y‖
    rw [norm_smul, Real.norm_of_nonneg (torusHeatKernel_pos ht (x - y)).le, smul_eq_mul]

private theorem mem_negHolderSpace_of_represented_memLp {κ r : ℝ}
    (hκ : 0 < κ) (hr : 1 ≤ r) (hκr : 1 / r ≤ κ / 2)
    {f : Torus2 → E} {u : TestDual E} (hf : MemLp f (ENNReal.ofReal r) volume)
    (hu : IsRepresentedBy u f) :
    u ∈ negHolderSpace (-κ) := by
  have hp : 1 ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  have hf₁ := hf.integrable hp
  obtain ⟨g, hg⟩ := exists_continuous_eLpNorm_sub_tendsto ENNReal.ofReal_ne_top hf
  obtain ⟨C, hC, hSmooth⟩ := exists_norm_heatFlow_le_eLpNorm_rpow (E := E)
  let v (n : ℕ) := torusContinuousTestDual (g n)
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  refine mem_negHolderSpace_of_tendsto_negHolderNorm hα
    (u := v) (fun n => torusContinuousTestDual_mem_negHolderSpace hα (g n))
    (hu.isDistribution hf₁) ?_
  have hLimit : Tendsto (fun n => ENNReal.ofReal C *
      eLpNorm (f - ⇑(g n)) (ENNReal.ofReal r) volume) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ENNReal.Tendsto.const_mul hg (Or.inr ENNReal.ofReal_ne_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimit
    (fun _ => zero_le) fun n => ?_
  have hg₁ := integrable_of_continuous_torus (g n).continuous
  have hfg : MemLp (f - ⇑(g n)) (ENNReal.ofReal r) volume :=
    hf.sub ((g n).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hRep := hu.sub (isRepresentedBy_torusContinuousTestDual (g n)) hf₁ hg₁
  rw [← neg_sub u (v n), negHolderNorm_neg, negHolderNorm,
    ite_eq_left ⟨hα, hRep.isDistribution (hf₁.sub hg₁)⟩]
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  rw [neg_neg, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
    ← ENNReal.ofReal_toReal hfg.eLpNorm_ne_top, ← ENNReal.ofReal_mul (zero_le_one.trans hC)]
  apply ENNReal.ofReal_le_ofReal
  have hWeight : t ^ (κ / 2) * (C * t ^ (-(1 / r))) ≤ C := by
    rw [mul_left_comm, ← Real.rpow_add ht.1, ← sub_eq_add_neg]
    exact mul_le_of_le_one_right (zero_le_one.trans hC)
      (Real.rpow_le_one ht.1.le ht.2 (sub_nonneg.mpr hκr))
  calc
    _ ≤ t ^ (κ / 2) * (C * t ^ (-(1 / r)) *
        (eLpNorm (f - ⇑(g n)) (ENNReal.ofReal r) volume).toReal) :=
      mul_le_mul_of_nonneg_left (hSmooth hr ht.1 ht.2 hfg hRep x) (Real.rpow_nonneg ht.1.le _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hWeight ENNReal.toReal_nonneg

private theorem eLpNorm_heatFlow_le_of_represented_memLp {r t : ℝ}
    (hr : 1 ≤ r) (ht : 0 < t) (ht₁ : t ≤ 1)
    {f : Torus2 → E} {u : TestDual E} (hf : MemLp f (ENNReal.ofReal r) volume)
    (hu : IsRepresentedBy u f) :
    eLpNorm (heatFlow t u) (ENNReal.ofReal r) volume ≤
      eLpNorm f (ENNReal.ofReal r) volume := by
  let p := ENNReal.ofReal r
  have hp : 1 ≤ p := by simpa only [p, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  have hf₁ := hf.integrable hp
  obtain ⟨g, hg⟩ := exists_continuous_eLpNorm_sub_tendsto ENNReal.ofReal_ne_top hf
  obtain ⟨C, _, hSmooth⟩ := exists_norm_heatFlow_le_eLpNorm_rpow (E := E)
  let uₙ (n : ℕ) := torusContinuousTestDual (g n)
  have hgc (n : ℕ) : MemLp (g n) p volume :=
    (g n).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRep (n : ℕ) : IsRepresentedBy (uₙ n) (g n) := isRepresentedBy_torusContinuousTestDual _
  have hContinuous {f : Torus2 → E} {v : TestDual E} (hf : Integrable f)
      (hv : IsRepresentedBy v f) : Continuous (heatFlow t v) := by
    rw [← funext (torusHeatKernel_convolution_eq_heatFlow ht hf hv)]
    exact continuous_torusHeatKernel_convolution ht hf
  have hPoint (x : Torus2) :
      Tendsto (fun n => heatFlow t (uₙ n) x) atTop (𝓝 (heatFlow t u x)) := by
    have hLimit : Tendsto (fun n => (eLpNorm (f - ⇑(g n)) p volume).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hg
    apply tendsto_iff_dist_tendsto_zero.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hLimit.const_mul (C * t ^ (-(1 / r))))
      (fun _ => dist_nonneg) fun n => ?_
    have hg₁ := (hgc n).integrable hp
    rw [dist_comm, dist_eq_norm, ← Pi.sub_apply,
      ← heatFlow_sub_represented ht hf₁ hg₁ hu (hRep n)]
    exact hSmooth hr ht ht₁ (hf.sub (hgc n)) (hu.sub (hRep n) hf₁ hg₁) x
  have hContract (n : ℕ) : eLpNorm (heatFlow t (uₙ n)) p volume ≤ eLpNorm (g n) p volume := by
    rw [← funext (torusHeatKernel_convolution_eq_heatFlow ht ((hgc n).integrable hp) (hRep n))]
    let k (y x : Torus2) := torusHeatKernel t (x - y) • ContinuousLinearMap.id ℝ E
    have hk : Continuous (fun z : Torus2 × Torus2 => k z.1 z.2) :=
      ((continuous_torusHeatKernel ht).comp (continuous_snd.sub continuous_fst)).smul
        continuous_const
    have hkle (y x : Torus2) : ‖k y x‖ ≤ torusHeatKernel t (x - y) := by
      rw [show k y x = torusHeatKernel t (x - y) • ContinuousLinearMap.id ℝ E from rfl,
        norm_smul, Real.norm_of_nonneg (torusHeatKernel_pos ht _).le]
      exact mul_le_of_le_one_right (torusHeatKernel_pos ht _).le ContinuousLinearMap.norm_id_le
    simpa only [k, smul_apply, ContinuousLinearMap.id_apply] using
      eLpNorm_integral_le_of_norm_le_torusHeatKernel ht hk hkle (g n) hp
  have hUpper (n : ℕ) : eLpNorm (g n) p volume ≤
      eLpNorm f p volume + eLpNorm (f - ⇑(g n)) p volume := by
    have h := eLpNorm_sub_le (f := f) (g := f - ⇑(g n)) (μ := volume) hp
    simpa only [sub_sub_cancel] using h
  have hUpperLim : Tendsto (fun n => eLpNorm f p volume + eLpNorm (f - ⇑(g n)) p volume)
      atTop (𝓝 (eLpNorm f p volume)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hg
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => (hContinuous ((hgc n).integrable hp) (hRep n)).aestronglyMeasurable)
    _ (hContinuous hf₁ hu).aestronglyMeasurable (.of_forall hPoint)).trans ?_
  exact (liminf_le_liminf (.of_forall fun n => (hContract n).trans (hUpper n))).trans_eq
    hUpperLim.liminf_eq

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem tendsto_eLpNorm_zero_of_uniform_bound {ι : Type*} {l : Filter ι} {p : ℝ≥0∞}
    {f : ι → Torus2 → E} {b : ι → ℝ} (hb : Tendsto b l (𝓝 0))
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) volume ∧ ∀ x, ‖f i x‖ ≤ b i) :
    Tendsto (fun i => eLpNorm (f i) p volume) l (𝓝 0) := by
  let M := (volume (univ : Set Torus2)) ^ p.toReal⁻¹
  have hM : M ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top _ _)
  have hLim : Tendsto (fun i => M * ENNReal.ofReal (b i)) l (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hb
    rw [ENNReal.ofReal_zero] at h
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr hM)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (.of_forall fun _ => zero_le) ?_
  exact hf.mono fun i hi => eLpNorm_le_of_ae_bound hi.1 (.of_forall hi.2)

private theorem tendsto_eLpNorm_heatFlow_sub_continuous (G : C(Torus2, E)) (p : ℝ≥0∞) (T : ℝ) :
    Tendsto (fun t => eLpNorm (heatFlow t (torusContinuousTestDual G) - ⇑G) p volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
  let F (t : ℝ) := flatHeatEvolution (Real.toNNReal t) G
  have hF : Tendsto F (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 G) := by
    have hTime : Tendsto Real.toNNReal (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.toNNReal_zero] using
        (continuous_real_toNNReal.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioc 0 T))
    simpa only [flatHeatEvolution_zero, ContinuousLinearMap.id_apply, Function.comp_def, F] using
      (continuousAt_flatHeatEvolution_zero G).tendsto.comp hTime
  have hb : Tendsto (fun t => ‖F t - G‖) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hF
  have hGF : Tendsto (fun t => eLpNorm (⇑(F t) - ⇑G) p volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) :=
    tendsto_eLpNorm_zero_of_uniform_bound hb (.of_forall fun t =>
      ⟨((F t).continuous.sub G.continuous).aestronglyMeasurable,
        fun x => (F t - G).norm_coe_le_norm x⟩)
  apply hGF.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hFv : ⇑(F t) = heatFlow t (torusContinuousTestDual G) :=
    funext (flatHeatEvolution_eq_heatFlow ht.1 G (isRepresentedBy_torusContinuousTestDual G))
  rw [hFv]

private theorem tendsto_eLpNorm_heatFlow_sub_of_represented_memLp {r T : ℝ}
    (hr : 1 ≤ r) (hT₁ : T ≤ 1) {f : Torus2 → E} {u : TestDual E}
    (hf : MemLp f (ENNReal.ofReal r) volume) (hu : IsRepresentedBy u f) :
    Tendsto (fun t => eLpNorm (heatFlow t u - f) (ENNReal.ofReal r) volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
  let p := ENNReal.ofReal r
  have hp : 1 ≤ p := by simpa only [p, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  have hf₁ := hf.integrable hp
  obtain ⟨g, hg⟩ := exists_continuous_eLpNorm_sub_tendsto ENNReal.ofReal_ne_top hf
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε₃ : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 hg _ hε₃).exists
  let G := g n
  let v := torusContinuousTestDual G
  have hRep : IsRepresentedBy v G := isRepresentedBy_torusContinuousTestDual G
  have hG : MemLp (⇑G) p volume :=
    G.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg₁ := hG.integrable hp
  have hTrace := tendsto_eLpNorm_heatFlow_sub_continuous G p T
  filter_upwards [self_mem_nhdsWithin, ENNReal.tendsto_nhds_zero.1 hTrace _ hε₃] with t ht hSmall
  let A := heatFlow t u - heatFlow t v
  let B := heatFlow t v - ⇑G
  let D := ⇑G - f
  have hComp : eLpNorm A p volume ≤ ε / 3 := by
    change eLpNorm (heatFlow t u - heatFlow t v) p volume ≤ ε / 3
    rw [← heatFlow_sub_represented ht.1 hf₁ hg₁ hu hRep]
    exact (eLpNorm_heatFlow_le_of_represented_memLp hr ht.1 (ht.2.trans hT₁)
      (hf.sub hG) (hu.sub hRep hf₁ hg₁)).trans hn
  have hApprox : eLpNorm D p volume ≤ ε / 3 := by
    change eLpNorm (⇑G - f) p volume ≤ ε / 3
    rwa [eLpNorm_sub_comm]
  have hSum : A + B + D = heatFlow t u - f := by
    dsimp only [A, B, D]
    rw [sub_add_sub_cancel, sub_add_sub_cancel]
  calc
    _ = eLpNorm (A + B + D) p volume := by rw [hSum]
    _ ≤ (eLpNorm A p volume + eLpNorm B p volume) + eLpNorm D p volume :=
      (eLpNorm_add_le (f := A + B) (g := D) (μ := volume) hp).trans
        (add_le_add (eLpNorm_add_le (f := A) (g := B) (μ := volume) hp) le_rfl)
    _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add hComp hSmall) hApprox
    _ = ε := by
      rw [← two_mul, ← add_one_mul, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
        ENNReal.mul_div_cancel three_ne_zero ENNReal.ofNat_ne_top]

end FlatHeat

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem exists_regularHiggs_background_divergence_bound (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    ∃ D : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ D := by
  let Q (i : Fin 2) := ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ (1 + κ / 2)) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ₑ
  have hQ (i : Fin 2) : Q i ≠ ⊤ :=
    ((Finset.single_le_sum (f := Q) (fun _ _ => zero_le) (Finset.mem_univ i)).trans_lt hB.2.2).ne
  refine ⟨(Q 1).toReal + (Q 0).toReal, fun t ht x => ?_⟩
  have hD (i : Fin 2) : t ^ (1 + κ / 2) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ ≤ (Q i).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal (hQ i)).mp ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y =>
      ENNReal.ofReal (t ^ (1 + κ / 2)) *
        ‖covD S.bracket (B t) i (fun z => curvature S (B t) z 0 1) y‖ₑ) x))
  rw [show (2 + κ) / 2 = 1 + κ / 2 by ring]
  refine (mul_le_mul_of_nonneg_left (norm_oneFormVal_le _) (Real.rpow_nonneg ht.1.le _)).trans ?_
  rw [mul_add, covDivCurvature_apply_zero, covDivCurvature_apply_one, norm_neg]
  exact add_le_add (hD 1) (hD 0)

/-- Internal (L6742, L6815–6816). Construct the regular linear field on the full background,
with both its distributional and strong Lʳ traces. -/
theorem exists_regularLinearHiggs_with_covHeatPropagation (S : YMHSetting n 𝔤 V)
    {κ r T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {D₀ : TestDual V} {h₀ : Torus2 → V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hr : 1 ≤ r) (hκr : 1 / r < κ / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1) (hB : IsDeterministicBackground S κ T B₀ B)
    (hh₀ : MemLp h₀ (ENNReal.ofReal r) volume) (hD₀ : IsRepresentedBy D₀ h₀) :
    D₀ ∈ negHolderSpace (-κ) ∧ ∃ Lreg : ℝ → Torus2 → V,
      IsCovHeatPropagation (higgsAct S) κ T B D₀ Lreg ∧
        IsRegularLinearHiggs S r T B h₀ Lreg := by
  have hData := mem_negHolderSpace_of_represented_memLp hκ hr hκr.le hh₀ hD₀
  obtain ⟨⟨Lreg, hL⟩, ⟨K, _, τ, hτ, _, hEst⟩, _⟩ :=
    exists_isCovHeatPropagation_with_estimate_of_roughEvolution S hκ hκ' hT hB.1.2.1
      (exists_regularHiggs_background_divergence_bound S hB) hData
  refine ⟨hData, Lreg, hL, hL.1, hh₀, ?_⟩
  let p := ENNReal.ofReal r
  have hp : 1 ≤ p := by simpa only [p, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  have hh₁ := hh₀.integrable hp
  let b (t : ℝ) := K * (t ^ (1 - 3 * κ / 2) + t ^ (1 / 2 - κ))
  have hPow (a : ℝ) (ha : 0 < a) : Tendsto (fun t : ℝ => t ^ a) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne'] using (Real.continuousAt_rpow_const 0 a (.inr ha.le)).tendsto
  have hb : Tendsto b (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    have h := ((hPow (1 - 3 * κ / 2) (by linarith)).add
      (hPow (1 / 2 - κ) (by linarith))).const_mul K
    simpa only [b, add_zero, mul_zero] using h.mono_left (nhdsWithin_le_nhds (s := Ioc 0 T))
  have hError : Tendsto (fun t => eLpNorm (Lreg t - heatFlow t D₀) p volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_eLpNorm_zero_of_uniform_bound hb
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hτ)]
      with t ht htτ
    have hFlat : Continuous (heatFlow t D₀) := by
      rw [← funext (torusHeatKernel_convolution_eq_heatFlow ht.1 hh₁ hD₀)]
      exact continuous_torusHeatKernel_convolution ht.1 hh₁
    have hCov : Continuous (Lreg t) := torusProj_isOpenQuotientMap.continuous_comp_iff.mp
      (contDiff_torusLift_slice hL.1.1 ht).continuous
    exact ⟨(hCov.sub hFlat).aestronglyMeasurable, hEst Lreg hL t ⟨ht.1, htτ.le⟩⟩
  have hFlat := tendsto_eLpNorm_heatFlow_sub_of_represented_memLp hr hT₁ hh₀ hD₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using hError.add hFlat) (fun _ => zero_le) fun t => ?_
  simpa only [sub_add_sub_cancel] using
    eLpNorm_add_le (f := Lreg t - heatFlow t D₀) (g := heatFlow t D₀ - h₀) (μ := volume) hp

end YangMillsGlobal.Proofs

end
