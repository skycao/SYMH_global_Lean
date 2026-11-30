/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.Reg2Of
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Local.NlNorm
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Local.ModSolNorm
public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm
public import YangMillsGlobal.Frozen.Section8.NoiseCovarianceTensor

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Frozen.Section7.SolDifferentRegularitiesWeights
import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderTwo
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.NonlinearPowerAlgebra
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.TemporalProduct
import YangMillsGlobal.LocalTheory.WeightedSchauderAssembly

/-!
# Stochastic power terms

TeX L9904–9929 and L9968–9987. Weighted Schauder and temporal product estimates
for the Wick cube and the mixed term with one remainder factor, including
differences of the renormalised packet entries.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct

namespace YangMillsGlobal.Proofs

section Temporal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

-- The primitive guard gives integrability on almost every vertical line.
private theorem powerStochastic_ae_zero {T a : ℝ} (hT : 0 < T) (ha : a < 0)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {f : ℝ → Torus2 → E}
    (hzero : timeRegLrENorm T a r f = 0) :
    Function.uncurry f =ᵐ[schauderCylinder T] 0 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  have hguard : AEStronglyMeasurable (Function.uncurry f) (μ.prod volume) ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T) := by
    by_contra h
    dsimp only [μ] at h
    simp only [timeRegLrENorm, ite_eq_left ha, ite_eq_right h, ENNReal.top_ne_zero] at hzero
  let g := hguard.1.mk (Function.uncurry f)
  have hfg : Function.uncurry f =ᵐ[μ.prod volume] g := hguard.1.ae_eq_mk
  have hg : StronglyMeasurable g := hguard.1.stronglyMeasurable_mk
  have hgzero : MeasurableSet {z | g z = 0} := by
    simpa only [preimage, mem_singleton_iff, enorm_eq_zero] using
      hg.enorm (measurableSet_singleton 0)
  let P (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, f s x
  rw [timeRegLrENorm, ite_eq_left ha, ite_eq_left hguard] at hzero
  have hsup : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (P t) r volume) = 0 := by
    change timeHolderLrENorm T (1 + a) r P = 0 at hzero
    exact (add_eq_zero.mp hzero).1
  have hrat : ∀ᵐ x ∂(volume : Measure Torus2),
      ∀ q : ℚ, (q : ℝ) ∈ Icc 0 T → P q x = 0 := by
    refine eventually_countable_forall.2 fun q => ?_
    by_cases hq : (q : ℝ) ∈ Icc 0 T
    · have hle : eLpNorm (P q) r volume ≤ ⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (P t) r volume :=
        le_iSup_of_le (q : ℝ) (le_iSup_of_le hq le_rfl)
      have hnorm := nonpos_iff_eq_zero.mp (hle.trans_eq hsup)
      exact ((eLpNorm_eq_zero_iff (zero_lt_one.trans_le hr).ne').1 hnorm).mono
        fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => (hq h).elim
  have hIcc : (Icc (0 : ℝ) T).Nontrivial :=
    ⟨0, ⟨le_rfl, hT.le⟩, T, ⟨hT.le, le_rfl⟩, hT.ne⟩
  have hdense : closure (Icc (0 : ℝ) T ∩ range Rat.cast) = Icc 0 T :=
    (closure_ordConnected_inter_rat ordConnected_Icc hIcc).trans isClosed_Icc.closure_eq
  have hswap : ∀ᵐ z ∂(volume : Measure Torus2).prod μ, f z.2 z.1 = g (z.2, z.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfg
  refine hfg.trans ((Measure.ae_prod_iff_ae_ae hgzero).2 ?_)
  apply (Measure.ae_ae_comm (p := fun t x => g (t, x) = 0) hgzero).2
  filter_upwards [hguard.2, hrat, Measure.ae_ae_of_ae_prod hswap] with x hxint hxrat hxeq
  have hxinterval : IntervalIntegrable (fun s => f s x) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hxint
  have hleft : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hcont : ContinuousOn (fun t => P t x) (Icc 0 T) := by
    rw [← uIcc_of_le hT.le] at hleft ⊢
    exact intervalIntegral.continuousOn_primitive_interval' hxinterval hleft
  have hclosed : IsClosed {t ∈ Icc (0 : ℝ) T | P t x = 0} :=
    isClosed_Icc.isClosed_eq hcont continuousOn_const
  have hxzero : ∀ t ∈ Icc (0 : ℝ) T, P t x = 0 := by
    intro t ht
    have hsub : Icc (0 : ℝ) T ∩ range Rat.cast ⊆ {v ∈ Icc (0 : ℝ) T | P v x = 0} := by
      rintro _ ⟨hq, q, rfl⟩
      exact ⟨hq, hxrat q hq⟩
    exact (closure_minimal hsub hclosed (hdense.symm ▸ ht)).2
  have hderiv := ae_restrict_of_ae (s := Ioc 0 T) hxinterval.ae_hasDerivAt_integral
  have hne : ∀ᵐ t ∂μ, t ≠ T :=
    ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ T)
  filter_upwards [hderiv, hne, ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 T)
    measurableSet_Ioc, hxeq] with t htderiv htne ht htx
  have hloc : (fun v => P v x) =ᶠ[𝓝 t] fun _ => (0 : E) := by
    filter_upwards [Ioo_mem_nhds ht.1 (lt_of_le_of_ne ht.2 htne)] with v hv
    exact hxzero v (Ioo_subset_Icc_self hv)
  rw [uIcc_of_le hT.le] at htderiv
  have hd := htderiv (Ioc_subset_Icc_self ht) 0 hleft
  exact htx.symm.trans (hd.unique ((hasDerivAt_const t (0 : E)).congr_of_eventuallyEq hloc))

private theorem powerStochastic_timeReg_comp (A : E →L[ℝ] F) {T a : ℝ}
    {r : ℝ≥0∞} {g : ℝ → Torus2 → E} (ha : a < 0) (hg : timeRegLrENorm T a r g < ⊤) :
    timeRegLrENorm T a r (fun t x => A (g t x)) ≤
      ENNReal.ofReal (1 + ‖A‖) * timeRegLrENorm T a r g := by
  classical
  let C := 1 + ‖A‖
  have hC : 0 < C := by dsimp [C]; positivity
  have hA (u : E) : ‖A u‖ ≤ C * ‖u‖ :=
    (A.le_opNorm u).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg u))
  change _ ≤ ENNReal.ofReal C * _
  have hgGuard : AEStronglyMeasurable (Function.uncurry g) (schauderCylinder T) ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => g s x) (Ioc 0 T) := by
    by_contra h
    simp only [timeRegLrENorm, ite_eq_left ha, ite_eq_right h, lt_self_iff_false] at hg
  have hAGuard : AEStronglyMeasurable (Function.uncurry (fun t x => A (g t x)))
      (schauderCylinder T) ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => A (g s x)) (Ioc 0 T) :=
    ⟨A.continuous.comp_aestronglyMeasurable hgGuard.1,
      hgGuard.2.mono fun _ hx => A.integrable_comp hx⟩
  simp only [timeRegLrENorm, ite_eq_left ha, ite_eq_left hgGuard, ite_eq_left hAGuard]
  let G (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, g s x
  let H (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, A (g s x)
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : H t =ᵐ[volume] fun x => A (G t x) := by
    filter_upwards [hgGuard.2] with x hx
    exact A.intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (hx.mono_set (Ioc_subset_Ioc_right ht.2)))
  have hLp (f : Torus2 → E) :
      eLpNorm (fun x => A (f x)) r volume ≤ ENNReal.ofReal C * eLpNorm f r volume := by
    by_cases hf : AEStronglyMeasurable f volume
    · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (A.continuous.comp_aestronglyMeasurable hf)
        (Eventually.of_forall fun x => hA (f x)) r
    · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top (by simp [hC])]
      exact le_top
  change timeHolderLrENorm T (1 + a) r H ≤ ENNReal.ofReal C * timeHolderLrENorm T (1 + a) r G
  simp only [timeHolderLrENorm, mul_add, ENNReal.mul_iSup]
  refine add_le_add (iSup₂_le fun t ht => ?_) (iSup₂_le fun s hs => iSup₂_le fun t ht => ?_)
  · rw [eLpNorm_congr_ae (heq t ht)]
    exact le_iSup₂_of_le t ht (hLp (G t))
  · have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
    have hdiff : H t - H s =ᵐ[volume] fun x => A ((G t - G s) x) := by
      filter_upwards [heq t ht', heq s hs] with x htx hsx
      simp only [Pi.sub_apply, map_sub, htx, hsx]
    rw [eLpNorm_congr_ae hdiff]
    refine le_iSup₂_of_le s hs (le_iSup₂_of_le t ht ?_)
    simpa only [div_eq_mul_inv, mul_assoc] using
      mul_le_mul_left (hLp (G t - G s)) (ENNReal.ofReal ((t - s) ^ (1 + a)))⁻¹

end Temporal

section Reconstruction

variable {𝔤 E F : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}

local notation "d" => fun j : ℕ => (2 : ℝ) ^ j

private theorem powerStochastic_capped_data [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E]
    {ϰ : ℝ} (U : ℕ → ℝ → Torus2 → E) (J : ℕ)
    (hU : modSolNorm act B ϰ T (-kappaOf ϰ) U < ⊤) :
    let cap := (Finset.range (J + 1)).filter fun j => lowDyadicScale T ≤ d j
    let g := fun t x => ∑ j ∈ cap, U j t x
    ContinuousOn (Function.uncurry g) (Ioc 0 T ×ˢ univ) ∧
      ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, ‖g t x‖ ≤ C := by
  classical
  intro cap g
  let X := modSolNorm act B ϰ T (-kappaOf ϰ) U
  have hblock {j : ℕ} (hj : j ∈ cap) :
      modSolBlockNorm act B ϰ T (-kappaOf ϰ) (d j) (U j) ≤ X :=
    (modSolNorm_le_iff ϰ (-kappaOf ϰ) U).1 le_rfl j (Finset.mem_filter.mp hj).2
  constructor
  · apply continuousOn_finsetSum cap
    intro j hj
    have hsol : solBlockNorm act B T (-kappaOf ϰ) 0 (d j) (U j) < ⊤ :=
      (le_self_add.trans (hblock hj)).trans_lt hU
    exact ((isParabolicC10On_of_solBlockNorm_ne_top hsol.ne) [] (by decide)).1
  · refine ⟨∑ j ∈ cap, d j ^ kappaOf ϰ * X.toReal, fun t ht x => ?_⟩
    refine (norm_sum_le cap fun j => U j t x).trans (Finset.sum_le_sum fun j hj => ?_)
    have h := enorm_word_le_modSolBlockNorm (act := act) (B := B) (ϰ := ϰ)
      (α := -kappaOf ϰ) (f := U j) (w := []) (show 0 < d j by positivity) (by decide) ht x
    simp only [spaceTimeDerivativeWord, show parabolicOrder [] = 0 from rfl, Nat.cast_zero,
      add_zero, neg_neg] at h
    have h' := h.trans (mul_le_mul_right (hblock hj) _)
    have hpow : 0 ≤ d j ^ kappaOf ϰ := Real.rpow_nonneg (by positivity) _
    simpa only [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpow] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU.ne) h'

private theorem powerStochastic_bounded_comp [FiniteDimensional ℝ E] {s : Set (ℝ × Torus2)}
    {g : ℝ × Torus2 → E} {P : E → F} (hP : Continuous P)
    (hg : ∃ C : ℝ, ∀ z ∈ s, ‖g z‖ ≤ C) :
    ∃ C : ℝ, ∀ z ∈ s, ‖P (g z)‖ ≤ C := by
  obtain ⟨A, hA⟩ := hg
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) A).exists_bound_of_continuousOn hP.continuousOn
  exact ⟨C, fun z hz => hC _ (by simpa only [Metric.mem_closedBall, dist_zero_right] using hA z hz)⟩

private theorem powerStochastic_capped_difference [FiniteDimensional ℝ 𝔤]
    [FiniteDimensional ℝ E] {ϰ : ℝ} (U U' : ℕ → ℝ → Torus2 → E) (J J' : ℕ)
    (hU : modSolNorm act B ϰ T (-kappaOf ϰ) U < ⊤)
    (hU' : modSolNorm act B ϰ T (-kappaOf ϰ) U' < ⊤)
    (P P' : E → F) (hP : Continuous P) (hP' : Continuous P') :
    let cap (j : ℕ) := (Finset.range (j + 1)).filter fun i => lowDyadicScale T ≤ d i
    let D := fun t x => P (∑ j ∈ cap J, U j t x) - P' (∑ j ∈ cap J', U' j t x)
    ContinuousOn (Function.uncurry D) (Ioc 0 T ×ˢ univ) ∧
      ∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, ‖D t x‖ ≤ M := by
  obtain ⟨hg, M, hM⟩ := powerStochastic_capped_data U J hU
  obtain ⟨hg', M', hM'⟩ := powerStochastic_capped_data U' J' hU'
  let G := fun z : ℝ × Torus2 =>
    (∑ j ∈ (Finset.range (J + 1)).filter (fun j => lowDyadicScale T ≤ d j), U j z.1 z.2,
      ∑ j ∈ (Finset.range (J' + 1)).filter (fun j => lowDyadicScale T ≤ d j), U' j z.1 z.2)
  have hG : ContinuousOn G (Ioc 0 T ×ˢ univ) := hg.prodMk hg'
  have hGbound : ∃ M₀ : ℝ, ∀ z ∈ Ioc 0 T ×ˢ (univ : Set Torus2), ‖G z‖ ≤ M₀ :=
    ⟨max M M', fun z hz => max_le_max (hM z.1 hz.1 z.2) (hM' z.1 hz.1 z.2)⟩
  let Pdiff : E × E → F := fun z => P z.1 - P' z.2
  have hPdiff : Continuous Pdiff := (hP.comp continuous_fst).sub (hP'.comp continuous_snd)
  obtain ⟨M₀, hM₀⟩ := powerStochastic_bounded_comp hPdiff hGbound
  exact ⟨hPdiff.comp_continuousOn hG, M₀, fun t ht x => hM₀ (t, x) ⟨ht, mem_univ _⟩⟩

omit [NormedSpace ℝ E] in
private theorem powerStochastic_integrable {f : ℝ → Torus2 → E} {a C : ℝ}
    (ha : -1 < a) (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ))
    (hb : ∀ t ∈ Ioc 0 T, ∀ x, ‖f t x‖ ≤ C * t ^ a) :
    Integrable (Function.uncurry f) (schauderCylinder T) := by
  have htime : Integrable (fun t : ℝ => C * t ^ a) (volume.restrict (Ioc 0 T)) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (r := a) ha).1.const_mul C)
  refine (htime.comp_fst (volume : Measure Torus2)).mono' ?_ ?_
  · rw [Measure.restrict_prod_eq_prod_univ]
    exact hf.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc)] with z hz
    exact hb z.1 hz z.2

-- The support condition extends each weighted block continuously across the initial face.
private theorem powerStochastic_weighted_continuous
    [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E]
    {α η c : ℝ} (hη : η ≤ 0) (hα : 0 < α) (hc : 0 < c)
    (W : ℕ → ℝ → Torus2 → E) (hW : solNorm act B T α η W < ⊤)
    (hsupport : ∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc 0 T,
      t < c / (d j) ^ 2 → W j t = 0) :
    ContinuousOn (fun z : ℝ × Torus2 => z.1 ^ (-η / 2) •
      ∑' j : {j : ℕ // lowDyadicScale T ≤ d j}, W j z.1 z.2) (Icc 0 T ×ˢ univ) := by
  let J := {j : ℕ // lowDyadicScale T ≤ d j}
  let q (j : J) (z : ℝ × Torus2) := z.1 ^ (-η / 2) • W j z.1 z.2
  let weight (j : J) := d j.1 ^ (-α)
  let Z := solNorm act B T α η W
  have hblock (j : J) : solBlockNorm act B T α η (d j) (W j) ≤ Z :=
    (solNorm_le_iff α η W).1 le_rfl j j.2
  have hweight : Summable weight := by
    have hgeo : (2 : ℝ) ^ (-α) < 1 :=
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hα)).trans_eq
        (Real.rpow_zero _)
    have hsum := summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hgeo
    apply (hsum.comp_injective Subtype.val_injective).congr
    intro j
    change ((2 : ℝ) ^ (-α)) ^ j.1 = ((2 : ℝ) ^ j.1) ^ (-α)
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (j.1 : ℝ) (-α),
      Real.rpow_mul_natCast (by norm_num)]
  have hfactor (j : J) (z : ℝ × Torus2) (hz : z ∈ Icc 0 T ×ˢ univ) :
      ‖q j z‖ ≤ weight j * Z.toReal := by
    rcases hz.1.1.eq_or_lt with hz0 | hz0
    · have hzero := hsupport j j.2 z.1 hz.1 (by rw [← hz0]; positivity)
      simp only [q, hzero, Pi.zero_apply, smul_zero, norm_zero]
      exact mul_nonneg (by dsimp [weight]; positivity) ENNReal.toReal_nonneg
    · have h := enorm_weightedWord_le_solBlockNorm (act := act) (B := B)
        (η := η) (α := α) (f := W j) (w := []) (show 0 < d j by positivity) (by decide)
        ⟨hz0, hz.1.2⟩ z.2
      simp only [schauderWeightedField, spaceTimeDerivativeWord,
        show parabolicOrder [] = 0 from rfl, Nat.cast_zero, add_zero] at h
      have h' := h.trans (mul_le_mul_right (hblock j) _)
      have hpow : 0 ≤ d j.1 ^ (-α) := Real.rpow_nonneg (by positivity) _
      simpa only [q, weight, toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpow] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW.ne) h'
  have hcont (j : J) : ContinuousOn (q j) (Icc 0 T ×ˢ univ) := by
    have hj := ((isParabolicC10On_of_solBlockNorm_ne_top
      ((hblock j).trans_lt hW).ne) [] (by decide)).1
    have hq : ContinuousOn (q j) (Ioc 0 T ×ˢ univ) :=
      (((Real.continuous_rpow_const (by linarith : 0 ≤ -η / 2)).comp
        continuous_fst).continuousOn.smul hj)
    intro z hz
    rcases hz.1.1.eq_or_lt with hz0 | hz0
    · have hN : z.1 < c / (d j) ^ 2 := by rw [← hz0]; positivity
      have heq : q j =ᶠ[𝓝[Icc 0 T ×ˢ (univ : Set Torus2)] z] fun _ => (0 : E) := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt (Iio_mem_nhds hN))] with
          y hy hy'
        change y.1 < c / (d j) ^ 2 at hy'
        simp only [q, hsupport j j.2 y.1 hy.1 hy', Pi.zero_apply, smul_zero]
      have hz' := hsupport j j.2 z.1 hz.1 hN
      exact continuousWithinAt_const.congr_of_eventuallyEq heq (by simp [q, hz'])
    · refine (hq z ⟨⟨hz0, hz.1.2⟩, hz.2⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt (Ioi_mem_nhds hz0))] with
        y hy hy'
      exact ⟨⟨hy', hy.1.2⟩, hy.2⟩
  have h := (tendstoUniformlyOn_tsum (hweight.mul_right Z.toReal) hfactor).continuousOn
    (Frequently.of_forall fun A => continuousOn_finsetSum A fun j _ => hcont j)
  simpa only [q, tsum_const_smul''] using h

end Reconstruction

section Schauder

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

private theorem eventually_powerStochastic_schauder (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ α β η ν e : ℝ, -2 < β → β ≤ 0 → -2 < η → η ≤ 0 → -2 < ν → ν ≤ η →
        0 < 2 + β + η → 1 ≤ rOf ϰ →
        0 ≤ -(α - β + 2 / rOf ϰ) →
        e ≤ -(α - β + 2 / rOf ϰ) / 2 - deltaLossOf ϰ →
        ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {k : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {φ : ℝ → Torus2 → Y},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        (IsCovHeatKernelCurv S S.bracket T B k ∨ IsCovHeatKernel (oneFormAct S.bracket) T B k) →
        Integrable (Function.uncurry φ) (schauderCylinder T) →
        nlNorm (yAct S) B (yKernel k p) χ T α ν φ ≤
          ENNReal.ofReal C * ENNReal.ofReal (T ^ e) *
            timeRegLrENorm T (β / 2) (ENNReal.ofReal (rOf ϰ))
              (fun t x => t ^ (-η / 2) • φ t x) := by
  filter_upwards [Section7Draft.weighted_covariant_schauder_two S] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hSchauder
  intro α β η ν e hβ hβ' hη hη' hν hνη horder hr hb he χ hχ
  let r := ENNReal.ofReal (rOf ϰ)
  let b := -(α - β + 2 / rOf ϰ)
  let δ := deltaLossOf ϰ
  obtain ⟨A, hA⟩ := hSchauder α β η ν hβ hβ' hη hη' hν (hνη.trans hη') r
    (ENNReal.one_le_ofReal.mpr hr) χ hχ
  let D := max A 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨D * (128 : ℝ) ^ (b / 2), by positivity, ?_⟩
  intro T A₀ B p k φ hT hTmax hFlow hLoss hp hk hφ
  let W := timeRegLrENorm T (β / 2) r (fun t x => t ^ (-η / 2) • φ t x)
  apply (nlNorm_le_iff (act := yAct S) (B := B) (yKernel k p) χ α ν φ).mpr
  intro j hj
  let N := (2 : ℝ) ^ j
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨hCurv, hForm⟩ := hA (φ := φ) hT hTmax hFlow hp hj
  have hraw := hk.elim (fun h => (hCurv k h).1 horder hφ) (fun h => (hForm k h).1 horder hφ)
  have hlow : 1 ≤ lowDyadicScale T :=
    (by norm_num : (1 : ℝ) ≤ 2).trans
      (isGreatest_dyadic_lowScale_bounds hT hTmax (isGreatest_lowDyadicScale hT hTmax)).1
  have hmax : ENNReal.ofReal (max (N ^ (ν - η)) (lowDyadicScale T ^ (ν - η))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (max_le
      (Real.rpow_le_one_of_one_le_of_nonpos (hlow.trans hj) (sub_nonpos.mpr hνη))
      (Real.rpow_le_one_of_one_le_of_nonpos hlow (sub_nonpos.mpr hνη)))
  have hraw' : ENNReal.ofReal (N ^ (-α)) * nlBlockNorm (yAct S) B (yKernel k p) χ T α ν N φ ≤
      ENNReal.ofReal D * lossFactor S C₀ ϰ T B * ENNReal.ofReal (N ^ (-β + 2 / rOf ϰ)) * W := by
    rw [show r.toReal = rOf ϰ from ENNReal.toReal_ofReal (zero_le_one.trans hr)] at hraw
    refine hraw.trans ?_
    have hconst : ENNReal.ofReal A ≤ ENNReal.ofReal D :=
      ENNReal.ofReal_le_ofReal (le_max_left _ _)
    conv_rhs => rw [← mul_one (ENNReal.ofReal D * lossFactor S C₀ ϰ T B)]
    exact mul_le_mul_left (mul_le_mul_left
      (mul_le_mul' (mul_le_mul_left hconst _) hmax) _) _
  have hscale : ENNReal.ofReal (N ^ (-b)) * lossFactor S C₀ ϰ T B ≤
      ENNReal.ofReal ((128 : ℝ) ^ (b / 2)) * ENNReal.ofReal (T ^ e) := by
    have hN' := rpow_neg_le_of_isGreatest_lowScale_le hT
      (isGreatest_lowDyadicScale hT hTmax) hb hj
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hN') hLoss).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 128) hT.le, ENNReal.ofReal_mul (by positivity),
      mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hT, ← sub_eq_add_neg]
    exact mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT
        (hTmax.trans (by norm_num)) he)) _
  have hcancel : ENNReal.ofReal (N ^ α) * ENNReal.ofReal (N ^ (-α)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hN, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hcombine : ENNReal.ofReal (N ^ α) * ENNReal.ofReal (N ^ (-β + 2 / rOf ϰ)) =
      ENNReal.ofReal (N ^ (-b)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hN]
    congr 2
    dsimp [b]
    ring
  change nlBlockNorm (yAct S) B (yKernel k p) χ T α ν N φ ≤
    ENNReal.ofReal (D * (128 : ℝ) ^ (b / 2)) * ENNReal.ofReal (T ^ e) * W
  calc
    _ = ENNReal.ofReal (N ^ α) *
        (ENNReal.ofReal (N ^ (-α)) * nlBlockNorm (yAct S) B (yKernel k p) χ T α ν N φ) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ _ := mul_le_mul_right hraw' _
    _ = ENNReal.ofReal D * (ENNReal.ofReal (N ^ (-b)) * lossFactor S C₀ ϰ T B) * W := by
      rw [← hcombine]
      ac_rfl
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hD.le, mul_assoc (ENNReal.ofReal D) (ENNReal.ofReal _)]
      exact mul_le_mul_left (mul_le_mul_right hscale _) _

end Schauder

section NormAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem powerStochastic_root_sub_le {T a p : ℝ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (f g : ℝ → Torus2 → E) :
    timeRegLrENorm T a r (f - g) ^ p ≤
      timeRegLrENorm T a r f ^ p + timeRegLrENorm T a r g ^ p := by
  have hn : timeRegLrENorm T a r (-g) = timeRegLrENorm T a r g := by
    simpa only [neg_one_smul, enorm_neg, enorm_one, one_mul] using
      timeRegLrENorm_smul T a r (-1 : ℝ) g
  refine (ENNReal.rpow_le_rpow ?_ hp).trans (ENNReal.rpow_add_le_add_rpow _ _ hp hp')
  simpa only [sub_eq_add_neg, hn] using timeRegLrENorm_add_le T a hr f (-g)

private theorem powerStochastic_zero_timeReg {T a : ℝ} {r : ℝ≥0∞} :
    timeRegLrENorm T a r (0 : ℝ → Torus2 → E) = 0 := by
  simpa only [zero_smul, enorm_zero, zero_mul] using
    timeRegLrENorm_smul T a r (0 : ℝ) (0 : ℝ → Torus2 → E)

end NormAlgebra

section ZeroForcing

variable {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}

private theorem powerStochastic_nlNorm_zero_ae (K : OperatorKernel E) (χ : ℝ → ℝ)
    (α ν : ℝ) {f : ℝ → Torus2 → E}
    (hf : Function.uncurry f =ᵐ[schauderCylinder T] 0) :
    nlNorm act B K χ T α ν f = 0 := by
  apply nonpos_iff_eq_zero.mp
  apply (nlNorm_le_iff (act := act) (B := B) K χ α ν f).2
  intro j _
  rw [nlBlockNorm_congr_ae_cylinder act B K χ α ν ((2 : ℝ) ^ j)
    (g := 0) hf, nlBlockNorm_zero]

end ZeroForcing

section Remainder

variable {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem powerStochastic_remainder {κ η γ c : ℝ} (hκ : 0 < κ) (hκ' : 4 * κ ≤ 2)
    (hη : -2 < η) (hη' : η ≤ 0) (hγ : 5 * κ ≤ γ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) {T : ℝ}
        {Wd Wr : ℕ → ℝ → Torus2 → E}, 0 < T → T ≤ 1 / 128 →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc 0 T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wd j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc 0 T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wr j t = 0) →
        let Zd := solNorm act B T (5 * κ) η Wd
        let Zr := solNorm act B T γ η Wr
        let f := fun t x => t ^ (-η / 2) •
          ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, (Wd j t x + Wr j t x)
        Zd < ⊤ → Zr < ⊤ →
        ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ) ∧
          timeRegLrENorm T (2 * κ) ⊤ f ≤ ENNReal.ofReal C *
            (Zd + ENNReal.ofReal (T ^ ((γ - 5 * κ) / 2)) * Zr) := by
  obtain ⟨K, hK, hHolder⟩ := timeRegLrENorm_weighted_tsum_le (𝔤 := 𝔤) (E := E)
    (α := 5 * κ) hη hη' (show 0 < 4 * κ by positivity) hκ' (by linarith) hc
  obtain ⟨D, hD⟩ := Section7Draft.sol_different_regularities_weights
    (𝔤 := 𝔤) (E := E) (α₁ := 5 * κ) (α₂ := γ) hη' hη' (by linarith) le_rfl hc
  let M := max 1 D
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K * M, mul_pos hK hM, ?_⟩
  intro act B T Wd Wr hT hTmax hWd hWr Zd Zr f hZd hZr
  let W := Wd + Wr
  let P := ENNReal.ofReal (T ^ ((γ - 5 * κ) / 2))
  have hshift : solNorm act B T (5 * κ) η Wr ≤ ENNReal.ofReal D * P * Zr := by
    apply (solNorm_le_iff _ _ _).2
    intro j hj
    have hb := hD act B T j (Wr j) hT hTmax hj
      (fun t ht => hWr j hj t (Ioc_subset_Icc_self ht))
    rw [show γ + η - (5 * κ + η) = γ - 5 * κ by ring] at hb
    exact hb.trans (mul_le_mul_right
      ((solNorm_le_iff (act := act) (B := B) (T := T) γ η Wr).1 le_rfl j hj) _)
  have hZ : solNorm act B T (5 * κ) η W ≤ ENNReal.ofReal M * (Zd + P * Zr) := by
    refine ((solNorm_add_le (act := act) (B := B) (T := T) (5 * κ) η Wd Wr).trans
      (add_le_add_right hshift Zd)).trans ?_
    have h1 : 1 ≤ ENNReal.ofReal M := ENNReal.one_le_ofReal.mpr (le_max_left _ _)
    have h2 : ENNReal.ofReal D ≤ ENNReal.ofReal M :=
      ENNReal.ofReal_le_ofReal (le_max_right _ _)
    rw [mul_add, ← mul_assoc]
    exact add_le_add ((one_mul Zd).symm.le.trans (mul_le_mul_left h1 _))
      (mul_le_mul_left (mul_le_mul_left h2 _) _)
  have hW : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc 0 T,
      t < c / ((2 : ℝ) ^ j) ^ 2 → W j t = 0 := by
    intro j hj t ht ht'
    change Wd j t + Wr j t = 0
    rw [hWd j hj t ht ht', hWr j hj t ht ht', add_zero]
  have hfin := hZ.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨hZd, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZr⟩))
  refine ⟨powerStochastic_weighted_continuous hη' (by positivity) hc W hfin hW, ?_⟩
  have h := hHolder act B T W hT hTmax hW
  rw [show 4 * κ / 2 = 2 * κ by ring] at h
  rw [ENNReal.ofReal_mul hK.le, mul_assoc]
  exact h.trans (mul_le_mul_right hZ _)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem powerStochastic_tsum_zero
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T α β η : ℝ}
    {Wd Wr : ℕ → ℝ → Torus2 → E} (hd : solNorm act B T α η Wd = 0)
    (hr : solNorm act B T β η Wr = 0) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    (∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, (Wd j t x + Wr j t x)) = 0 := by
  have h (j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}) :
      Wd j t x + Wr j t x = 0 := by
    rw [eq_zero_of_solNorm_eq_zero hd j.2 t ht, eq_zero_of_solNorm_eq_zero hr j.2 t ht]
    simp only [Pi.zero_apply, add_zero]
  simp only [h, tsum_zero]

end Remainder

section WickContinuity

variable {X E F : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem powerStochastic_tmul_continuous {f : X → E} {g : X → F}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x ⊗ₜ[ℝ] g x) :=
  TensorProduct.continuous_tmul.comp (hf.prodMk hg)

private theorem powerStochastic_wick_continuous {ι : Type*} [Fintype ι] (e : ι → E) (σ : ℝ) :
    Continuous (fun u : E => (u ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] u -
      σ • ∑ a, ((e a ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] u + (e a ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] e a +
        (u ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] e a)) := by
  let tensorCubicNormedSpace : NormedSpace ℝ ((E ⊗[ℝ] E) ⊗[ℝ] E) :=
    (TensorProduct.instInnerProductSpace (𝕜 := ℝ)).toNormedSpace
  have hcube : Continuous (fun u : E => (u ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] u) :=
    powerStochastic_tmul_continuous (powerStochastic_tmul_continuous continuous_id continuous_id)
      continuous_id
  refine hcube.sub ((continuous_finsetSum _ fun a _ => ?_).const_smul σ)
  exact ((powerStochastic_tmul_continuous continuous_const continuous_id).add
    (powerStochastic_tmul_continuous
      (powerStochastic_tmul_continuous continuous_const continuous_id) continuous_const)).add
    (powerStochastic_tmul_continuous
      (powerStochastic_tmul_continuous continuous_id continuous_const) continuous_const)

end WickContinuity

section Forcing

variable {𝔤 E F G : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem powerStochastic_cubic {act : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (K : OperatorKernel F) (χ : ℝ → ℝ)
    {T a α ν q C : ℝ} {r Δ Z : ℝ≥0∞} {D : ℝ → Torus2 → E}
    (hT : 0 < T) (ha : a < 0) (hr : 1 ≤ r) (hC : 0 < C) (A : E →L[ℝ] F)
    (hroot : Δ ≤ Z) (hnorm : timeRegLrENorm T a r D = Δ ^ 3)
    (hData : Z < ⊤ → ContinuousOn (Function.uncurry D) (Ioc 0 T ×ˢ univ) ∧
      ∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, ‖D t x‖ ≤ M)
    (hSch : let f := fun t x => A (D t x)
      Integrable (Function.uncurry f) (schauderCylinder T) →
        nlNorm act B K χ T α ν f ≤
          ENNReal.ofReal C * ENNReal.ofReal (T ^ q) * timeRegLrENorm T a r f) :
    nlNorm act B K χ T α ν (fun t x => A (D t x)) ≤
      ENNReal.ofReal (C * (1 + ‖A‖)) * ENNReal.ofReal (T ^ q) * Δ * Z ^ 2 := by
  let f := fun t x => A (D t x)
  by_cases hΔ : Δ = 0
  · have hz := powerStochastic_ae_zero hT ha hr (hnorm.trans (by simp [hΔ]))
    have hf : Function.uncurry f =ᵐ[schauderCylinder T] 0 := by
      filter_upwards [hz] with z hz'
      change D z.1 z.2 = 0 at hz'
      simp only [Function.uncurry, f, hz', map_zero, Pi.zero_apply]
    rw [powerStochastic_nlNorm_zero_ae K χ α ν hf]
    exact zero_le
  by_cases hZ : Z = ⊤
  · have hconst : ENNReal.ofReal (C * (1 + ‖A‖)) * ENNReal.ofReal (T ^ q) ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
    rw [hZ, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.mul_top (mul_ne_zero hconst hΔ)]
    exact le_top
  have hZfin : Z < ⊤ := lt_top_iff_ne_top.mpr hZ
  obtain ⟨hD, M, hM⟩ := hData hZfin
  have hDInt : Integrable (Function.uncurry D) (schauderCylinder T) :=
    powerStochastic_integrable (a := 0) (C := M) (by norm_num) hD
      (fun t ht x => by simpa only [Real.rpow_zero, mul_one] using hM t ht x)
  have hfInt : Integrable (Function.uncurry f) (schauderCylinder T) := A.integrable_comp hDInt
  have hfin : timeRegLrENorm T a r D < ⊤ := by
    rw [hnorm]
    exact ENNReal.pow_lt_top (hroot.trans_lt hZfin)
  have hcomp := powerStochastic_timeReg_comp A ha hfin
  have hpower : timeRegLrENorm T a r D ≤ Δ * Z ^ 2 := by
    rw [hnorm, show Δ ^ (3 : ℕ) = Δ * Δ ^ (2 : ℕ) from pow_succ' Δ 2]
    exact mul_le_mul_right (pow_le_pow_left' hroot 2) _
  calc
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (T ^ q) *
        (ENNReal.ofReal (1 + ‖A‖) * (Δ * Z ^ 2)) :=
      (hSch hfInt).trans (mul_le_mul_right (hcomp.trans (mul_le_mul_right hpower _)) _)
    _ = _ := by
      rw [ENNReal.ofReal_mul hC.le]
      ac_rfl

omit [CompleteSpace E] [CompleteSpace F] in
private theorem powerStochastic_mixed_integrable (Q : E →L[ℝ] F →L[ℝ] G)
    {T η M : ℝ} (hη : -2 < η) {f : ℝ → Torus2 → E} {D : ℝ → Torus2 → F}
    {φ : ℝ → Torus2 → G}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ))
    (hD : ContinuousOn (Function.uncurry D) (Ioc 0 T ×ˢ univ))
    (hM : ∀ t ∈ Ioc 0 T, ∀ x, ‖D t x‖ ≤ M)
    (hL : ∀ t x, Q (f t x) (D t x) = t ^ (-η / 2) • φ t x) :
    Integrable (Function.uncurry φ) (schauderCylinder T) := by
  let L := fun t x => Q (f t x) (D t x)
  have hundo {t : ℝ} (ht : 0 < t) (x : Torus2) : t ^ (η / 2) • L t x = φ t x := by
    dsimp only [L]
    rw [hL, smul_smul, ← Real.rpow_add ht, show η / 2 + -η / 2 = 0 by ring,
      Real.rpow_zero, one_smul]
  have hLc : ContinuousOn (Function.uncurry L) (Ioc 0 T ×ˢ univ) :=
    (Q.continuous.comp_continuousOn (hf.mono (prod_mono Ioc_subset_Icc_self Subset.rfl))).clm_apply
      hD
  have hweight : ContinuousOn (fun z : ℝ × Torus2 => z.1 ^ (η / 2)) (Ioc 0 T ×ˢ univ) :=
    continuousOn_of_forall_continuousAt fun z hz =>
      (Real.continuousAt_rpow_const _ _ (Or.inl hz.1.1.ne')).comp continuous_fst.continuousAt
  have hφ : ContinuousOn (Function.uncurry φ) (Ioc 0 T ×ˢ univ) :=
    (hweight.smul hLc).congr fun z hz => (hundo hz.1.1 z.2).symm
  have hc : IsCompact (Icc (0 : ℝ) T ×ˢ (univ : Set Torus2)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨N, hN⟩ := hc.exists_bound_of_continuousOn hf
  refine powerStochastic_integrable (a := η / 2) (C := ‖Q‖ * N * M) (by linarith) hφ ?_
  intro t ht x
  rw [← hundo ht.1 x, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), mul_comm]
  refine mul_le_mul_of_nonneg_right ((Q.le_opNorm₂ _ _).trans ?_)
    (Real.rpow_nonneg ht.1.le _)
  have hx := hN (t, x) ⟨Ioc_subset_Icc_self ht, mem_univ _⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left hx (ContinuousLinearMap.opNorm_nonneg Q))
    (hM t ht x) (norm_nonneg _) (mul_nonneg (ContinuousLinearMap.opNorm_nonneg Q)
      ((norm_nonneg _).trans hx))

end Forcing

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

private theorem powerStochastic_tensor_maps (T3 : (Y ⊗[ℝ] Y) ⊗[ℝ] Y →ₗ[ℝ] Y) :
    ∃ A : (Y ⊗[ℝ] Y) ⊗[ℝ] Y →L[ℝ] Y, (∀ z, A z = T3 z) ∧
    ∃ Q : Y →L[ℝ] (Y ⊗[ℝ] Y) →L[ℝ] Y, ∀ u z,
      Q u z = T3 (z ⊗ₜ[ℝ] u) + T3 (TensorProduct.rightComm ℝ Y Y Y (z ⊗ₜ[ℝ] u)) +
        T3 ((TensorProduct.assoc ℝ Y Y Y).symm
          (TensorProduct.comm ℝ (Y ⊗[ℝ] Y) Y (z ⊗ₜ[ℝ] u))) := by
  let tensorSquareNormedSpace : NormedSpace ℝ (Y ⊗[ℝ] Y) :=
    (TensorProduct.instInnerProductSpace (𝕜 := ℝ)).toNormedSpace
  let tensorCubicNormedSpace : NormedSpace ℝ ((Y ⊗[ℝ] Y) ⊗[ℝ] Y) :=
    (TensorProduct.instInnerProductSpace (𝕜 := ℝ)).toNormedSpace
  let A := T3.toContinuousLinearMap
  let Asym : (Y ⊗[ℝ] Y) ⊗[ℝ] Y →ₗ[ℝ] Y :=
    T3 + T3.comp (TensorProduct.rightComm ℝ Y Y Y).toLinearMap +
      (T3.comp ((TensorProduct.assoc ℝ Y Y Y).symm.toLinearMap.comp
        (TensorProduct.comm ℝ (Y ⊗[ℝ] Y) Y).toLinearMap))
  let M : Y →ₗ[ℝ] (Y ⊗[ℝ] Y) →ₗ[ℝ] Y :=
    (LinearMap.llcomp ℝ (Y ⊗[ℝ] Y) ((Y ⊗[ℝ] Y) ⊗[ℝ] Y) Y Asym).comp
      (TensorProduct.mk ℝ (Y ⊗[ℝ] Y) Y).flip
  let Q := M.toContinuousBilinearMap
  exact ⟨A, fun _ => rfl, Q, fun _ _ => rfl⟩

private theorem powerStochastic_estimates (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ T3 : (Y ⊗[ℝ] Y) ⊗[ℝ] Y →ₗ[ℝ] Y, ∀ χ ∈ dyadicCutoffClass, ∀ c : ℝ, 0 < c →
        ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {k : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {Wd Wr : ℕ → ℝ → Torus2 → Y} (D₂ : ℝ → Torus2 → Y ⊗[ℝ] Y)
          (D₃ : ℝ → Torus2 → (Y ⊗[ℝ] Y) ⊗[ℝ] Y) (Z : ℝ≥0∞),
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        (IsCovHeatKernelCurv S S.bracket T B k ∨ IsCovHeatKernel (oneFormAct S.bracket) T B k) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wd j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wr j t = 0) →
          let κ := kappaOf ϰ
          let r := ENNReal.ofReal (rOf ϰ)
          let Δ₂ := timeRegLrENorm T (-κ) r D₂ ^ (1 / 2 : ℝ)
          let Δ₃ := timeRegLrENorm T (-3 * κ / 2) r D₃ ^ (1 / 3 : ℝ)
          let w : ℝ → Torus2 → Y := fun t x =>
            ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, (Wd j t x + Wr j t x)
          let sym : (Y ⊗[ℝ] Y) ⊗[ℝ] Y → Y := fun z =>
            T3 z + T3 (TensorProduct.rightComm ℝ Y Y Y z) +
              T3 ((TensorProduct.assoc ℝ Y Y Y).symm (TensorProduct.comm ℝ (Y ⊗[ℝ] Y) Y z))
          let Wn := solNorm (yAct S) B T (5 * κ) (-lambdaOf ϰ) Wd +
            ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
              solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr
          Δ₂ ≤ Z → Δ₃ ≤ Z →
          (Z < ⊤ →
            (ContinuousOn (Function.uncurry D₂) (Ioc 0 T ×ˢ univ) ∧
              ∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, ‖D₂ t x‖ ≤ M) ∧
            (ContinuousOn (Function.uncurry D₃) (Ioc 0 T ×ˢ univ) ∧
              ∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, ‖D₃ t x‖ ≤ M)) →
          nlNorm (yAct S) B (yKernel k p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun t x => T3 (D₃ t x)) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) * Δ₃ *
              Z ^ 2 ∧
          nlNorm (yAct S) B (yKernel k p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun t x => sym (D₂ t x ⊗ₜ[ℝ] w t x)) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) * Δ₂ *
              Z * Wn := by
  filter_upwards [eventually_powerStochastic_schauder S] with C₀ hSchauder
  filter_upwards [hSchauder, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    with ϰ hSch hϰ
  let κ := kappaOf ϰ
  let ν := -lambdaOf ϰ
  let α := -1 + reg2Of ϰ
  let γ := 1 - reg1Of ϰ
  let q := (1 - lambda1Of ϰ) / 2
  let s := (γ - 5 * κ) / 2
  let q₂ := q + (reg1Of ϰ + 5 * κ) / 2
  let r := ENNReal.ofReal (rOf ϰ)
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hpow {m : ℕ} (hm : 6 ≤ m) : ϰ ^ m ≤ ϰ ^ (2 : ℕ) / 16 := calc
    ϰ ^ m ≤ ϰ ^ (6 : ℕ) := pow_le_pow_of_le_one hϰ.1.le hϰ₁ hm
    _ = ϰ ^ 2 * ϰ ^ 4 := by ring
    _ ≤ ϰ ^ 2 * (1 / 2 : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hϰ.1.le hϰ.2.le _) (by positivity)
    _ = _ := by ring
  have h₂ : ϰ ^ (2 : ℕ) ≤ 1 := pow_le_one₀ hϰ.1.le hϰ₁
  have h₃₂ := hpow (show 6 ≤ 32 by decide)
  have h₆₄ := hpow (show 6 ≤ 64 by decide)
  have h₁₂₈ := hpow (show 6 ≤ 128 by decide)
  have h₂₅₆ := hpow (show 6 ≤ 256 by decide)
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκsmall : κ ≤ 1 / 16 := by dsimp [κ, kappaOf]; linarith
  have hγ : 5 * κ ≤ γ := by dsimp [κ, γ, kappaOf, reg1Of]; linarith
  have hν : -2 < ν := by
    have h := pow_le_one₀ hϰ.1.le hϰ₁ (n := 4)
    dsimp [ν, lambdaOf]
    linarith
  have hν' : ν ≤ 0 := neg_nonpos.mpr (pow_nonneg hϰ.1.le _)
  have hr := one_le_rOf hϰ.1 hϰ₁
  have hr' : 1 ≤ r := ENNReal.one_le_ofReal.mpr hr
  have hRecip : 2 / rOf ϰ = 2 * ϰ ^ (128 : ℕ) := by
    rw [rOf, zpow_neg, div_inv_eq_mul]
    rfl
  have hq : 0 ≤ q := by dsimp [q, lambda1Of]; linarith
  have hs₂ : q₂ ≤ -(α - (-2 * κ) + 2 / rOf ϰ) / 2 - deltaLossOf ϰ := by
    dsimp [q₂, q, α, κ, reg1Of, reg2Of, kappaOf, deltaLossOf, lambda1Of]
    rw [hRecip]
    linarith only [h₃₂, h₆₄, h₁₂₈, h₂₅₆, sq_nonneg ϰ]
  have hs₃ : q ≤ -(α - (-3 * κ) + 2 / rOf ϰ) / 2 - deltaLossOf ϰ := by
    dsimp [q, α, κ, reg2Of, kappaOf, deltaLossOf, lambda1Of]
    rw [hRecip]
    linarith only [h₃₂, h₆₄, h₁₂₈, h₂₅₆, sq_nonneg ϰ]
  have hδ : 0 ≤ deltaLossOf ϰ := pow_nonneg hϰ.1.le _
  have hq₂ : q ≤ q₂ := by
    have h : 0 ≤ reg1Of ϰ := pow_nonneg hϰ.1.le _
    dsimp only [q₂]
    linarith
  have hνsmall : -1 ≤ ν := neg_le_neg (pow_le_one₀ hϰ.1.le hϰ₁)
  intro T3 χ hχ c hc
  let tensorSquareNormedSpace : NormedSpace ℝ (Y ⊗[ℝ] Y) :=
    (TensorProduct.instInnerProductSpace (𝕜 := ℝ)).toNormedSpace
  let tensorCubicNormedSpace : NormedSpace ℝ ((Y ⊗[ℝ] Y) ⊗[ℝ] Y) :=
    (TensorProduct.instInnerProductSpace (𝕜 := ℝ)).toNormedSpace
  obtain ⟨A, hAeval, Q, hQeval⟩ := powerStochastic_tensor_maps T3
  obtain ⟨Cprod, hCprod, hprod⟩ := exists_timeRegLrENorm_bilinear_le_of_bounded Q
    (a := -κ) (b := 2 * κ) (by linarith) (by linarith) (by positivity)
    (by linarith) (by linarith) hr'
  obtain ⟨Cw, hCw, hwbound⟩ := powerStochastic_remainder (𝔤 := 𝔤) (E := Y)
    hκ (by linarith) hν hν' hγ hc
  obtain ⟨C₃, hC₃, hSch₃⟩ := hSch α (-3 * κ) 0 ν q (by linarith) (by linarith)
    (by norm_num) le_rfl hν hν' (by linarith) hr (by linarith) hs₃ χ hχ
  obtain ⟨C₂, hC₂, hSch₂⟩ := hSch α (-2 * κ) ν ν q₂ (by linarith) (by linarith)
    hν hν' hν le_rfl (by linarith) hr (by linarith) hs₂ χ hχ
  let K₃ := C₃ * (1 + ‖A‖)
  let K₂ := C₂ * (Cprod * Cw)
  let C := max K₃ K₂
  have hK₃ : 0 < K₃ := by dsimp [K₃]; positivity
  have hK₂ : 0 < K₂ := by dsimp [K₂]; positivity
  have hC : 0 < C := hK₃.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro T A₀ B p k Wd Wr D₂ D₃ Z hT hTmax hFlow hLoss hp hk hWd hWr
    κ' r' Δ₂ Δ₃ w sym Wn hroot₂ hroot₃ hData
  let Zd := solNorm (yAct S) B T (5 * κ) ν Wd
  let Zr := solNorm (yAct S) B T γ ν Wr
  let P := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  let H := ENNReal.ofReal C * ENNReal.ofReal (T ^ q)
  let F₃ : ℝ → Torus2 → Y := fun t x => A (D₃ t x)
  let F₂ : ℝ → Torus2 → Y := fun t x => Q (w t x) (D₂ t x)
  let K := yKernel k p
  have hF₂ : (fun t x => sym (D₂ t x ⊗ₜ[ℝ] w t x)) = F₂ := by
    funext t x
    exact (hQeval (w t x) (D₂ t x)).symm
  have hF₃ : (fun t x => T3 (D₃ t x)) = F₃ := by
    funext t x
    exact (hAeval (D₃ t x)).symm
  rw [hF₂, hF₃]
  change nlNorm (yAct S) B K χ T α ν F₃ ≤ H * Δ₃ * Z ^ 2 ∧
    nlNorm (yAct S) B K χ T α ν F₂ ≤ H * Δ₂ * Z * Wn
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  have hH : H ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr hC).ne'
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  have hP : P ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  have hnorm₂ : timeRegLrENorm T (-κ) r D₂ = Δ₂ ^ 2 := by
    symm
    change (timeRegLrENorm T (-κ) r D₂ ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = _
    rw [one_div]
    exact ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) _
  have hnorm₃ : timeRegLrENorm T (-3 * κ / 2) r D₃ = Δ₃ ^ 3 := by
    symm
    change (timeRegLrENorm T (-3 * κ / 2) r D₃ ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = _
    rw [one_div]
    exact ENNReal.rpow_inv_natCast_pow (n := 3) (by decide) _
  constructor
  · have hSchF (hFInt : Integrable (Function.uncurry F₃) (schauderCylinder T)) :
        nlNorm (yAct S) B K χ T α ν F₃ ≤
          ENNReal.ofReal C₃ * ENNReal.ofReal (T ^ q) * timeRegLrENorm T (-3 * κ / 2) r F₃ := by
      have h := hSch₃ hT hTmax hFlow hLoss hp hk hFInt
      simpa only [neg_zero, zero_div, Real.rpow_zero, one_smul] using h
    exact (powerStochastic_cubic K χ hT (by linarith) hr' hC₃ A hroot₃ hnorm₃
      (fun h => (hData h).2) hSchF).trans
        (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
          (ENNReal.ofReal_le_ofReal (le_max_left K₃ K₂)) _) _) _)
  · by_cases hΔ : Δ₂ = 0
    · have hzero := powerStochastic_ae_zero hT (a := -κ) (by linarith) hr'
        (hnorm₂.trans (by simp [hΔ]))
      have hF : Function.uncurry F₂ =ᵐ[schauderCylinder T] 0 := by
        filter_upwards [hzero] with z hz
        change D₂ z.1 z.2 = 0 at hz
        simp only [Function.uncurry, F₂, hz, map_zero, Pi.zero_apply]
      rw [powerStochastic_nlNorm_zero_ae K χ α ν hF]
      exact zero_le
    by_cases hW : Wn = 0
    · have hW' : Zd + P * Zr = 0 := hW
      obtain ⟨hd, hr₀⟩ := add_eq_zero.mp hW'
      have hzr := (mul_eq_zero.mp hr₀).resolve_left hP
      have hF : Function.uncurry F₂ =ᵐ[schauderCylinder T] 0 := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc)] with z hz
        have hz' : w z.1 z.2 = 0 := powerStochastic_tsum_zero hd hzr hz z.2
        simp only [Function.uncurry, F₂, hz', map_zero, zero_apply,
          Pi.zero_apply]
      rw [powerStochastic_nlNorm_zero_ae K χ α ν hF]
      exact zero_le
    by_cases hZ : Z = ⊤
    · rw [hZ, ENNReal.mul_top (mul_ne_zero hH hΔ), ENNReal.top_mul hW]
      exact le_top
    by_cases hWtop : Wn = ⊤
    · rw [hWtop, ENNReal.mul_top (mul_ne_zero (mul_ne_zero hH hΔ)
        (ne_of_gt ((pos_iff_ne_zero.mpr hΔ : 0 < Δ₂).trans_le hroot₂)))]
      exact le_top
    have hZfin : Z < ⊤ := lt_top_iff_ne_top.mpr hZ
    have hWtop' : Zd + P * Zr ≠ ⊤ := hWtop
    obtain ⟨hZd, hZr'⟩ := ENNReal.add_ne_top.mp hWtop'
    have hZdFin : Zd < ⊤ := lt_top_iff_ne_top.mpr hZd
    have hZr : Zr < ⊤ := lt_top_iff_ne_top.mpr fun h => hZr' (by rw [h, ENNReal.mul_top hP])
    let f : ℝ → Torus2 → Y := fun t x => t ^ (-ν / 2) • w t x
    let L := fun t x => Q (f t x) (D₂ t x)
    let R := Zd + ENNReal.ofReal (T ^ s) * Zr
    obtain ⟨hf, hfbound⟩ := hwbound (yAct S) B hT hTmax hWd hWr hZdFin hZr
    change ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ) at hf
    change timeRegLrENorm T (2 * κ) ⊤ f ≤ ENNReal.ofReal Cw * R at hfbound
    have hfFin := hfbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hZdFin, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZr⟩))
    obtain ⟨hD₂, M, hM⟩ := (hData hZfin).1
    have hDfin : timeRegLrENorm T (-κ) r D₂ < ⊤ := by
      rw [hnorm₂]
      exact ENNReal.pow_lt_top (hroot₂.trans_lt hZfin)
    have hmix := hprod hT hT₁ hf hD₂ ⟨M, hM⟩ hDfin hfFin
    have hL (t : ℝ) (x : Torus2) : L t x = t ^ (-ν / 2) • F₂ t x := by
      change Q (t ^ (-ν / 2) • w t x) (D₂ t x) = t ^ (-ν / 2) • Q (w t x) (D₂ t x)
      rw [map_smul, smul_apply]
    have hFInt : Integrable (Function.uncurry F₂) (schauderCylinder T) :=
      powerStochastic_mixed_integrable Q (by linarith) hf hD₂ hM hL
    have hA := hSch₂ hT hTmax hFlow hLoss hp hk hFInt
    rw [show -2 * κ / 2 = -κ by ring] at hA
    simp only [← hL] at hA
    have hpower : timeRegLrENorm T (-κ) r D₂ ≤ Δ₂ * Z := by
      rw [hnorm₂, pow_two]
      exact mul_le_mul_right hroot₂ _
    have hscale : ENNReal.ofReal (T ^ q₂) * R ≤ ENNReal.ofReal (T ^ q) * Wn := by
      change ENNReal.ofReal (T ^ q₂) * (Zd + ENNReal.ofReal (T ^ s) * Zr) ≤
        ENNReal.ofReal (T ^ q) * (Zd + P * Zr)
      rw [mul_add, mul_add, ← mul_assoc _ _ Zr, ← mul_assoc _ P Zr]
      apply add_le_add
      · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_exponent_ge hT hT₁ hq₂)) _
      · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le q₂),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le q), ← Real.rpow_add hT,
          ← Real.rpow_add hT, show q₂ + s = q + 1 / 2 by dsimp [q₂, s, γ]; ring]
    calc
      _ ≤ ENNReal.ofReal C₂ * ENNReal.ofReal (T ^ q₂) *
          (ENNReal.ofReal Cprod * (ENNReal.ofReal Cw * R) * (Δ₂ * Z)) :=
        hA.trans (mul_le_mul_right (hmix.trans (mul_le_mul'
          (mul_le_mul_right hfbound _) hpower)) _)
      _ = ENNReal.ofReal K₂ * (ENNReal.ofReal (T ^ q₂) * R) * (Δ₂ * Z) := by
        rw [ENNReal.ofReal_mul hC₂.le, ENNReal.ofReal_mul hCprod.le]
        ac_rfl
      _ ≤ ENNReal.ofReal K₂ * (ENNReal.ofReal (T ^ q) * Wn) * (Δ₂ * Z) :=
        mul_le_mul_left (mul_le_mul_right hscale _) _
      _ = ENNReal.ofReal K₂ * ENNReal.ofReal (T ^ q) * Δ₂ * Z * Wn := by ac_rfl
      _ ≤ _ := by
        have hc₂ : ENNReal.ofReal K₂ ≤ ENNReal.ofReal C :=
          ENNReal.ofReal_le_ofReal (le_max_right K₃ K₂)
        exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hc₂ _) _) _) _

/-- Internal (two-packet P7b; `local:eq-power-type-p2`–`-p5` L9969–9978, L9988–10025, the
data-difference reading of L10610 by the 2026-11-24 decision). `Δ₂`, `Δ₃` are the `powerTwo`,
`powerThree` entries of the data distance; `Ξ`, `Ξ'` the three-entry sizes of the two packets. -/
theorem nlPowerStochastic_diff_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ T3 : (Y ⊗[ℝ] Y) ⊗[ℝ] Y →ₗ[ℝ] Y, ∀ χ ∈ dyadicCutoffClass, ∀ c : ℝ, 0 < c →
        ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {k : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U U' Wd Wr : ℕ → ℝ → Torus2 → Y} (σ σ' : ℝ) (J J' : ℕ),
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        (IsCovHeatKernelCurv S S.bracket T B k ∨ IsCovHeatKernel (oneFormAct S.bracket) T B k) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wd j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wr j t = 0) →
          let κ := kappaOf ϰ
          let r := ENNReal.ofReal (rOf ϰ)
          let e := stdOrthonormalBasis ℝ Y
          let cap : ℕ → Finset ℕ := fun J =>
            (Finset.range (J + 1)).filter fun j => lowDyadicScale T ≤ (2 : ℝ) ^ j
          let pow2 : ℝ → Y → Y ⊗[ℝ] Y := fun σ u => u ⊗ₜ[ℝ] u - σ • noiseCovarianceTensor 𝔤 V
          let wick3 : ℝ → Y → (Y ⊗[ℝ] Y) ⊗[ℝ] Y := fun σ u =>
            (u ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] u -
              σ • ∑ a, ((e a ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] u + (e a ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] e a +
                (u ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] e a)
          let g : ℝ → Torus2 → Y := fun t x => ∑ j ∈ cap J, U j t x
          let g' : ℝ → Torus2 → Y := fun t x => ∑ j ∈ cap J', U' j t x
          let P₂ : ℝ → Torus2 → Y ⊗[ℝ] Y := fun t x => pow2 σ (g t x)
          let P₂' : ℝ → Torus2 → Y ⊗[ℝ] Y := fun t x => pow2 σ' (g' t x)
          let P₃ : ℝ → Torus2 → (Y ⊗[ℝ] Y) ⊗[ℝ] Y := fun t x => wick3 σ (g t x)
          let P₃' : ℝ → Torus2 → (Y ⊗[ℝ] Y) ⊗[ℝ] Y := fun t x => wick3 σ' (g' t x)
          let w : ℝ → Torus2 → Y := fun t x =>
            ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, (Wd j t x + Wr j t x)
          let sym : (Y ⊗[ℝ] Y) ⊗[ℝ] Y → Y := fun z =>
            T3 z + T3 (TensorProduct.rightComm ℝ Y Y Y z) +
              T3 ((TensorProduct.assoc ℝ Y Y Y).symm (TensorProduct.comm ℝ (Y ⊗[ℝ] Y) Y z))
          let Ξ := modSolNorm (yAct S) B ϰ T (-κ) U +
            timeRegLrENorm T (-κ) r P₂ ^ (1 / 2 : ℝ) +
            timeRegLrENorm T (-3 * κ / 2) r P₃ ^ (1 / 3 : ℝ)
          let Ξ' := modSolNorm (yAct S) B ϰ T (-κ) U' +
            timeRegLrENorm T (-κ) r P₂' ^ (1 / 2 : ℝ) +
            timeRegLrENorm T (-3 * κ / 2) r P₃' ^ (1 / 3 : ℝ)
          let Δ₂ := timeRegLrENorm T (-κ) r (fun t x => P₂ t x - P₂' t x) ^ (1 / 2 : ℝ)
          let Δ₃ := timeRegLrENorm T (-3 * κ / 2) r (fun t x => P₃ t x - P₃' t x) ^ (1 / 3 : ℝ)
          let Wn := solNorm (yAct S) B T (5 * κ) (-lambdaOf ϰ) Wd +
            ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
              solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr
          nlNorm (yAct S) B (yKernel k p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun t x => T3 (P₃ t x - P₃' t x)) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) * Δ₃ *
              (Ξ + Ξ') ^ 2 ∧
          nlNorm (yAct S) B (yKernel k p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun t x => sym ((P₂ t x - P₂' t x) ⊗ₜ[ℝ] w t x)) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) * Δ₂ *
              (Ξ + Ξ') * Wn := by
  filter_upwards [powerStochastic_estimates S] with C₀ hC₀
  filter_upwards [hC₀, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hEst hϰ
  intro T3 χ hχ c hc
  obtain ⟨C, hC, hbound⟩ := hEst T3 χ hχ c hc
  refine ⟨C, hC, ?_⟩
  intro T A₀ B p k U U' Wd Wr σ σ' J J' hT hTmax hFlow hLoss hp hk hWd hWr
    κ r e cap pow2 wick3 g g' P₂ P₂' P₃ P₃' w sym Ξ Ξ' Δ₂ Δ₃ Wn
  let Z := Ξ + Ξ'
  let D₂ : ℝ → Torus2 → Y ⊗[ℝ] Y := P₂ - P₂'
  let D₃ : ℝ → Torus2 → (Y ⊗[ℝ] Y) ⊗[ℝ] Y := P₃ - P₃'
  have hr := one_le_rOf hϰ.1 (hϰ.2.le.trans (by norm_num))
  have hr' : 1 ≤ r := ENNReal.one_le_ofReal.mpr hr
  have hroot₂ : Δ₂ ≤ Z := by
    refine (powerStochastic_root_sub_le hr' (by norm_num) (by norm_num) P₂ P₂').trans ?_
    exact add_le_add (le_add_self.trans le_self_add) (le_add_self.trans le_self_add)
  have hroot₃ : Δ₃ ≤ Z := by
    refine (powerStochastic_root_sub_le hr' (by norm_num) (by norm_num) P₃ P₃').trans ?_
    exact add_le_add le_add_self le_add_self
  have hData (hZ : Z < ⊤) :
      (ContinuousOn (Function.uncurry D₂) (Ioc 0 T ×ˢ univ) ∧
        ∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, ‖D₂ t x‖ ≤ M) ∧
      (ContinuousOn (Function.uncurry D₃) (Ioc 0 T ×ˢ univ) ∧
        ∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, ‖D₃ t x‖ ≤ M) := by
    have hU : modSolNorm (yAct S) B ϰ T (-κ) U < ⊤ :=
      ((le_self_add.trans le_self_add).trans (le_self_add : Ξ ≤ Z)).trans_lt hZ
    have hU' : modSolNorm (yAct S) B ϰ T (-κ) U' < ⊤ :=
      ((le_self_add.trans le_self_add).trans (le_add_self : Ξ' ≤ Z)).trans_lt hZ
    have hpow2 (a : ℝ) : Continuous (pow2 a) :=
      (powerStochastic_tmul_continuous continuous_id continuous_id).sub continuous_const
    have hwick3 (a : ℝ) : Continuous (wick3 a) :=
      powerStochastic_wick_continuous (E := Y) (ι := Fin (Module.finrank ℝ Y)) (fun i => e i) a
    constructor
    · exact powerStochastic_capped_difference U U' J J' hU hU' (pow2 σ) (pow2 σ')
        (hpow2 σ) (hpow2 σ')
    · exact powerStochastic_capped_difference U U' J J' hU hU' (wick3 σ) (wick3 σ')
        (hwick3 σ) (hwick3 σ')
  exact hbound D₂ D₃ Z hT hTmax hFlow hLoss hp hk hWd hWr hroot₂ hroot₃ hData

/-- Internal (job P7b; `local:eq-power-type-p2`–`-p5` L9969–9978, estimates L9988–10025, for one
linear `T3`; with the Schauder step L9937–9944). With `g = Σ_{k ∈ cap J} U_k`,
`P₂ = g⊗g − σ Cov`, `P₃ = wick3 g` (the `powerTwo`/`powerThree` of `makeEnhancedData` for any
`σ`), `w = Σ'_N (Wd_N + Wr_N)`, `Ξ = ‖U‖_{S̃^{−κ}} + ‖P₂‖^{1/2}_{C_t^{−κ}L^r} +
‖P₃‖^{1/3}_{C_t^{−3κ/2}L^r}`
(the four entries of `enhancedDataSize` these terms use) and
`Wn = ‖Wd‖_{S^{5κ,−λ}} + T^{1/2} ‖Wr‖_{S^{1−ϱ₁,−λ}}`:
(b1) `‖T3(P₃)‖_{𝒩^{−1+ϱ₂,−λ}} ≤ C T^{(1−λ₁)/2} Ξ³` (p2), and
(b2) `‖sym(P₂ ⊗ w)‖_{𝒩^{−1+ϱ₂,−λ}} ≤ C T^{(1−λ₁)/2} Ξ² Wn` (p3–p5; linear in `w`, so it also
serves differences of the unknowns). Route: (b1) A-021 (2) at `(−1+ϱ₂, −3κ, 0, −λ, r)`;
(b2) A-021 (2) at `(−1+ϱ₂, −2κ, −λ, −λ, r)`, the temporal product
`exists_timeRegLrENorm_bilinear_le_of_bounded` at `(a, b) = (−κ, 2κ)` for `P₂` against
`t^{λ/2} w`, `timeRegLrENorm_weighted_tsum_le` at `(5κ, −λ, 4κ)`, A-019 for `Wr` at
`(5κ, −λ) ← (1−ϱ₁, −λ)`. `Ξ` carries `‖U‖_{S̃^{−κ}}` because boundedness, continuity and
integrability of `P₂, P₃` come from it. -/
theorem nlPowerStochastic_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ T3 : (Y ⊗[ℝ] Y) ⊗[ℝ] Y →ₗ[ℝ] Y, ∀ χ ∈ dyadicCutoffClass, ∀ c : ℝ, 0 < c →
        ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {k : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U Wd Wr : ℕ → ℝ → Torus2 → Y} (σ : ℝ) (J : ℕ),
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        (IsCovHeatKernelCurv S S.bracket T B k ∨ IsCovHeatKernel (oneFormAct S.bracket) T B k) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wd j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wr j t = 0) →
          let κ := kappaOf ϰ
          let r := ENNReal.ofReal (rOf ϰ)
          let e := stdOrthonormalBasis ℝ Y
          let cap := (Finset.range (J + 1)).filter fun j => lowDyadicScale T ≤ (2 : ℝ) ^ j
          let g : ℝ → Torus2 → Y := fun t x => ∑ j ∈ cap, U j t x
          let P₂ : ℝ → Torus2 → Y ⊗[ℝ] Y := fun t x =>
            g t x ⊗ₜ[ℝ] g t x - σ • noiseCovarianceTensor 𝔤 V
          let P₃ : ℝ → Torus2 → (Y ⊗[ℝ] Y) ⊗[ℝ] Y := fun t x =>
            (g t x ⊗ₜ[ℝ] g t x) ⊗ₜ[ℝ] g t x -
              σ • ∑ a, ((e a ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] g t x + (e a ⊗ₜ[ℝ] g t x) ⊗ₜ[ℝ] e a +
                (g t x ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] e a)
          let w : ℝ → Torus2 → Y := fun t x =>
            ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, (Wd j t x + Wr j t x)
          let sym : (Y ⊗[ℝ] Y) ⊗[ℝ] Y → Y := fun z =>
            T3 z + T3 (TensorProduct.rightComm ℝ Y Y Y z) +
              T3 ((TensorProduct.assoc ℝ Y Y Y).symm (TensorProduct.comm ℝ (Y ⊗[ℝ] Y) Y z))
          let Ξ := modSolNorm (yAct S) B ϰ T (-κ) U +
            timeRegLrENorm T (-κ) r P₂ ^ (1 / 2 : ℝ) +
            timeRegLrENorm T (-3 * κ / 2) r P₃ ^ (1 / 3 : ℝ)
          let Wn := solNorm (yAct S) B T (5 * κ) (-lambdaOf ϰ) Wd +
            ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
              solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr
          nlNorm (yAct S) B (yKernel k p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun t x => T3 (P₃ t x)) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) * Ξ ^ 3 ∧
          nlNorm (yAct S) B (yKernel k p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun t x => sym (P₂ t x ⊗ₜ[ℝ] w t x)) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) * Ξ ^ 2 * Wn := by
  filter_upwards [nlPowerStochastic_diff_le S] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hdiff
  intro T3 χ hχ c hc
  obtain ⟨C, hC, hbound⟩ := hdiff T3 χ hχ c hc
  refine ⟨C, hC, ?_⟩
  intro T A₀ B p k U Wd Wr σ J hT hTmax hFlow hLoss hp hk hWd hWr
    κ r e cap g P₂ P₃ w sym Ξ Wn
  have hmod : modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) (0 : ℕ → ℝ → Torus2 → Y) = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply (modSolNorm_le_iff ϰ (-κ) _).2
    intro j _
    exact (modSolBlockNorm_zero (act := yAct S) (B := B) (T := T) ϰ (-κ) ((2 : ℝ) ^ j)).le
  have hz₂ : (fun (_ : ℝ) (_ : Torus2) => (0 : Y ⊗[ℝ] Y)) = 0 := rfl
  have hz₃ : (fun (_ : ℝ) (_ : Torus2) => (0 : (Y ⊗[ℝ] Y) ⊗[ℝ] Y)) = 0 := rfl
  let H := ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let D₂ := timeRegLrENorm T (-κ) r P₂ ^ (1 / 2 : ℝ)
  let D₃ := timeRegLrENorm T (-3 * κ / 2) r P₃ ^ (1 / 3 : ℝ)
  have h := hbound (U := U) (U' := 0) σ 0 J 0 hT hTmax hFlow hLoss hp hk hWd hWr
  have h' :
      nlNorm (yAct S) B (yKernel k p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
          (fun t x => T3 (P₃ t x)) ≤ H * D₃ * Ξ ^ 2 ∧
      nlNorm (yAct S) B (yKernel k p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
          (fun t x => sym (P₂ t x ⊗ₜ[ℝ] w t x)) ≤ H * D₂ * Ξ * Wn := by
    simpa only [Pi.zero_apply, Finset.sum_const_zero, TensorProduct.zero_tmul,
      zero_smul, sub_zero, hz₂, hz₃, hmod, powerStochastic_zero_timeReg,
      ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ)),
      ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 3 : ℝ)), add_zero] using h
  have h₂ : D₂ ≤ Ξ := le_add_self.trans le_self_add
  have h₃ : D₃ ≤ Ξ := le_add_self
  change _ ≤ H * Ξ ^ 3 ∧ _ ≤ H * Ξ ^ 2 * Wn
  constructor
  · refine h'.1.trans ?_
    rw [show Ξ ^ (3 : ℕ) = Ξ * Ξ ^ (2 : ℕ) from pow_succ' Ξ 2, ← mul_assoc]
    exact mul_le_mul_left (mul_le_mul_right h₃ _) _
  · rw [pow_two, ← mul_assoc]
    exact h'.2.trans (mul_le_mul_left (mul_le_mul_left (mul_le_mul_right h₂ _) _) _)

end YangMillsGlobal.Proofs

end
