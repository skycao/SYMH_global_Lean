/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.SolBlockNorm

import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.RoughStartScalarDomination
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.CurvaturePointwise
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.LocalTheory.TimeLetterElimination
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

/-! # Linear evolution

Internal helpers for the frozen `linear_evolution_sol_one` and `linear_evolution_sol_two` (#105).
Source: `Yang-Mills_Global.tex` rev `54eeb35`, L1652–1653, L6236–6243, L8691–8735.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem negHolderNorm_le_of_exponent_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α α' : ℝ} (hα : α < 0) (hα' : α' ≤ α) (u : TestDual E) :
    negHolderNorm α' u ≤ negHolderNorm α u := by
  classical
  unfold negHolderNorm
  by_cases hu : α < 0 ∧ IsDistribution u
  · rw [ite_eq_left ⟨hα'.trans_lt hα, hu.2⟩, ite_eq_left hu]
    refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
    have hpow : t ^ (-α' / 2) ≤ t ^ (-α / 2) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
    calc
      _ ≤ ENNReal.ofReal (t ^ (-α / 2)) * ‖heatFlow t u x‖ₑ :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) _
      _ ≤ _ := le_iSup_of_le t (le_iSup_of_le ht
        (le_iSup (fun y : Torus2 => ENNReal.ofReal (t ^ (-α / 2)) * ‖heatFlow t u y‖ₑ) x))
  · rw [ite_eq_right hu]
    exact le_top

private theorem negHolderSpace_subset_of_exponent_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α α' : ℝ} (hα : α < 0) (hα' : α' ≤ α) :
    (negHolderSpace α : Set (TestDual E)) ⊆ negHolderSpace α' := by
  intro u hu
  obtain ⟨huDist, f, v, hv, hlim⟩ := hu
  refine ⟨huDist, f, v, hv, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) (fun j => negHolderNorm_le_of_exponent_le hα hα' (u - v j))

private theorem isContNegHolderOn_of_exponent_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α α' : ℝ} {I : Set ℝ} {u : ℝ → TestDual E}
    (hα : α < 0) (hα' : α' ≤ α) (hu : IsContNegHolderOn α I u) :
    IsContNegHolderOn α' I u := by
  refine ⟨fun t ht => negHolderSpace_subset_of_exponent_le hα hα' (hu.1 t ht), ?_⟩
  intro t ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hu.2 t ht)
    (fun _ => zero_le) (fun s => negHolderNorm_le_of_exponent_le hα hα' (u s - u t))

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (L6236–6243, `notation:linear-propagation`): the propagation class is monotone,
`IsCovHeatPropagation act κ T B u₀ v → IsCovHeatPropagation act κ' T B u₀ v` for `0 < κ ≤ κ'`.
Route: `negHolderNorm α' u ≤ negHolderNorm α u` for `α' ≤ α < 0` (`t^{−α'/2} ≤ t^{−α/2}` on
`t ∈ (0, 1]`), hence `negHolderSpace` and `IsContNegHolderOn` are monotone; and
`t^{κ'/2} ‖v‖ ≤ T^{(κ'−κ)/2} t^{κ/2} ‖v‖` on `(0, T]`. -/
theorem isCovHeatPropagation_mono_class {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {κ κ' T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual E}
    {v : ℝ → Torus2 → E} (hκ : 0 < κ) (hκκ' : κ ≤ κ') :
    IsCovHeatPropagation act κ T B u₀ v → IsCovHeatPropagation act κ' T B u₀ v := by
  simp only [IsCovHeatPropagation, IsPropagationFrom]
  rintro ⟨hSol, ⟨w, hw, hw₀, hrep⟩, C, hC⟩
  refine ⟨hSol, ⟨w, isContNegHolderOn_of_exponent_le (neg_lt_zero.mpr hκ) (neg_le_neg hκκ') hw,
    hw₀, hrep⟩, T ^ ((κ' - κ) / 2) * C, ?_⟩
  intro t ht x
  have hdiff : 0 ≤ (κ' - κ) / 2 := by linarith
  calc
    t ^ (κ' / 2) * ‖v t x‖ = t ^ ((κ' - κ) / 2) * (t ^ (κ / 2) * ‖v t x‖) := by
      rw [show κ' / 2 = (κ' - κ) / 2 + κ / 2 by linarith, Real.rpow_add ht.1, mul_assoc]
    _ ≤ T ^ ((κ' - κ) / 2) * (t ^ (κ / 2) * ‖v t x‖) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1.le ht.2 hdiff)
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC t ht x) (Real.rpow_nonneg (ht.1.le.trans ht.2) _)

/-- Internal (L1652–1653): a flow in `C⁰_t 𝒞^{−κ}` is in `C⁰_t 𝒞^{−κ'}` for `0 < κ ≤ κ'`
(the `hBcont` hypothesis of the frozen `existsUnique_isCovHeatPropagation` at class `κ'`).
Route: the monotonicity of `IsContNegHolderOn` in the exponent, as in
`isCovHeatPropagation_mono_class`. -/
theorem exists_isContNegHolderOn_of_isYMFlowFrom (S : YMHSetting n 𝔤 V) {κ κ' T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤} (hκ : 0 < κ)
    (hκκ' : κ ≤ κ') (hB : IsYMFlowFrom S κ T A₀ B) :
    ∃ A : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ') (Set.Icc 0 T) A ∧
      ∀ t ∈ Set.Ioc 0 T, IsRepresentedBy (A t) (B t) := by
  obtain ⟨_, _, A, hA, _, hrep⟩ := hB
  exact ⟨A, isContNegHolderOn_of_exponent_le (neg_lt_zero.mpr hκ) (neg_le_neg hκκ') hA, hrep⟩

open MeasureTheory
open scoped NNReal

/-- Internal (L1652–1658, L6243): uniqueness in the larger class follows from
`curvature_weights_of_lossFactor_lt_top`, `exists_isContNegHolderOn_of_isYMFlowFrom` and the
initial trace in `IsPropagationFrom`,
using `existsUnique_isCovHeatPropagation` at class `roughDataWeightOf ϰ`. -/
theorem eqOn_roughDataWeight_propagations (S : YMHSetting n 𝔤 V) {C₀ ϰ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hC₀ : 0 ≤ C₀) (hκ : 0 < kappaOf ϰ) (hκ' : roughDataWeightOf ϰ < 1 / 2)
    (hB : IsYMFlowFrom S (kappaOf ϰ) T A₀ B) (hΛ : lossFactor S C₀ ϰ T B ≠ ⊤)
    {u₀ : TestDual V} {v w : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (roughDataWeightOf ϰ) T B u₀ v)
    (hw : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (roughDataWeightOf ϰ) T B u₀ w) :
    EqOn v w (Ioc 0 T) := by
  have hmono : kappaOf ϰ ≤ roughDataWeightOf ϰ := by
    unfold roughDataWeightOf
    linarith
  obtain ⟨hF, hDF⟩ := curvature_weights_of_lossFactor_lt_top S hC₀ hB hΛ.lt_top
  obtain ⟨z, hz, hz₀, _⟩ := hv.2.1
  have hu₀ : u₀ ∈ negHolderSpace (-roughDataWeightOf ϰ) := by
    rw [← hz₀]
    exact hz.1 0 ⟨le_rfl, hB.1.le⟩
  exact (existsUnique_isCovHeatPropagation S (hκ.trans_le hmono) hκ' hB.1 hB.2.1
    (exists_isContNegHolderOn_of_isYMFlowFrom S hκ hmono hB) hF hDF hu₀).2 v w hv hw

section Blocks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- Internal (L8703–8707): if the base time is above the horizon, the cutoff vanishes
on the whole interval. Apply `solBlockNorm_congr_Ioc` and the zero-field identities. -/
theorem solBlockNorm_dyadicCutoff_smul_eq_zero_of_lt_base (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {T α η N : ℝ} (hN : 0 < N) (hT : T < (N ^ 2)⁻¹ / 32) (v : ℝ → Torus2 → E) :
    solBlockNorm act B T α η N (fun t x => dyadicCutoffN χ N t • v t x) = 0 := by
  have hEq : EqOn (fun t x => dyadicCutoffN χ N t • v t x) 0 (Ioc 0 T) := by
    intro t ht
    have ht' : N ^ 2 * t < 1 / 32 := by
      rw [mul_comm, ← lt_div_iff₀ (sq_pos_of_pos hN)]
      exact (ht.2.trans_lt hT).trans_eq (by ring)
    have hzero : χ (N ^ 2 * t) = 0 := by
      by_contra hne
      have hmem := hχ.2.2.1 (Function.mem_support.mpr hne)
      exact (not_le_of_gt (ht'.trans (by norm_num))) hmem.1
    funext x
    simp [dyadicCutoffN, hzero]
  rw [solBlockNorm_congr_Ioc α η N hEq]
  have hzero := solBlockNorm_smul (act := act) (B := B) (T := T)
    α η N (0 : ℝ) (0 : ℝ → Torus2 → E)
  simpa using hzero

end Blocks

/-- Internal (L8711–8716): uniform ENNReal data bound on a positive slice. Use the same
flat-kernel constant as `exists_norm_le_rpow_of_isCovHeatPropagation_of_integrable`: choose it
before introducing the flow using `exists_integral_torusHeatKernel_smul_norm_le_rpow`, and compose
with `norm_le_torusHeatKernel_convolution_of_isCovHeatPropagation_of_integrable`.
Use `MemLp.eLpNorm_eq_integral_rpow_norm` in the finite case and `memLp_iff` in the top case.
The black-box `exists_norm_le_rpow_of_isCovHeatPropagation_of_integrable` is *not* enough. Its
`∃ C` comes after `T`, `B` and `hDF`, but the frozen anchor needs `C` before `T` and `B`, so the
proof uses its two public constituents from `Heat.RoughStartScalarLp` and
`Heat.RoughStartScalarDomination`. Non-`MemLp` data (including
non-a.e.-measurable `f`) gives `eLpNorm = ⊤` with a positive coefficient. -/
theorem exists_ofReal_norm_le_rpow_mul_eLpNorm (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < κ → κ < 1 / 2 → 0 < T → IsYMFlowOn S (Ioc 0 T) B →
      (∃ D : ℝ, ∀ s ∈ Ioc 0 T, ∀ x : Torus2,
        s ^ ((2 + κ) / 2) * ‖covDivCurvature S (B s) x‖ ≤ D) →
      ∀ {r : ℝ}, 1 ≤ r → ∀ {f : Torus2 → V} {u₀ : TestDual V}, IsRepresentedBy u₀ f →
      ∀ {v : ℝ → Torus2 → V},
      IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B u₀ v →
      ∀ {s : ℝ}, s ∈ Ioc 0 T → s ≤ 1 → ∀ x : Torus2,
      ENNReal.ofReal ‖v s x‖ ≤
        ENNReal.ofReal (C * s ^ (-(1 / r))) * eLpNorm f (ENNReal.ofReal r) volume := by
  obtain ⟨C, hC, hflat⟩ := exists_integral_torusHeatKernel_smul_norm_le_rpow
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C, hC₀, ?_⟩
  intro κ T B hκ hκ' hT hB hDF r hr f u₀ hrep v hv s hs hs₁ x
  by_cases hf : MemLp f (ENNReal.ofReal r)
  · have hp : 1 ≤ ENNReal.ofReal r := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
    have hr₀ : 0 < r := zero_lt_one.trans_le hr
    have hbound := (norm_le_torusHeatKernel_convolution_of_isCovHeatPropagation_of_integrable
      S hκ hκ' hT hB hDF (hf.integrable hp) hrep hv hs x).trans
        (hflat hr hs.1 hs₁ hf x)
    rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr₀)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr₀.le, ← one_div,
      ← ENNReal.ofReal_mul (mul_nonneg hC₀.le (Real.rpow_nonneg hs.1.le _))]
    exact ENNReal.ofReal_le_ofReal hbound
  · have htop : eLpNorm f (ENNReal.ofReal r) volume = ⊤ :=
      top_le_iff.mp (not_lt.mp (fun h => hf (memLp_iff.mpr h)))
    have hcoeff : ENNReal.ofReal (C * s ^ (-(1 / r))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos hC₀ (Real.rpow_pos_of_pos hs.1 _))).ne'
    rw [htop, ENNReal.mul_top hcoeff]
    exact le_top

/-- Internal (L8726–8732): lift each class-`κ` propagation to class `2κ` by
`isCovHeatPropagation_mono_class` and apply
`eqOn_roughDataWeight_propagations`. Bound the weighted slice by the first component of
`covHolderNormOf` before taking the infimum. The indexed inequality includes empty fibers. -/
theorem ofReal_norm_le_rpow_mul_covHolderNorm (S : YMHSetting n 𝔤 V) {C₀ ϰ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hC₀ : 0 ≤ C₀) (hκ : 0 < kappaOf ϰ) (hκ' : roughDataWeightOf ϰ < 1 / 2)
    (hB : IsYMFlowFrom S (kappaOf ϰ) T A₀ B) (hΛ : lossFactor S C₀ ϰ T B ≠ ⊤)
    {u₀ : TestDual V} {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (roughDataWeightOf ϰ) T B u₀ v) {s : ℝ} (hs : s ∈ Ioc 0 T) (hs₁ : s ≤ 1) (x : Torus2) :
    ENNReal.ofReal ‖v s x‖ ≤ ENNReal.ofReal (s ^ (-kappaOf ϰ / 2)) *
      covHolderNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (kappaOf ϰ)
        (-kappaOf ϰ) T B u₀ := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let a := kappaOf ϰ / 2
  have ha : 0 < a := half_pos hκ
  have hmono : kappaOf ϰ ≤ roughDataWeightOf ϰ := by
    unfold roughDataWeightOf
    linarith
  have hweight : ENNReal.ofReal (s ^ a) * ENNReal.ofReal ‖v s x‖ ≤
      covHolderNorm act (kappaOf ϰ) (-kappaOf ϰ) T B u₀ := by
    unfold covHolderNorm
    refine le_iInf fun w => le_iInf fun hw => ?_
    have hw' := isCovHeatPropagation_mono_class hκ hmono hw
    have heq := eqOn_roughDataWeight_propagations S hC₀ hκ hκ' hB hΛ hv hw' hs
    rw [heq]
    unfold covHolderNormOf
    refine (le_max_left _ _).trans' (le_iSup₂_of_le s hs ?_)
    rw [neg_neg, show kappaOf ϰ / 2 = a from rfl,
      min_eq_left (Real.rpow_le_one hs.1.le hs₁ ha.le)]
    exact mul_le_mul_right
      (by simpa only [ofReal_norm] using (le_iSup (fun y : Torus2 => ‖w s y‖ₑ) x)) _
  have hinv : ENNReal.ofReal (s ^ (-a)) * ENNReal.ofReal (s ^ a) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _),
      ← Real.rpow_add hs.1, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have h := mul_le_mul_right hweight (ENNReal.ofReal (s ^ (-a)))
  rw [← mul_assoc, hinv, one_mul] at h
  simpa only [a, neg_div] using h

/-- Internal (L8717 and L8731–8732): combine the block's scale with the positive-slice
data factor. The base-time power splits by `Real.mul_rpow` and `Real.rpow_mul` and the last
scale bound follows from `rpow_neg_le_of_isGreatest_lowScale_le`. -/
theorem dyadic_base_rpow_mul_le {T N b β : ℝ}
    (hT : 0 < T) (hT' : T ≤ 1 / 128) (hN : 0 < N) (hlo : lowDyadicScale T ≤ N)
    (hb : b + 2 * β ≤ 0) :
    N ^ b * ((N ^ 2)⁻¹ / 32) ^ (-β) ≤
      ((32 : ℝ) ^ β * (128 : ℝ) ^ (-(b + 2 * β) / 2)) * T ^ (-b / 2 - β) := by
  have hs : (N ^ 2)⁻¹ / 32 = (32 : ℝ)⁻¹ * N ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hN.le, Real.rpow_two]
    ring
  have hpow : N ^ b * ((N ^ 2)⁻¹ / 32) ^ (-β) = (32 : ℝ) ^ β * N ^ (b + 2 * β) := by
    rw [hs, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN.le _), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num : 0 ≤ (32 : ℝ)), neg_neg, ← Real.rpow_mul hN.le,
      show (-2 : ℝ) * -β = 2 * β by ring, ← mul_left_comm, ← Real.rpow_add hN]
  have hscale := rpow_neg_le_of_isGreatest_lowScale_le hT (isGreatest_lowDyadicScale hT hT')
    (neg_nonneg.mpr hb) hlo
  rw [neg_neg, Real.mul_rpow (by norm_num) hT.le] at hscale
  rw [hpow]
  calc
    _ ≤ (32 : ℝ) ^ β * ((128 : ℝ) ^ (-(b + 2 * β) / 2) * T ^ (-(b + 2 * β) / 2)) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by rw [mul_assoc, show -(b + 2 * β) / 2 = -b / 2 - β by ring]

/-- Internal (L2524, L8711–8732): on `0 < ϰ < 1/2` the class `2κ` is in the uniqueness range
and the exponent `r` is at least one. Use the frozen definitions and natural-power
monotonicity. -/
theorem linear_evolution_small_parameters :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), 0 < kappaOf ϰ ∧ roughDataWeightOf ϰ < 1 / 2 ∧ 1 ≤ rOf ϰ := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  change 0 < ϰ ∧ ϰ < 1 / 2 at hϰ
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hw : roughDataWeightOf ϰ < 1 / 2 := by
    unfold roughDataWeightOf kappaOf
    have hp := pow_le_pow_left₀ hϰ.1.le hϰ.2.le 64
    norm_num at hp
    linarith
  have hr : 1 ≤ rOf ϰ := by
    unfold rOf
    rw [zpow_neg]
    change 1 ≤ (ϰ ^ (128 : ℕ))⁻¹
    exact (one_le_inv₀ (pow_pos hϰ.1 _)).mpr
      (pow_le_one₀ hϰ.1.le (hϰ.2.le.trans (by norm_num)))
  exact ⟨hκ, hw, hr⟩

/-- Internal (L8715–8717 and L8731–8732): combine the positive-time block with a
slice estimate supplied by either data lemma, then use `dyadic_base_rpow_mul_le`.
The comparison is by monotonicity in ENNReal and applies also when the data norm is top. -/
theorem solBlockNorm_bound_of_slice_bound {D : ℝ≥0∞} {C₀ ϰ T N α η β C₁ C₂ : ℝ}
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {v : ℝ → Torus2 → V}
    {χ : ℝ → ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128) (hN : 0 < N)
    (hlo : lowDyadicScale T ≤ N) (hb : α + η + 2 * β ≤ 0)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hblock : solBlockNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B T α η N
      (fun t x => dyadicCutoffN χ N t • v t x) ≤
        ENNReal.ofReal C₁ * lossFactor S C₀ ϰ T B * ENNReal.ofReal (N ^ (α + η)) *
          (⨆ x : Torus2, ENNReal.ofReal ‖v ((N ^ 2)⁻¹ / 32) x‖))
    (hdata : ∀ x : Torus2, ENNReal.ofReal ‖v ((N ^ 2)⁻¹ / 32) x‖ ≤
      ENNReal.ofReal (C₂ * ((N ^ 2)⁻¹ / 32) ^ (-β)) * D) :
    solBlockNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B T α η N
      (fun t x => dyadicCutoffN χ N t • v t x) ≤
        ENNReal.ofReal (C₁ * C₂ * ((32 : ℝ) ^ β * (128 : ℝ) ^ (-(α + η + 2 * β) / 2))) *
          lossFactor S C₀ ϰ T B * ENNReal.ofReal (T ^ (-(α + η) / 2 - β)) * D := by
  have hs : 0 < (N ^ 2)⁻¹ / 32 := by positivity
  have hpower := ENNReal.ofReal_le_ofReal (dyadic_base_rpow_mul_le hT hT' hN hlo hb)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (32 : ℝ) ^ β * (128 : ℝ) ^ (-(α + η + 2 * β) / 2))]
    at hpower
  refine hblock.trans ((mul_le_mul_right (iSup_le hdata) _).trans ?_)
  rw [ENNReal.ofReal_mul hC₂, ENNReal.ofReal_mul (mul_nonneg hC₁ hC₂), ENNReal.ofReal_mul hC₁]
  calc
    _ = (ENNReal.ofReal C₁ * ENNReal.ofReal C₂ * lossFactor S C₀ ϰ T B) *
        (ENNReal.ofReal (N ^ (α + η)) * ENNReal.ofReal (((N ^ 2)⁻¹ / 32) ^ (-β))) * D := by
      ac_rfl
    _ ≤ (ENNReal.ofReal C₁ * ENNReal.ofReal C₂ * lossFactor S C₀ ϰ T B) *
        (ENNReal.ofReal ((32 : ℝ) ^ β * (128 : ℝ) ^ (-(α + η + 2 * β) / 2)) *
          ENNReal.ofReal (T ^ (-(α + η) / 2 - β))) * D :=
      mul_le_mul_left (mul_le_mul_right hpower _) D
    _ = _ := by ac_rfl

section BlocksSlab

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem isClassicalSolOn_Icc_of_Ioc_linearEvolution
    [NormedSpace ℝ E] {L : ℝ → (Torus2 → E) → Torus2 → E}
    {s t T : ℝ} {v : ℝ → Torus2 → E} (hv : IsClassicalSolOn L (Ioc 0 T) v)
    (hs : 0 < s) (ht : t ≤ T) : IsClassicalSolOn L (Icc s t) v := by
  have hsub : Icc s t ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2.trans ht⟩
  exact ⟨hv.1.mono (prod_mono hsub Subset.rfl),
    fun r hr x => hv.2 r (interior_mono hsub hr) x⟩

/-- Internal (L8704–8708, L8726–8732): the uncut word of order `m` obeys the derivative scale
`R = N (1 + 𝓕_{T,100})` for `t ≥ 2s`, `s = N⁻²/32`. Restrict the classical solution to
`[s,t]` for `exists_sum_norm_covariantDerivativeWord_le_of_isClassicalSolOn`, and to `[s,T]`
for `exists_sum_norm_spaceTimeDerivativeWord_le_of_scaled`. Use the scalar terminal curvature
control bound and `curvNorm_mono_interval` and `curvNorm_mono_k`; the time gap gives
`(√(t-s))⁻¹ ≤ √32 N`. For the curvature leaves use
`iSup_twoFormNorm_curvature_le_inv_mul_curvNorm` and `curvature_pointwise_in_time_bound_succ`,
whose proof uses `exists_sum_norm_covariantDerivativeWord_curvature01_le`.
The curvature bound has degree at most `j+1` at spatial order `j`. The scale `R^{j+2}` absorbs
that degree and the factor `t^{-(1+j/2)}`, so the time-letter lemma takes a fixed `K` independent
of the flow. Use finiteness of `𝓕_{T,100}` for the conversions to real bounds.
Proof note: true and non-vacuous (`B = 0`, `v` constant). `t ≥ N⁻²/16` forces
`s := N⁻²/32 ∈ (0, t/2]`, so `s < t ≤ T` and `t - s ≥ N⁻²/32`; `M ≥ 0` follows from the slice
hypothesis (`Torus2` nonempty). Route: `exists_sum_norm_spaceTimeDerivativeWord_le_of_scaled`
on `Icc s T` with `R = c * N * (1 + F)`, `F = (curvNorm … 0 T 100).toReal`, `c = √32 * 16 *
max 1 (4‖act‖)` (any fixed `c ≥ 1` absorbing the constants), `W = C_W * M`, `K` a constant.
`hV` (j ≤ m): `exists_sum_norm_covariantDerivativeWord_le_of_isClassicalSolOn j` on `Icc s t`,
then `ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn`,
`curvNorm_mono_interval` (`[s,t] ⊆ [0,T]`), `curvNorm_mono_k` (`j - 1 ≤ 100`) and
`(√(t-s))⁻¹ ≤ √32 N`. `hF` (j ≤ m): `j = 0` by `iSup_twoFormNorm_curvature_le_inv_mul_curvNorm`
(`‖F₀₁‖ ≤ twoFormNorm F`, `t⁻¹ ≤ 16 N²`), `j = k+1` by `curvature_pointwise_in_time_bound_succ`
(its `C` is chosen before `T`, good) with `twoFormNorm_twoFormDerivativeWord_curvature`
(pointwise ≤ supremum) and `t^{-(1+j/2)} ≤ (16N²)^{1+j/2}`; degree `F (1+F)^j ≤ (1+F)^{j+2}`.
Missing ingredient: `isClassicalSolOn_restrict_Icc` is *private* in
`LocalTheory/CurvaturePointwise.lean`; re-prove the 6-line restriction locally (or copy the
pattern of `Heat/RoughStartScalarDomination.lean:34`). Take one constant over `j ≤ m` with a
finite `Finset.sup'`/sum of the per-`j` constants. Expect 150–220 lines. -/
theorem exists_sum_norm_spaceTimeDerivativeWord_le_dyadic_slab (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {m : ℕ} (hm : m ≤ 10) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T N t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {v : ℝ → Torus2 → E} {M : ℝ},
      0 < N → 0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B →
      curvNorm S B (fun r => curvature S (B r)) 0 T 100 ≠ ⊤ →
      IsClassicalSolOn (fun r => covLap act (B r)) (Ioc 0 T) v →
      t ∈ Icc ((N ^ 2)⁻¹ / 16) T →
      (∀ z, ‖v ((N ^ 2)⁻¹ / 32) z‖ ≤ M) →
      ∀ x, ((spaceTimeWords m).map fun w => ‖spaceTimeDerivativeWord act B T v w t x‖).sum ≤
        C * M * (N * (1 + (curvNorm S B (fun r => curvature S (B r)) 0 T 100).toReal)) ^ m := by
  classical
  obtain ⟨C, hC, hwords⟩ := exists_sum_norm_spaceTimeDerivativeWord_le_of_scaled S act hact m
  choose CV hCV hspatial using fun j =>
    exists_sum_norm_covariantDerivativeWord_le_of_isClassicalSolOn
      (n := n) (𝔤 := 𝔤) (V := V) (E := E) j
  choose CF hcurvature using curvature_pointwise_in_time_bound_succ S
  let CW := 1 + ∑ j ∈ Finset.range (m + 1), CV j
  let K := 1 + ∑ k ∈ Finset.range m, max 0 (CF k)
  have hCW : 0 < CW := by
    have h := Finset.sum_nonneg (s := Finset.range (m + 1)) fun j _ => (hCV j).le
    dsimp only [CW]
    linarith
  have hK : 1 ≤ K := by
    dsimp only [K]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => le_max_left 0 (CF k))
  have hCVle (j : ℕ) (hj : j ≤ m) : CV j ≤ CW :=
    (Finset.single_le_sum (fun k _ => (hCV k).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_left zero_le_one)
  have hCFle (k : ℕ) (hk : k < m) : CF k ≤ K :=
    (le_max_right 0 (CF k)).trans
      ((Finset.single_le_sum (fun i _ => le_max_left 0 (CF i)) (Finset.mem_range.mpr hk)).trans
        (le_add_of_nonneg_left zero_le_one))
  let d := 4 * ‖act.toContinuousBilinearMap‖
  let D := max 1 d
  let c := D * Real.sqrt 32
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hD : 1 ≤ D := le_max_left _ _
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hc : 0 < c := by dsimp only [c]; positivity
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ⟨C * (1 + K) ^ m * CW * c ^ m, by positivity, ?_⟩
  intro T N t B v M hN hT hsmall hB hfinite hv ht hM x
  let s := (N ^ 2)⁻¹ / 32
  let G := fun r => curvature S (B r)
  let F := (curvNorm S B G 0 T 100).toReal
  let R := c * (N * (1 + F))
  have hF₀ : 0 ≤ F := ENNReal.toReal_nonneg
  have hF : ENNReal.ofReal F = curvNorm S B G 0 T 100 := ENNReal.ofReal_toReal hfinite
  have hR : 0 < R := by dsimp only [R]; positivity
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hs : 0 < s := by dsimp only [s]; positivity
  have hst₂ : 2 * s ≤ t := by
    have h := ht.1
    change (N ^ 2)⁻¹ / 16 ≤ t at h
    dsimp only [s]
    linarith
  have hst : s < t := by linarith
  have ht₀ : t ∈ Ioc 0 T := ⟨hs.trans hst, ht.2⟩
  have huv := isClassicalSolOn_Icc_of_Ioc_linearEvolution hv hs ht.2
  have hsinv : (Real.sqrt s)⁻¹ = Real.sqrt 32 * N := by
    dsimp only [s]
    rw [Real.sqrt_div (by positivity), Real.sqrt_inv, Real.sqrt_sq hN.le, inv_div, div_inv_eq_mul]
  have hgap : (Real.sqrt (t - s))⁻¹ ≤ Real.sqrt 32 * N := by
    rw [← hsinv]
    exact inv_anti₀ (Real.sqrt_pos.2 hs) (Real.sqrt_le_sqrt (by linarith))
  have htime : (Real.sqrt t)⁻¹ ≤ Real.sqrt 32 * N :=
    (inv_anti₀ (Real.sqrt_pos.2 (sub_pos.2 hst)) (Real.sqrt_le_sqrt (by linarith))).trans hgap
  have hnorm (j : ℕ) (hj : j ≤ 100) : curvNorm S B G 0 T j ≤ ENNReal.ofReal F := by
    rw [hF]
    exact curvNorm_mono_k S B G 0 T hj
  have hV (j : ℕ) (hj : j ≤ m) (z : Torus2) :
      ((covariantDerivativeWords j).map fun w =>
        ‖covariantDerivativeWord act (B t) (v t) w z‖).sum ≤ CW * M * R ^ j := by
    let A := scalarTerminalWordCurvatureControl S act B s t j
    have hA₀ : 0 ≤ A :=
      (Proofs.exists_terminal_window_scalarWordCurvatureRate_le S act hB hs hst ht.2 j).1
    have hA : A ≤ d * F := by
      have hinterval := curvNorm_mono_interval S B G hs.le ht.2 (j - 1)
      have h := (ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn
        S act hB hs hst ht.2 j).trans
          (mul_le_mul_of_nonneg_left (hinterval.trans (hnorm (j - 1) (by omega))) zero_le)
      rw [← ENNReal.ofReal_mul hd, ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (mul_nonneg hd hF₀)] at h
      exact h
    have hgain : 1 + A ≤ D * (1 + F) := by
      rw [mul_add, mul_one]
      exact add_le_add hD (hA.trans (mul_le_mul_of_nonneg_right (le_max_right 1 d) hF₀))
    have hscale : (1 + A) * (Real.sqrt (t - s))⁻¹ ≤ R := calc
      _ ≤ (D * (1 + F)) * (Real.sqrt 32 * N) :=
        mul_le_mul hgain hgap (by positivity) (by positivity)
      _ = R := by dsimp only [R, c]; ring
    calc
      _ ≤ CV j * (1 + A) ^ j * M / Real.sqrt (t - s) ^ j :=
        hspatial j S act hact hskew hB hs hst ht.2 huv hM z
      _ = CV j * M * ((1 + A) * (Real.sqrt (t - s))⁻¹) ^ j := by
        rw [div_eq_mul_inv, mul_pow, inv_pow]
        ring
      _ ≤ CW * M * R ^ j :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hCVle j hj) hM₀)
          (pow_le_pow_left₀ (by positivity) hscale _) (by positivity) (by positivity)
  have hcurvScale (j : ℕ) :
      F * (1 + F) ^ j * ((Real.sqrt t)⁻¹) ^ (j + 2) ≤ R ^ (j + 2) := by
    have hdegree : F * (1 + F) ^ j ≤ (1 + F) ^ (j + 2) := by
      rw [pow_add, mul_comm F]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    calc
      _ ≤ (1 + F) ^ (j + 2) * ((Real.sqrt 32 * N) ^ (j + 2)) :=
        mul_le_mul hdegree (pow_le_pow_left₀ (by positivity) htime _)
          (by positivity) (by positivity)
      _ = ((1 + F) * (Real.sqrt 32 * N)) ^ (j + 2) := (mul_pow _ _ _).symm
      _ ≤ R ^ (j + 2) := by
        apply pow_le_pow_left₀ (by positivity)
        calc
          _ ≤ D * ((1 + F) * (Real.sqrt 32 * N)) := le_mul_of_one_le_left (by positivity) hD
          _ = R := by dsimp only [R, c]; ring
  have hsum (l : List (List (Fin 2))) (f : List (Fin 2) → ℝ) (hf : ∀ w, 0 ≤ f w) :
      ENNReal.ofReal (l.map f).sum = (l.map fun w => ENNReal.ofReal (f w)).sum := by
    induction l with
    | nil => simp
    | cons w l ih =>
      have hl : 0 ≤ (l.map f).sum := List.sum_nonneg fun _ hr => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr
        exact hf u
      simp only [List.map_cons, List.sum_cons, ENNReal.ofReal_add (hf w) hl, ih]
  have hFwords (j : ℕ) (hj : j ≤ m) (z : Torus2) :
      ((covariantDerivativeWords j).map fun w =>
        ‖covariantDerivativeWord S.bracket (B t) (fun y => G t y 0 1) w z‖).sum ≤
        K * R ^ (j + 2) := by
    cases j with
    | zero =>
      have hpoint := (le_iSup (fun y : Torus2 => ENNReal.ofReal (twoFormNorm (G t y))) z).trans
        (iSup_twoFormNorm_curvature_le_inv_mul_curvNorm S hB ht₀)
      have hbound : ‖G t z 0 1‖ ≤ t⁻¹ * F := by
        have h : ENNReal.ofReal ‖G t z 0 1‖ ≤ ENNReal.ofReal (t⁻¹ * F) := by
          change ENNReal.ofReal ‖curvature S (B t) z 0 1‖ ≤ _
          rw [← twoFormNorm_curvature_eq_norm, ENNReal.ofReal_mul (inv_nonneg.mpr ht₀.1.le)]
          exact hpoint.trans (mul_le_mul_of_nonneg_left (hnorm 0 (by decide)) zero_le)
        rwa [ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr ht₀.1.le) hF₀)] at h
      have hscale := hcurvScale 0
      simp only [pow_zero, mul_one, zero_add, inv_pow, Real.sq_sqrt ht₀.1.le] at hscale
      simpa only [covariantDerivativeWords, covariantDerivativeWord, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, zero_add] using
        hbound.trans ((mul_comm _ _).le.trans (hscale.trans
          (le_mul_of_one_le_left (pow_nonneg hR.le _) hK)))
    | succ k =>
      let f := fun w =>
        ‖covariantDerivativeWord S.bracket (B t) (fun y => G t y 0 1) w z‖
      let Q := t ^ (-(1 + ((k + 1 : ℕ) : ℝ) / 2))
      have hQ₀ : 0 ≤ Q := Real.rpow_nonneg ht₀.1.le _
      have hQ : Q = ((Real.sqrt t)⁻¹) ^ (k + 1 + 2) := by
        dsimp only [Q]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht₀.1.le, ← Real.rpow_mul_natCast ht₀.1.le]
        congr 1
        push_cast
        ring
      have hsumBound : ENNReal.ofReal ((covariantDerivativeWords (k + 1)).map f).sum ≤
          ENNReal.ofReal (K * (F * (1 + F) ^ (k + 1) * Q)) := by
        rw [hsum _ f (fun _ => norm_nonneg _), ENNReal.ofReal_mul hK₀,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hF₀,
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one hF₀,
          ENNReal.ofReal_one, ← mul_assoc, ← mul_assoc]
        refine (List.sum_le_sum fun w _ => ?_).trans ((hcurvature k hT hsmall hB ht₀).trans ?_)
        · dsimp only [f, G]
          rw [← twoFormNorm_twoFormDerivativeWord_curvature S B w t z]
          exact le_iSup (fun y : Torus2 =>
            ENNReal.ofReal (twoFormNorm (twoFormDerivativeWord S B G w t y))) z
        · gcongr
          · exact hCFle k (by omega)
          · exact hnorm 0 (by decide)
          · exact hnorm (k + 1 - 1) (by omega)
      have hreal := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp hsumBound
      rw [ENNReal.toReal_ofReal (by positivity), hQ] at hreal
      exact hreal.trans (mul_le_mul_of_nonneg_left (hcurvScale (k + 1)) hK₀)
  have h := hwords hB hs (hst.trans_le ht.2)
    (isClassicalSolOn_Icc_of_Ioc_linearEvolution hv hs le_rfl) ⟨hst, ht.2⟩
    hK₀ (mul_nonneg hCW.le hM₀) hR hFwords hV x
  refine h.trans_eq ?_
  dsimp only [R, F, G]
  rw [mul_pow]
  ring

end BlocksSlab

section BlocksCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (L8704–8708, L8726–8732): apply the uncut word bound on the cutoff slab.
`isParabolicC10On_of_contDiffOn` opens `solBlockNorm`. Smooth cutoff derivatives vanish
off `[N⁻²/16,16N⁻²]`, by local equality with zero (including relative endpoints of the solution
interval). On the slab, `norm_spaceTimeDerivativeWord_smul_le` and
`exists_abs_iteratedDeriv_dyadicCutoffN_le` absorb the removed time letters at cost `N^{2j}`.
Use a finite maximum over orders and cutoff derivative indices, and take the base slice bound
to be the real value of its finite spatial supremum (compactness and smoothness at `s > 0`).
The resulting factor `(1+𝓕_{T,100})^m` is bounded by `lossFactor` for `m ≤ 10`
using `one_le_gronwallFactor`. Finally, `t^{−η/2} ≤ 16^{−η/2} N^η` for `η ≤ 0`.
All ENNReal coefficients in this argument are finite under `lossFactor ≠ ⊤`.
Proof note: true. `0 < T` follows from `hs`; `F_{T,100} ≠ ⊤` from `Λ ≠ ⊤` and
`1 ≤ gronwallFactor`; `ofReal ((1 + F.toReal) ^ m) ≤ Λ` for `m ≤ 10` (third summand `≥ 0`, so the
constant is uniform in `C₀ ≥ 0` and `ϰ`). Simplest support argument: no local-equality step is
needed. `norm_spaceTimeDerivativeWord_smul_le` holds at every `t ∈ Ioc 0 T` (relative endpoint
`T` included). `iteratedDeriv j (dyadicCutoffN χ N) t = 0` whenever `N² t ∉ [1/16, 16]`. This
follows from `iteratedDeriv_comp_const_mul` and the vanishing of `χ^{(j)}` off `Icc (1/16) 16`,
by closure of the support of `χ^{(j)}`. So each word term is `0` off the slab. On the slab
`[N⁻²/16, min T (16N⁻²)]` combine the bound of
`exists_sum_norm_spaceTimeDerivativeWord_le_dyadic_slab`,
`exists_abs_iteratedDeriv_dyadicCutoffN_le`, `t^{-η/2} ≤ 16^{-η/2} N^η` (`-η/2 ≥ 0`) and
`N^{α-m} N^m = N^α`. `M := (⨆ x, ofReal ‖v s x‖).toReal`, finite by continuity of `v s` on the
compact torus (`hv.1` + `continuous_of_continuous_comp_torusProj`), and
`ofReal M = ⨆ …`. `⊤ * 0` cannot occur: every factor on the right is finite and `lossFactor ≥ 1`.
Expect 130–200 lines. -/
theorem exists_solBlockNorm_dyadicCutoff_smul_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) {α η : ℝ} (hη : η ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {C₀ ϰ T N : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {v : ℝ → Torus2 → E},
      0 ≤ C₀ → 0 < N → T ≤ 1 / 128 → (N ^ 2)⁻¹ / 32 ∈ Ioc 0 T →
      IsYMFlowOn S (Ioc 0 T) B → lossFactor S C₀ ϰ T B ≠ ⊤ →
      IsClassicalSolOn (fun r => covLap act (B r)) (Ioc 0 T) v →
      solBlockNorm act B T α η N (fun t x => dyadicCutoffN χ N t • v t x) ≤
        ENNReal.ofReal C * lossFactor S C₀ ϰ T B * ENNReal.ofReal (N ^ (α + η)) *
          (⨆ x : Torus2, ENNReal.ofReal ‖v ((N ^ 2)⁻¹ / 32) x‖) := by
  classical
  choose A hA hwords using fun m : Fin 11 =>
    exists_sum_norm_spaceTimeDerivativeWord_le_dyadic_slab S act hact hskew
      (Nat.le_of_lt_succ m.isLt)
  choose D hD hderiv using fun j => exists_abs_iteratedDeriv_dyadicCutoffN_le hχ j
  let A₀ := 1 + ∑ m : Fin 11, A m
  let D₀ := 1 + ∑ j ∈ Finset.range 11, D j
  let K (w : List (Option (Fin 2))) := (2 : ℝ) ^ w.length * 11 * (D₀ * A₀) * 16 ^ (-η / 2)
  let C (m : Fin 11) := ((spaceTimeWords m).map K).sum
  have hA₀ (m : Fin 11) : A m ≤ A₀ :=
    (Finset.single_le_sum (fun i _ => (hA i).le) (Finset.mem_univ m)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hD₀ (j : ℕ) (hj : j < 11) : D j ≤ D₀ :=
    (Finset.single_le_sum (fun i _ => hD i) (Finset.mem_range.mpr hj)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hApos : 0 ≤ A₀ := (hA 0).le.trans (hA₀ 0)
  have hDpos : 0 ≤ D₀ := (hD 0).trans (hD₀ 0 (by decide))
  have hK (w) : 0 ≤ K w := by dsimp only [K]; positivity
  have hC (m : Fin 11) : 0 ≤ C m := List.sum_nonneg fun _ hu => by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
    exact hK w
  refine ⟨1 + ∑ m : Fin 11, C m, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun m _ => hC m)
  intro C₀ ϰ T N B v hC₀ hN hsmall hs hB hΛ hv
  let s := (N ^ 2)⁻¹ / 32
  let L := ⨆ x : Torus2, ENNReal.ofReal ‖v s x‖
  let M := L.toReal
  let G := fun t => curvature S (B t)
  let F := (curvNorm S B G 0 T 100).toReal
  let Λ := lossFactor S C₀ ϰ T B
  have hT : 0 < T := hs.1.trans_le hs.2
  let slice : C(Torus2, E) := ⟨v s, continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hv.1 hs).continuous⟩
  have hL : L ≠ ⊤ :=
    ((iSup_le fun x => ENNReal.ofReal_le_ofReal (slice.norm_coe_le_norm x)).trans_lt
      ENNReal.ofReal_lt_top).ne
  have hM₀ : 0 ≤ M := ENNReal.toReal_nonneg
  have hM : ENNReal.ofReal M = L := ENNReal.ofReal_toReal hL
  have hslice (x : Torus2) : ‖v s x‖ ≤ M :=
    (ENNReal.ofReal_le_iff_le_toReal hL).mp (le_iSup (fun y => ENNReal.ofReal ‖v s y‖) x)
  have hFpow (m : ℕ) (hm : m ≤ 100) : (1 + curvNorm S B G 0 T 100) ^ m ≤ Λ := by
    calc
      _ ≤ (1 + curvNorm S B G 0 T 100) ^ (100 : ℕ) := pow_le_pow_right₀ le_self_add hm
      _ ≤ Λ := by
        dsimp only [Λ, lossFactor]
        exact (pow_le_pow_left₀ zero_le le_self_add _).trans
          (le_mul_of_one_le_left zero_le (one_le_gronwallFactor hC₀ G 0 T))
  have hFfin : curvNorm S B G 0 T 100 ≠ ⊤ :=
    ((le_add_self.trans (by simpa only [pow_one] using hFpow 1 (by decide))).trans_lt
      hΛ.lt_top).ne
  have hF₀ : 0 ≤ F := ENNReal.toReal_nonneg
  have hFΛ (m : ℕ) (hm : m ≤ 10) : ENNReal.ofReal ((1 + F) ^ m) ≤ Λ := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one hF₀,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal hFfin]
    exact hFpow m (by omega)
  let g := dyadicCutoffN χ N
  let φ := fun t x => g t • v t x
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hχ.1.comp (contDiff_const.mul contDiff_id)
  have hφ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => φ p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ) := (hg.comp contDiff_fst).contDiffOn.smul hv.1
  have hsupport (j : ℕ) : tsupport (iteratedDeriv j χ) ⊆ Icc (1 / 16 : ℝ) 16 := by
    induction j with
    | zero =>
      rw [iteratedDeriv_zero, tsupport]
      exact closure_minimal hχ.2.2.1 isClosed_Icc
    | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
  have hzero (j : ℕ) {t : ℝ} (hoff : N ^ 2 * t ∉ Icc (1 / 16 : ℝ) 16) :
      iteratedDeriv j g t = 0 := by
    change iteratedDeriv j (fun r => χ (N ^ 2 * r)) t = 0
    rw [iteratedDeriv_comp_const_mul (hχ.1.of_le (by simp))]
    have h := Function.notMem_support.mp (fun hmem => hoff (hsupport j (subset_closure hmem)))
    simp only [h, mul_zero]
  have hword (m : Fin 11) (w : List (Option (Fin 2))) (hw : w ∈ spaceTimeWords m) :
      ENNReal.ofReal (N ^ (α - (m : ℕ))) * weightedWordSup act B T η φ w ≤
        ENNReal.ofReal (K w) * (Λ * ENNReal.ofReal (N ^ (α + η)) * L) := by
    simp only [weightedWordSup, ENNReal.mul_iSup]
    refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
    have hleibniz := norm_spaceTimeDerivativeWord_smul_le act hB.1 hv.1 hg w ht x
    rw [(mem_spaceTimeWords_iff _ _).mp hw] at hleibniz
    by_cases htχ : N ^ 2 * t ∈ Icc (1 / 16 : ℝ) 16
    · have hslab : t ∈ Icc ((N ^ 2)⁻¹ / 16) T := by
        rw [show (N ^ 2)⁻¹ / 16 = (1 / 16) / N ^ 2 by ring]
        refine ⟨(div_le_iff₀ (sq_pos_of_pos hN)).2 ?_, ht.2⟩
        simpa only [mul_comm t] using htχ.1
      have hupper : t ≤ 16 / N ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hN)).2 (by simpa only [mul_comm t] using htχ.2)
      have hweight : t ^ (-η / 2) ≤ (16 : ℝ) ^ (-η / 2) * N ^ η := by
        refine (Real.rpow_le_rpow ht.1.le hupper (by linarith)).trans_eq ?_
        rw [Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hN.le 2,
          div_eq_mul_inv, ← Real.rpow_neg hN.le]
        congr 2
        push_cast
        ring
      have hterm (j : ℕ) (hj : j ∈ Finset.range ((m : ℕ) / 2 + 1)) :
          |iteratedDeriv j g t| * ((spaceTimeWords ((m : ℕ) - 2 * j)).map fun u =>
            ‖spaceTimeDerivativeWord act B T v u t x‖).sum ≤
              (D₀ * A₀) * (N ^ (m : ℕ) * (1 + F) ^ (m : ℕ)) * M := by
        have hj' := Finset.mem_range.mp hj
        have hm : (m : ℕ) ≤ 10 := Nat.le_of_lt_succ m.isLt
        let k : Fin 11 := ⟨(m : ℕ) - 2 * j, by omega⟩
        have hder := (hderiv j N t).trans
          (mul_le_mul_of_nonneg_right (hD₀ j (by omega)) (by positivity))
        have hun := (hwords k hN hT hsmall hB hFfin hv hslab hslice x).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hA₀ k) hM₀) (by positivity))
        have hscale : (N ^ 2) ^ j * (N * (1 + F)) ^ (m.val - 2 * j) ≤
            N ^ m.val * (1 + F) ^ m.val := by
          rw [← pow_mul, mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega))
            (by positivity)
        calc
          _ ≤ (D₀ * (N ^ 2) ^ j) * (A₀ * M * (N * (1 + F)) ^ (m.val - 2 * j)) :=
            mul_le_mul hder hun (List.sum_nonneg fun _ hu => by
              obtain ⟨u, _, rfl⟩ := List.mem_map.mp hu
              exact norm_nonneg _) (by positivity)
          _ = (D₀ * A₀) * ((N ^ 2) ^ j * (N * (1 + F)) ^ (m.val - 2 * j)) * M := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hscale (by positivity)) hM₀
      have hnorm : ‖spaceTimeDerivativeWord act B T φ w t x‖ ≤
          2 ^ w.length * (11 * ((D₀ * A₀) * (N ^ (m : ℕ) * (1 + F) ^ (m : ℕ)) * M)) := by
        refine hleibniz.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (m : ℕ) / 2 + 1 ≤ 11 by omega))
          (by positivity)
      have hNpow : N ^ (α - (m : ℕ)) * N ^ (m : ℕ) * N ^ η = N ^ (α + η) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hN, ← Real.rpow_add hN]
        congr 1
        ring
      have hreal : N ^ (α - (m : ℕ)) * (t ^ (-η / 2) *
          ‖spaceTimeDerivativeWord act B T φ w t x‖) ≤
            K w * (1 + F) ^ (m : ℕ) * N ^ (α + η) * M := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul hweight hnorm (norm_nonneg _)
          (by positivity)) (by positivity)).trans_eq ?_
        rw [← hNpow]
        dsimp only [K]
        ring
      calc
        _ ≤ ENNReal.ofReal (K w * (1 + F) ^ (m : ℕ) * N ^ (α + η) * M) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _)]
          exact ENNReal.ofReal_le_ofReal hreal
        _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (hK w), hM]
          simp only [mul_assoc]
          exact mul_le_mul_right (mul_le_mul_left (hFΛ m (Nat.le_of_lt_succ m.isLt)) _) _
    · have hz : ‖spaceTimeDerivativeWord act B T φ w t x‖ = 0 := by
        apply le_antisymm _ (norm_nonneg _)
        simpa only [hzero _ htχ, abs_zero, zero_mul, Finset.sum_const_zero, mul_zero] using hleibniz
      rw [← ofReal_norm, hz, ENNReal.ofReal_zero, mul_zero, mul_zero]
      exact zero_le
  have hsum (l : List (List (Option (Fin 2)))) :
      ENNReal.ofReal (l.map K).sum = (l.map fun w => ENNReal.ofReal (K w)).sum := by
    induction l with
    | nil => simp
    | cons w l ih =>
      have hnonneg : 0 ≤ (l.map K).sum := List.sum_nonneg fun _ hu => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hu
        exact hK u
      simp only [List.map_cons, List.sum_cons, ENNReal.ofReal_add (hK w) hnonneg, ih]
  rw [solBlockNorm, ite_eq_left (isParabolicC10On_of_contDiffOn act hB.1 hφ)]
  refine iSup_le fun m => ?_
  rw [weightedSpaceTimeSup, ← List.sum_map_mul_left]
  refine (List.sum_le_sum fun w hw => hword m w hw).trans ?_
  rw [List.sum_map_mul_right, ← hsum]
  have hCm : C m ≤ 1 + ∑ k : Fin 11, C k :=
    (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ m)).trans
      (le_add_of_nonneg_left zero_le_one)
  simp only [mul_assoc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hCm) _

end BlocksCutoff

end YangMillsGlobal

end
