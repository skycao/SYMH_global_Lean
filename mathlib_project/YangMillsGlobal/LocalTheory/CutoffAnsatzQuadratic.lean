/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section8.CutoffEnhancedAnsatz
public import YangMillsGlobal.Frozen.Section8.LocalRemY
public import YangMillsGlobal.Frozen.Section8.LocalUnknownsZero
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.Frozen.Section8.RemainderPairProduct

import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.LocalTheory.LocalMap
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Stochastic.CylindricalDyadicIntegralConvergence
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator

/-! # The quadratic identity for the concrete cutoff ansatz -/

public section

open Filter MeasureTheory Set
open scoped TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

section LinearSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem pathwiseResponse_eq_zero_on_source (w : ℝ → TestDual E)
    (K : ℝ → Torus2 → E →L[ℝ] E) {t : ℝ}
    (hK : ∀ s ∈ Icc 0 t, ∀ y, K s y = 0) :
    pathwiseResponse w K t = 0 := by
  by_cases ht : 0 < t
  · rw [pathwiseResponse, ite_eq_left ht]
    apply Tendsto.limUnder_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioc_mem_nhdsGT ht] with r hr
    rw [noisePathIntegral_eq_of_zero_upper_strip w K le_rfl hr.2
      (fun s hs y => hK s ⟨hr.1.le.trans hs.1, hs.2⟩ y)]
    simp [noisePathIntegral]
  · simp [pathwiseResponse, ht]

private theorem cutoffLinearBlock_eq_zero_short (K : Kernel E) (w : ℝ → TestDual E)
    (χ : ℝ → ℝ) {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (m j : ℕ)
    {t : ℝ} (ht : t ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2) (x : Torus2) :
    cutoffLinearBlock K χ ρ w m j t x = 0 := by
  unfold cutoffLinearBlock
  apply pathwiseResponse_eq_zero_on_source
  intro s hs y
  rw [rhoEps_eq_zero_of_mem_Icc_lag hρ (by positivity)
    ⟨sub_nonneg.mpr hs.2, (sub_le_self _ hs.1).trans ht⟩, zero_smul]

private theorem cutoffLinearBlock_cap (K : Kernel E) (w : ℝ → TestDual E)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass) (m : ℕ) :
    (fun j => if j ≤ m + 1 then cutoffLinearBlock K χ ρ w m j else 0) =
      cutoffLinearBlock K χ ρ w m := by
  funext j t x
  by_cases hj : j ≤ m + 1
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj]
    symm
    unfold cutoffLinearBlock
    apply pathwiseResponse_eq_zero_on_source
    intro s _ y
    rw [show ((2 : ℝ) ^ m)⁻¹ = (1 / 2 : ℝ) ^ m by rw [← inv_pow, one_div],
      ← lagLocalizedCovariantHeatKernel_eq_rhoEps_smul_dyadicKernel]
    exact congrFun (congrFun (lagLocalizedCovariantHeatKernel_dyadic_eq_zero
      K hρ hχ.2.2.1 (by omega : m + 2 ≤ j) t x) s) y

end LinearSupport

private theorem makeEnhancedData_cutoffAnsatz_eq (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) (ϰ T : ℝ) {χ ρ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (q p' : Kernel Conn) (p : Kernel V) (w : ℝ → TestDual Y) (m : ℕ) :
    (makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m
      (cutoffEnhancedAnsatz S B T χ ρ q p w m)).ansatz =
      cutoffEnhancedAnsatz S B T χ ρ q p w m := by
  simp only [makeEnhancedData, cutoffEnhancedAnsatz, cutoffLinearConn, cutoffLinearHiggs,
    cutoffLinearBlock_cap _ _ hχ hρ]

private theorem quadratic_kernel_source_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel E} {T t : ℝ}
    (hK : IsFundamentalSolOn A T K) (ht : t ≤ T) (x : Torus2) :
    ContinuousOn (fun z : ℝ × Torus2 => K z.1 z.2 t x) (Ioo 0 t ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  apply continuousOn_torus_slab_of_lift (f := fun z => K z.1 z.2 t (torusProj ξ))
  let lift (z : ℝ × (Fin 2 → ℝ)) := (z.1, z.2, t, ξ)
  have hLift : Continuous lift := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  exact hK.1.continuousOn.comp hLift.continuousOn (fun _ hz => ⟨hz.1.1, hz.1.2, ht⟩)

private theorem integrableOn_dyadic_of_short_support
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Kernel E} {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) {N a T t : ℝ} (hN : 0 < N)
    (ha : 0 < a) (ht : t ≤ T) {x : Torus2} {F : ℝ → Torus2 → E}
    (hK : ContinuousOn (fun z : ℝ × Torus2 => K z.1 z.2 t x) (Ioo 0 t ×ˢ univ))
    (hF : ContinuousOn (Function.uncurry F) (Icc a T ×ˢ univ))
    (hF₀ : ∀ s ≤ a, ∀ y, F s y = 0) :
    IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (F z.1 z.2))
      (Ioo 0 t ×ˢ univ) := by
  let δ : ℝ := (1 / 16) / N ^ 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let C := Icc a (t - δ) ×ˢ (univ : Set Torus2)
  let G (z : ℝ × Torus2) := dyadicKernel K χ N t x z.1 z.2 (F z.1 z.2)
  have hC : IsCompact C := isCompact_Icc.prod isCompact_univ
  have hCK : C ⊆ Ioo 0 t ×ˢ univ := fun z hz =>
    ⟨⟨ha.trans_le hz.1.1, hz.1.2.trans_lt (sub_lt_self _ hδ)⟩, hz.2⟩
  have hCF : C ⊆ Icc a T ×ˢ univ := fun z hz =>
    ⟨⟨hz.1.1, (hz.1.2.trans (sub_le_self _ hδ.le)).trans ht⟩, hz.2⟩
  have hc : Continuous (fun z : ℝ × Torus2 => χ (N ^ 2 * (t - z.1))) :=
    hχ.1.continuous.comp ((continuous_const.sub continuous_fst).const_mul _)
  have hG : ContinuousOn G C := hc.continuousOn.smul ((hK.mono hCK).clm_apply (hF.mono hCF))
  have hi : Integrable (C.indicator G) volume :=
    (hG.integrableOn_compact hC).integrable_indicator hC.measurableSet
  refine hi.integrableOn.congr_fun (fun z _ => ?_) (measurableSet_Ioo.prod MeasurableSet.univ)
  by_cases hz : z ∈ C
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem hz]
    symm
    by_cases hs : z.1 ≤ a
    · simp [hF₀ _ hs]
    · have hs' : t - δ < z.1 :=
        lt_of_not_ge fun h => hz ⟨⟨le_of_not_ge hs, h⟩, mem_univ _⟩
      have hlag : t - z.1 < δ := by linarith
      have hχ₀ : χ (N ^ 2 * (t - z.1)) = 0 := by
        by_contra hne
        exact (not_lt_of_ge (hχ.2.2.1 hne).1)
          (by rw [mul_comm]; exact (lt_div_iff₀ (pow_pos hN _)).mp hlag)
      simp [dyadicKernel, dyadicCutoffN, hχ₀]

section QuadraticForcing

private noncomputable def quadraticConnForcing (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) (U : ℝ → Torus2 → Y) (s : ℝ) (y : Torus2) : Conn :=
  let d := fun i => covD (yAct S) (B s) i (U s) y
  WithLp.toLp 2 fun i : Fin 2 => ∑ k : Fin 2,
    ((2 : ℝ) • S.bracket ((U s y).fst k) ((d k).fst i) -
      S.bracket ((U s y).fst k) ((d i).fst k))

private noncomputable def quadraticCurrentForcing (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) (U : ℝ → Torus2 → Y) (s : ℝ) (y : Torus2) : Conn :=
  WithLp.toLp 2 fun i : Fin 2 => bil S ((U s y).snd ⊗ₜ[ℝ] (covD (yAct S) (B s) i (U s) y).snd)

private noncomputable def quadraticMixedForcing (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) (U : ℝ → Torus2 → Y) (s : ℝ) (y : Torus2) : V :=
  (2 : ℝ) • ∑ k : Fin 2, S.ρStar ((U s y).fst k) (covD (yAct S) (B s) k (U s) y).snd

private theorem continuousOn_quadraticForcings (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) (U : ℝ → Torus2 → Y) {I : Set (ℝ × Torus2)}
    (hB : ContinuousOn (Function.uncurry B) I)
    (hU : ContinuousOn (fun z : ℝ × Torus2 =>
      (U z.1 z.2, fun i : Fin 2 => torusPartial i (U z.1) z.2)) I) :
    ContinuousOn (Function.uncurry (quadraticConnForcing S B U)) I ∧
    ContinuousOn (Function.uncurry (quadraticCurrentForcing S B U)) I ∧
    ContinuousOn (Function.uncurry (quadraticMixedForcing S B U)) I := by
  let d (i : Fin 2) (s : ℝ) := covD (yAct S) (B s) i (U s)
  have hcoord {f : ℝ × Torus2 → Conn} (hf : ContinuousOn f I) (i : Fin 2) :
      ContinuousOn (fun z => f z i) I :=
    (PiLp.continuous_apply 2 _ i).comp_continuousOn hf
  have hd (i : Fin 2) : ContinuousOn (Function.uncurry (d i)) I := by
    have hpartial : ContinuousOn (fun z : ℝ × Torus2 => torusPartial i (U z.1) z.2) I :=
      (continuous_apply i).comp_continuousOn hU.snd
    exact hpartial.add ((yAct S).toContinuousBilinearMap.continuous₂.comp_continuousOn
      ((hcoord hB i).prodMk hU.fst))
  have hUConn (i : Fin 2) : ContinuousOn (fun z : ℝ × Torus2 => (U z.1 z.2).fst i) I :=
    hcoord ((WithLp.continuous_fst 2 Conn V).comp_continuousOn hU.fst) i
  have hdConn (i k : Fin 2) : ContinuousOn (fun z : ℝ × Torus2 => (d i z.1 z.2).fst k) I :=
    hcoord ((WithLp.continuous_fst 2 Conn V).comp_continuousOn (hd i)) k
  have hUHiggs : ContinuousOn (fun z : ℝ × Torus2 => (U z.1 z.2).snd) I :=
    (WithLp.continuous_snd 2 Conn V).comp_continuousOn hU.fst
  have hdHiggs (i : Fin 2) : ContinuousOn (fun z : ℝ × Torus2 => (d i z.1 z.2).snd) I :=
    (WithLp.continuous_snd 2 Conn V).comp_continuousOn (hd i)
  refine ⟨?_, ?_, ?_⟩
  · unfold Function.uncurry quadraticConnForcing
    apply (PiLp.continuous_toLp 2 _).comp_continuousOn
    refine continuousOn_pi.2 (fun i => continuousOn_finsetSum _ fun k _ => ?_)
    have hbr (l i : Fin 2) := S.bracket.toContinuousBilinearMap.continuous₂.comp_continuousOn
      ((hUConn k).prodMk (hdConn l i))
    exact ((hbr k i).const_smul (2 : ℝ)).sub (hbr i k)
  · unfold Function.uncurry quadraticCurrentForcing
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp_continuousOn
    refine continuousOn_pi.2 fun i => ?_
    let current : V →L[ℝ] V →L[ℝ] 𝔤 :=
      (TensorProduct.curry (bil S)).toContinuousBilinearMap
    refine (current.continuous₂.comp_continuousOn (hUHiggs.prodMk (hdHiggs i))).congr ?_
    intro z _
    rfl
  · unfold Function.uncurry quadraticMixedForcing
    refine (continuousOn_finsetSum _ fun k _ => ?_).const_smul (2 : ℝ)
    exact S.ρStar.toContinuousLinearMap.continuous₂.comp_continuousOn
      ((hUConn k).prodMk (hdHiggs k))

end QuadraticForcing

private theorem dyadicDuhamel_yKernel_add_forcings
    (q : Kernel Conn) (p : Kernel V) (χ : ℝ → ℝ) (N t : ℝ) (x : Torus2)
    (Fc Fh : ℝ → Torus2 → Conn) (Fm : ℝ → Torus2 → V)
    (hic : IntegrableOn (fun z : ℝ × Torus2 =>
      dyadicKernel q χ N t x z.1 z.2 (Fc z.1 z.2)) (Ioo 0 t ×ˢ univ))
    (hih : IntegrableOn (fun z : ℝ × Torus2 =>
      dyadicKernel q χ N t x z.1 z.2 (Fh z.1 z.2)) (Ioo 0 t ×ˢ univ))
    (him : IntegrableOn (fun z : ℝ × Torus2 =>
      dyadicKernel p χ N t x z.1 z.2 (Fm z.1 z.2)) (Ioo 0 t ×ˢ univ)) :
    yInl (dyadicDuhamel q χ N Fc t x + dyadicDuhamel q χ N Fh t x) +
      yInr (dyadicDuhamel p χ N Fm t x) =
    dyadicDuhamel (yKernel q p) χ N
      (fun s y => yInl ((Fc + Fh) s y) + yInr (Fm s y)) t x := by
  have hi : IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel (yKernel q p) χ N t x z.1 z.2
      (yInl ((Fc + Fh) z.1 z.2) + yInr (Fm z.1 z.2))) (Ioo 0 t ×ˢ univ) := by
    refine ((yInl.integrable_comp (hic.add hih)).add (yInr.integrable_comp him)).congr ?_
    refine Filter.Eventually.of_forall fun z => ?_
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change _ + 0 = dyadicCutoffN χ N (t - z.1) •
        (q z.1 z.2 t x (Fc z.1 z.2 + Fh z.1 z.2 + 0))
      rw [add_zero, add_zero, map_add, smul_add]
      rfl
    · change 0 + _ = dyadicCutoffN χ N (t - z.1) • (p z.1 z.2 t x (0 + Fm z.1 z.2))
      rw [zero_add, zero_add]
      rfl
  have hf := dyadicDuhamel_yKernel_fst q p χ N (Fc + Fh) Fm t x hi
  have hg := dyadicDuhamel_yKernel_snd q p χ N (Fc + Fh) Fm t x hi
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change _ + 0 = WithLp.fst _
    rw [add_zero, hf, dyadicDuhamel_add q χ N hic hih]
    rfl
  · change 0 + _ = WithLp.snd _
    rw [zero_add, hg]
    rfl

/-- Internal. The concrete quadratic blocks give the zero-unknown remainder in the
cutoff mild identity. Only continuity of the linear field and its first spatial
derivatives is needed, on the closed slab where the forcing can start. -/
theorem cutoffEnhancedAnsatz_quadratic_identity (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) {ϰ T : ℝ} {χ ρ : ℝ → ℝ}
    (q p' : Kernel Conn) (p : Kernel V) (w : ℝ → TestDual Y) (m : ℕ)
    (_hT : 0 < T) (_hShort : T ≤ 1 / 128)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (_hp' : IsCovHeatKernel (oneFormAct S.bracket) T B p')
    (hp : IsCovHeatKernel (higgsAct S) T B p)
    (hB : ContinuousOn (Function.uncurry B) (Icc ((((2 : ℝ) ^ m)⁻¹) ^ 2) T ×ˢ univ))
    (hL : ContinuousOn (fun z : ℝ × Torus2 =>
      (cutoffLinearSum T χ ρ q p w m z.1 z.2,
        fun i : Fin 2 => torusPartial i (cutoffLinearSum T χ ρ q p w m z.1) z.2))
      (Icc ((((2 : ℝ) ^ m)⁻¹) ^ 2) T ×ˢ univ)) :
    let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m
      (cutoffEnhancedAnsatz S B T χ ρ q p w m)
    let L := linSum T (m + 1) D.ansatz.linear
    ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc 0 T, ∀ x,
      localRemY D LocalUnknowns.zero j t x = dyadicDuhamel (yKernel q p) χ ((2 : ℝ) ^ j)
        (remainderPairProduct S B (fun _ => L) 0 0) t x := by
  intro D L j _ t ht x
  let a : ℝ := (((2 : ℝ) ^ m)⁻¹) ^ 2
  let N : ℝ := (2 : ℝ) ^ j
  let U := cutoffLinearSum T χ ρ q p w m
  have hcap : D.ansatz = cutoffEnhancedAnsatz S B T χ ρ q p w m :=
    makeEnhancedData_cutoffAnsatz_eq S B ϰ T hχ hρ q p' p w m
  have hsum : L = U := by
    change linSum T (m + 1) D.ansatz.linear = U
    rw [hcap]
    rfl
  have hU₀ (s : ℝ) (hs : s ≤ a) (y : Torus2) : U s y = 0 := by
    unfold U cutoffLinearSum linSum
    apply Finset.sum_eq_zero
    intro k _
    simp only [cutoffLinearConn, cutoffLinearHiggs,
      cutoffLinearBlock_eq_zero_short _ _ χ hρ m k hs y, map_zero, add_zero]
  let Fc := quadraticConnForcing S B U
  let Fh := quadraticCurrentForcing S B U
  let Fm := quadraticMixedForcing S B U
  obtain ⟨hc, hh, hm⟩ := continuousOn_quadraticForcings S B U hB hL
  have ha : 0 < a := by dsimp [a]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hqCont := quadratic_kernel_source_continuousOn hq ht.2 x
  have hpCont := quadratic_kernel_source_continuousOn hp ht.2 x
  have hic := integrableOn_dyadic_of_short_support hχ hN ha ht.2 hqCont hc (by
    intro s hs y
    simp [quadraticConnForcing, hU₀ s hs y, Pi.zero_def])
  have hih := integrableOn_dyadic_of_short_support hχ hN ha ht.2 hqCont hh (by
    intro s hs y
    simp [quadraticCurrentForcing, hU₀ s hs y, Pi.zero_def])
  have him := integrableOn_dyadic_of_short_support hχ hN ha ht.2 hpCont hm (by
    intro s hs y
    simp [quadraticMixedForcing, hU₀ s hs y])
  have hforce : remainderPairProduct S B (fun _ => U) 0 0 =
      fun s y => yInl ((Fc + Fh) s y) + yInr (Fm s y) := rfl
  rw [hsum, hforce]
  simp only [localRemY, hcap, LocalUnknowns.zero, Pi.zero_apply, add_zero, cutoffEnhancedAnsatz]
  change yInl (dyadicDuhamel q χ N Fc t x + dyadicDuhamel q χ N Fh t x) +
    yInr (dyadicDuhamel p χ N Fm t x) = _
  exact dyadicDuhamel_yKernel_add_forcings q p χ N t x Fc Fh Fm hic hih him

end YangMillsGlobal.Proofs

end
