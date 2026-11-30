/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.LocalTheory.LocalMap

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import YangMillsGlobal.LocalTheory.LocalSelfMapPower
import YangMillsGlobal.LocalTheory.NonlinearPower
import YangMillsGlobal.LocalTheory.NonlinearPowerAlgebra
import YangMillsGlobal.LocalTheory.NonlinearPowerRemainder
import YangMillsGlobal.LocalTheory.NonlinearPowerStochastic
import YangMillsGlobal.LocalTheory.ParacontrolledStructure
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Contraction of the local power row

The difference of the G8 cubic rows is estimated by separating the Wick quadratic,
mixed, and pure remainder terms.
Source: `Yang-Mills_Global.tex`, L8152–8189 and L10610.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₃" => (Y ⊗[ℝ] Y) ⊗[ℝ] Y
local notation "Blocks" => ℕ → ℝ → Torus2 → Y

private noncomputable def powerContraction_swap (L : Y₃ →ₗ[ℝ] Y) : Y₃ →ₗ[ℝ] Y :=
  L.comp (TensorProduct.map (TensorProduct.comm ℝ Y Y).toLinearMap (LinearMap.id))

private noncomputable def powerContraction_rotate (L : Y₃ →ₗ[ℝ] Y) : Y₃ →ₗ[ℝ] Y :=
  L.comp ((TensorProduct.comm ℝ Y (Y ⊗[ℝ] Y)).toLinearMap.comp
    (TensorProduct.assoc ℝ Y Y Y).toLinearMap)

private noncomputable def powerContraction_wick (σ : ℝ) (v : Y) : Y₃ :=
  let e := stdOrthonormalBasis ℝ Y
  (v ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] v -
    σ • ∑ b, ((e b ⊗ₜ[ℝ] e b) ⊗ₜ[ℝ] v + (e b ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] e b +
      (v ⊗ₜ[ℝ] e b) ⊗ₜ[ℝ] e b)

private theorem powerContraction_expansion (L : Y₃ →ₗ[ℝ] Y) (σ : ℝ) (g w w' : Y) :
    let d := w - w'
    let P₂ := g ⊗ₜ[ℝ] g - σ • noiseCovarianceTensor 𝔤 V
    let M := L + powerContraction_swap L + powerContraction_rotate L
    L (powerContraction_wick σ (g + w)) - L (powerContraction_wick σ (g + w')) =
      (L (P₂ ⊗ₜ[ℝ] d) + L (TensorProduct.rightComm ℝ Y Y Y (P₂ ⊗ₜ[ℝ] d)) +
        L ((TensorProduct.assoc ℝ Y Y Y).symm
          (TensorProduct.comm ℝ (Y ⊗[ℝ] Y) Y (P₂ ⊗ₜ[ℝ] d)))) +
      (M ((g ⊗ₜ[ℝ] d) ⊗ₜ[ℝ] w) + M ((g ⊗ₜ[ℝ] w') ⊗ₜ[ℝ] d)) +
      (L ((d ⊗ₜ[ℝ] w) ⊗ₜ[ℝ] w) +
        powerContraction_swap L ((d ⊗ₜ[ℝ] w') ⊗ₜ[ℝ] w) +
        powerContraction_rotate L ((d ⊗ₜ[ℝ] w') ⊗ₜ[ℝ] w')) := by
  have hexp (v : Y) := wickCubic_expand σ L g v 0
  dsimp only at hexp ⊢
  simp only [TensorProduct.zero_tmul, map_zero, sub_zero] at hexp
  change L (powerContraction_wick σ (g + _)) - L (powerContraction_wick σ (g + _)) = _
  rw [show L (powerContraction_wick σ (g + w)) = _ from hexp w,
    show L (powerContraction_wick σ (g + w')) = _ from hexp w']
  simp only [powerContraction_swap, powerContraction_rotate, LinearMap.add_apply,
    LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    LinearMap.id_apply, TensorProduct.assoc_tmul, TensorProduct.tmul_sub, TensorProduct.sub_tmul,
    map_sub]
  abel

private theorem powerContraction_pair_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ)
    (f : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (g : ℕ → ℝ → Torus2 → V) :
    solNorm (yAct S) B T α η (fun j t x => yInl (f j t x) + yInr (g j t x)) ≤
      solNorm (oneFormAct S.bracket) B T α η f + solNorm (higgsAct S) B T α η g := by
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  refine (solBlockNorm_add_le α η _ _ _).trans ?_
  rw [solBlockNorm_yInl, solBlockNorm_yInr]
  exact add_le_add ((solNorm_le_iff α η f).1 le_rfl j hj)
    ((solNorm_le_iff α η g).1 le_rfl j hj)

private theorem powerContraction_det_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V) :
    solNorm (yAct S) B T (5 * kappaOf ϰ) (-lambdaOf ϰ) (localDetY Sd hd) ≤
      detBlockSize S B T ϰ Sd hd := by
  refine (powerContraction_pair_le S B T _ _ Sd hd).trans ?_
  unfold detBlockSize
  apply List.le_sum_of_mem
  simp

omit [FiniteDimensional ℝ 𝔤] in
private theorem powerContraction_norm_shift {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {T α α' η η' : ℝ} (hT : T ≤ 1) (hα : α ≤ α') (hη : η ≤ η')
    (z : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η z ≤ solNorm act B T α' η' z := by
  refine (solNorm_le_iff α η z).2 fun j hj => ?_
  refine (solBlockNorm_mono_eta α _ _ hη hT).trans ?_
  refine (solBlockNorm_mono_alpha η' _ _ hα (one_le_pow₀ (by norm_num))).trans ?_
  exact (solNorm_le_iff α' η' z).1 le_rfl j hj

private theorem powerContraction_delta_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (hT : T ≤ 1) (hϰ : 0 ≤ ϰ)
    (D : EnhancedData 𝔤 V) (u u' : LocalUnknowns 𝔤 V) :
    solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ)
        (localRemY D u - localRemY D u') ≤
      ENNReal.ofReal 5 * localUnknownsDist S B T ϰ u u' := by
  let d := localUnknownsDist S B T ϰ u u'
  let α := 1 - reg1Of ϰ
  let η := -lambdaOf ϰ
  have hself : d ≤ d := le_rfl
  simp only [d, localUnknownsDist, max_le_iff, and_assoc] at hself
  obtain ⟨hw, hb, hx, hy, hh⟩ := hself
  have hη : η ≤ 0 := neg_nonpos.mpr (pow_nonneg hϰ _)
  have hreg₁ : 0 ≤ reg1Of ϰ := pow_nonneg hϰ _
  have hreg₂ : 0 ≤ reg2Of ϰ := pow_nonneg hϰ _
  have hα : α ≤ 1 + reg2Of ϰ := by dsimp [α]; linarith
  have hw' := (powerContraction_norm_shift _ B hT (le_refl α) hη _).trans hw
  have hb' := (powerContraction_norm_shift _ B hT (le_refl α) hη _).trans hb
  have hx' := (powerContraction_norm_shift _ B hT (le_refl α) hη _).trans hx
  have hy' := (powerContraction_norm_shift _ B hT hα (le_refl η) _).trans hy
  have hh' := (powerContraction_norm_shift _ B hT hα (le_refl η) _).trans hh
  have hsplit : localRemY D u - localRemY D u' =
      (fun j t x => yInl (((u.xWhite - u'.xWhite) + (u.xBlack - u'.xBlack) +
        (u.yConn - u'.yConn)) j t x) +
        yInr (((u.xHiggs - u'.xHiggs) + (u.yHiggs - u'.yHiggs)) j t x)) := by
    funext j t x
    simp only [localRemY, Pi.add_apply, Pi.sub_apply]
    rw [add_sub_add_comm, ← map_sub, ← map_sub]
    congr 1 <;> congr 1 <;> abel
  rw [hsplit]
  refine (powerContraction_pair_le S B T _ _ _ _).trans ?_
  have hc := (solNorm_add_le (act := oneFormAct S.bracket) (B := B) (T := T) _ _
      ((u.xWhite - u'.xWhite) + (u.xBlack - u'.xBlack)) (u.yConn - u'.yConn)).trans
    (add_le_add ((solNorm_add_le _ _ _ _).trans (add_le_add hw' hb')) hy')
  have hH := (solNorm_add_le (act := higgsAct S) (B := B) (T := T) _ _
    (u.xHiggs - u'.xHiggs) (u.yHiggs - u'.yHiggs)).trans (add_le_add hx' hh')
  refine (add_le_add hc hH).trans_eq ?_
  change d + d + d + (d + d) = ENNReal.ofReal 5 * d
  rw [show ENNReal.ofReal (5 : ℝ) = 5 by norm_num]
  ring

private theorem powerContraction_args_finite {T ϰ : ℝ} (hT : 0 < T) {ξ h R₁ R₂ : ℝ≥0∞}
    (hF : contractionFactor T ϰ ξ h R₁ R₂ ≠ ⊤) :
    ξ ≠ ⊤ ∧ h ≠ ⊤ ∧ R₁ ≠ ⊤ ∧ R₂ ≠ ⊤ := by
  have hpow (s : ℝ) : ENNReal.ofReal (T ^ s) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he <;> apply hF <;>
    simp [contractionFactor, he, ENNReal.mul_top, ENNReal.top_mul, hpow]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem powerContraction_nl_congr
    {act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {χ : ℝ → ℝ} {T α ν : ℝ}
    {f g : ℝ → Torus2 → Y} (h : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, f t x = g t x) :
    nlNorm act B K χ T α ν f = nlNorm act B K χ T α ν g := by
  have hae : Function.uncurry f =ᵐ[schauderCylinder T] Function.uncurry g := by
    rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
    exact h z.1 hz.1 z.2
  unfold nlNorm
  simp_rw [nlBlockNorm_congr_ae_cylinder act B K χ α ν _ hae]

private theorem powerContraction_duhamel_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (f g : ℝ → Torus2 → Y)
    (hf : nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) f ≠ ⊤)
    (hg : nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) g ≠ ⊤) :
    solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
        (blockDuhamel K χ f - blockDuhamel K χ g) ≤
      nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) (f - g) := by
  let α := -1 + reg2Of ϰ
  let η := -lambdaOf ϰ
  rw [show 1 + reg2Of ϰ = α + 2 by dsimp [α]; ring]
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  let N : ℝ := (2 : ℝ) ^ j
  have hF := integrableOn_of_nlBlockNorm_ne_top
    (ne_top_of_le_ne_top hf ((nlNorm_le_iff K χ α η f).1 le_rfl j hj))
  have hG := integrableOn_of_nlBlockNorm_ne_top
    (ne_top_of_le_ne_top hg ((nlNorm_le_iff K χ α η g).1 le_rfl j hj))
  have hsub (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      dyadicDuhamel K χ N f t x - dyadicDuhamel K χ N g t x =
        dyadicDuhamel K χ N (f - g) t x := by
    simp only [dyadicDuhamel, Pi.sub_apply, map_sub]
    exact (integral_sub (hF t ht x) (hG t ht x)).symm
  change solBlockNorm (yAct S) B T (α + 2) η N
    (fun t x => dyadicDuhamel K χ N f t x - dyadicDuhamel K χ N g t x) ≤ _
  rw [solBlockNorm_congr_Ioc _ _ _ (fun t ht => funext (hsub t ht))]
  refine le_trans ?_ ((nlNorm_le_iff K χ α η (f - g)).1 le_rfl j hj)
  by_cases h : nlBlockNorm (yAct S) B K χ T α η N (f - g) = ⊤
  · rw [h]
    exact le_top
  · rw [nlBlockNorm_eq_of_integrableOn K χ α η N (integrableOn_of_nlBlockNorm_ne_top h)]

private noncomputable def powerContraction_terms (L : Y₃ →ₗ[ℝ] Y) (σ : ℝ)
    (G w w' δ : ℝ → Torus2 → Y) : ℝ → Torus2 → Y :=
  let L₁ := powerContraction_swap L
  let L₂ := powerContraction_rotate L
  let M := L + L₁ + L₂
  let M' := M.comp (TensorProduct.rightComm ℝ Y Y Y).toLinearMap
  let fS : ℝ → Torus2 → Y := fun t x =>
    let P := (G t x ⊗ₜ[ℝ] G t x - σ • noiseCovarianceTensor 𝔤 V) ⊗ₜ[ℝ] δ t x
    L P + L (TensorProduct.rightComm ℝ Y Y Y P) +
      L ((TensorProduct.assoc ℝ Y Y Y).symm (TensorProduct.comm ℝ (Y ⊗[ℝ] Y) Y P))
  let fM : ℝ → Torus2 → Y := fun t x => M ((G t x ⊗ₜ[ℝ] δ t x) ⊗ₜ[ℝ] w t x)
  let fM' : ℝ → Torus2 → Y := fun t x => M' ((G t x ⊗ₜ[ℝ] δ t x) ⊗ₜ[ℝ] w' t x)
  let fC : ℝ → Torus2 → Y := fun t x => L ((δ t x ⊗ₜ[ℝ] w t x) ⊗ₜ[ℝ] w t x)
  let fC' : ℝ → Torus2 → Y := fun t x => L₁ ((δ t x ⊗ₜ[ℝ] w' t x) ⊗ₜ[ℝ] w t x)
  let fC'' : ℝ → Torus2 → Y := fun t x => L₂ ((δ t x ⊗ₜ[ℝ] w' t x) ⊗ₜ[ℝ] w' t x)
  fS + (fM + fM') + (fC + fC' + fC'')

private theorem powerContraction_terms_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ L : Y₃ →ₗ[ℝ] Y, ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {g Wd Wr Wr' Δ : Blocks} (σ : ℝ) (J : ℕ),
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernel (higgsAct S) T B p → IsCovHeatKernelCurv S S.bracket T B q →
          VanishesEarly T (1 / 16) Wd → VanishesEarly T (1 / 16) Wr →
          VanishesEarly T (1 / 16) Wr' → VanishesEarly T (1 / 16) Δ →
          let κ := kappaOf ϰ
          let η := -lambdaOf ϰ
          let β := 1 - reg1Of ϰ
          let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
          let Q := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
          let G := linSum T J g
          let P₂ : ℝ → Torus2 → Y ⊗[ℝ] Y :=
            fun t x => G t x ⊗ₜ[ℝ] G t x - σ • noiseCovarianceTensor 𝔤 V
          let U := modSolNorm (yAct S) B ϰ T (-κ) g
          let X := U + timeRegLrENorm T (-κ) (ENNReal.ofReal (rOf ϰ)) P₂ ^ (1 / 2 : ℝ) +
            timeRegLrENorm T (-3 * κ / 2) (ENNReal.ofReal (rOf ϰ))
              (fun t x => powerContraction_wick σ (G t x)) ^ (1 / 3 : ℝ)
          let Wn (Z : Blocks) := solNorm (yAct S) B T (5 * κ) η Wd +
            r * solNorm (yAct S) B T β η Z
          let f := powerContraction_terms L σ G (blockSum T (Wd + Wr)) (blockSum T (Wd + Wr'))
            (blockSum T Δ)
          nlNorm (yAct S) B (yKernel q p) χ T (-1 + reg2Of ϰ) η f ≤
            ENNReal.ofReal C * (Q * (r * solNorm (yAct S) B T β η Δ) *
              (max X (max (Wn Wr) (Wn Wr'))) ^ 2) := by
  filter_upwards [nlPowerStochastic_le S, nlPowerMixed_trilinear_le S,
    nlPowerCubic_trilinear_le S] with C₀ hStoch hMixed hCubic
  filter_upwards [hStoch, hMixed, hCubic] with ϰ hStoch hMixed hCubic
  intro L χ hχ
  let L₁ := powerContraction_swap L
  let L₂ := powerContraction_rotate L
  let M := L + L₁ + L₂
  let M' := M.comp (TensorProduct.rightComm ℝ Y Y Y).toLinearMap
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨Cs, hCs, boundStoch⟩ := hStoch L χ hχ (1 / 16) hc
  obtain ⟨Cm, hCm, boundMixed⟩ := hMixed M χ hχ (1 / 16) hc
  obtain ⟨Cm', hCm', boundMixed'⟩ := hMixed M' χ hχ (1 / 16) hc
  obtain ⟨Cc, hCc, boundCubic⟩ := hCubic L χ hχ
  obtain ⟨Cc', hCc', boundCubic'⟩ := hCubic L₁ χ hχ
  obtain ⟨Cc'', hCc'', boundCubic''⟩ := hCubic L₂ χ hχ
  let C := Cs + (Cm + Cm') + (Cc + Cc' + Cc'')
  have hC : 0 < C := add_pos (add_pos hCs (add_pos hCm hCm')) (add_pos (add_pos hCc hCc') hCc'')
  refine ⟨C, hC, ?_⟩
  intro T A₀ B p q g Wd Wr Wr' Δ σ J hT hTmax hFlow hLoss hp hq hWd hWr hWr' hΔ
    κ η β r Q G P₂ U X Wn f
  let K := yKernel q p
  let N := nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) η
  let w := blockSum T (Wd + Wr)
  let w' := blockSum T (Wd + Wr')
  let δ := blockSum T Δ
  let v := r * solNorm (yAct S) B T β η Δ
  let z := max X (max (Wn Wr) (Wn Wr'))
  have hU : U ≤ X := le_self_add.trans le_self_add
  have hXz : X ≤ z := le_max_left _ _
  have hWn : Wn Wr ≤ z := (le_max_left _ _).trans (le_max_right _ _)
  have hWn' : Wn Wr' ≤ z := (le_max_right _ _).trans (le_max_right _ _)
  have hzero (α η : ℝ) : solNorm (yAct S) B T α η (0 : Blocks) = 0 :=
    le_antisymm ((solNorm_le_iff α η _).2 fun j _ =>
      (solBlockNorm_zero α η ((2 : ℝ) ^ j)).le) bot_le
  have h0 : VanishesEarly T (1 / 16) (0 : Blocks) := fun _ _ _ _ _ => rfl
  let fS : ℝ → Torus2 → Y := fun t x =>
    let P := (G t x ⊗ₜ[ℝ] G t x - σ • noiseCovarianceTensor 𝔤 V) ⊗ₜ[ℝ] δ t x
    L P + L (TensorProduct.rightComm ℝ Y Y Y P) +
      L ((TensorProduct.assoc ℝ Y Y Y).symm (TensorProduct.comm ℝ (Y ⊗[ℝ] Y) Y P))
  let fM : ℝ → Torus2 → Y := fun t x => M ((G t x ⊗ₜ[ℝ] δ t x) ⊗ₜ[ℝ] w t x)
  let fM' : ℝ → Torus2 → Y := fun t x => M' ((G t x ⊗ₜ[ℝ] δ t x) ⊗ₜ[ℝ] w' t x)
  let fC : ℝ → Torus2 → Y := fun t x => L ((δ t x ⊗ₜ[ℝ] w t x) ⊗ₜ[ℝ] w t x)
  let fC' : ℝ → Torus2 → Y := fun t x => L₁ ((δ t x ⊗ₜ[ℝ] w' t x) ⊗ₜ[ℝ] w t x)
  let fC'' : ℝ → Torus2 → Y := fun t x => L₂ ((δ t x ⊗ₜ[ℝ] w' t x) ⊗ₜ[ℝ] w' t x)
  let H := Q * v * z ^ 2
  have hCompare {c Z₁ Z₂ : ℝ≥0∞} (h₁ : Z₁ ≤ z) (h₂ : Z₂ ≤ z) :
      c * Q * v * Z₁ * Z₂ ≤ c * H := by
    calc
      _ ≤ c * Q * v * z * z := mul_le_mul' (mul_le_mul' le_rfl h₁) h₂
      _ = _ := by dsimp only [H]; rw [pow_two]; ac_rfl
  have eS : N fS ≤ ENNReal.ofReal Cs * H := by
    have e : N fS ≤ ENNReal.ofReal Cs * Q * X ^ 2 * v := by
      simpa only [Pi.zero_apply, zero_add, hzero] using!
        (boundStoch (U := g) (Wd := 0) (Wr := Δ)
          σ J hT hTmax hFlow hLoss hp (Or.inl hq) h0 hΔ).2
    calc
      N fS ≤ _ := e
      _ = ENNReal.ofReal Cs * Q * v * X * X := by rw [pow_two]; ac_rfl
      _ ≤ _ := hCompare hXz hXz
  have eM : N fM ≤ ENNReal.ofReal Cm * H := by
    have e : N fM ≤ ENNReal.ofReal Cm * Q * U * v * Wn Wr := by
      simpa only [Pi.zero_apply, zero_add, hzero] using!
        boundMixed (U := g) (Wd₁ := 0) (Wr₁ := Δ) (Wd₂ := Wd) (Wr₂ := Wr)
          J hT hTmax hFlow hLoss hp (Or.inl hq) h0 hΔ hWd hWr
    calc
      N fM ≤ _ := e
      _ = ENNReal.ofReal Cm * Q * v * U * Wn Wr := by ac_rfl
      _ ≤ _ := hCompare (hU.trans hXz) hWn
  have eM' : N fM' ≤ ENNReal.ofReal Cm' * H := by
    have e : N fM' ≤ ENNReal.ofReal Cm' * Q * U * v * Wn Wr' := by
      simpa only [Pi.zero_apply, zero_add, hzero] using!
        boundMixed' (U := g) (Wd₁ := 0) (Wr₁ := Δ) (Wd₂ := Wd) (Wr₂ := Wr')
          J hT hTmax hFlow hLoss hp (Or.inl hq) h0 hΔ hWd hWr'
    calc
      N fM' ≤ _ := e
      _ = ENNReal.ofReal Cm' * Q * v * U * Wn Wr' := by ac_rfl
      _ ≤ _ := hCompare (hU.trans hXz) hWn'
  have eC : N fC ≤ ENNReal.ofReal Cc * H :=
    (boundCubic (Wr₀ := Δ) (Wd₁ := Wd) (Wr₁ := Wr) (Wd₂ := Wd) (Wr₂ := Wr)
      hT hTmax hFlow hLoss hp (Or.inl hq)).trans (hCompare hWn hWn)
  have eC' : N fC' ≤ ENNReal.ofReal Cc' * H :=
    (boundCubic' (Wr₀ := Δ) (Wd₁ := Wd) (Wr₁ := Wr') (Wd₂ := Wd) (Wr₂ := Wr)
      hT hTmax hFlow hLoss hp (Or.inl hq)).trans (hCompare hWn' hWn)
  have eC'' : N fC'' ≤ ENNReal.ofReal Cc'' * H :=
    (boundCubic'' (Wr₀ := Δ) (Wd₁ := Wd) (Wr₁ := Wr') (Wd₂ := Wd) (Wr₂ := Wr')
      hT hTmax hFlow hLoss hp (Or.inl hq)).trans (hCompare hWn' hWn')
  have hadd (a b : ℝ → Torus2 → Y) : N (a + b) ≤ N a + N b :=
    nlNorm_add_le K χ _ _ a b
  have hSum : N f ≤ ENNReal.ofReal C * H := by
    have hLeft := (hadd fS (fM + fM')).trans
      (add_le_add eS ((hadd fM fM').trans (add_le_add eM eM')))
    have hRight := (hadd (fC + fC') fC'').trans
      (add_le_add ((hadd fC fC').trans (add_le_add eC eC')) eC'')
    change N ((fS + (fM + fM')) + (fC + fC' + fC'')) ≤ _
    refine ((hadd (fS + (fM + fM')) (fC + fC' + fC'')).trans
      (add_le_add hLeft hRight)).trans_eq ?_
    dsimp only [C]
    rw [ENNReal.ofReal_add (add_nonneg hCs.le (add_nonneg hCm.le hCm'.le))
        (add_nonneg (add_nonneg hCc.le hCc'.le) hCc''.le),
      ENNReal.ofReal_add hCs.le (add_nonneg hCm.le hCm'.le),
      ENNReal.ofReal_add hCm.le hCm'.le, ENNReal.ofReal_add (add_nonneg hCc.le hCc'.le) hCc''.le,
      ENNReal.ofReal_add hCc.le hCc'.le]
    simp only [add_mul]
  exact hSum

/-- Internal (G8 contraction, L8155–8158, L8186–8188 and L10610). -/
theorem localMap_powerRow_contraction_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ} (m : ℕ)
          (input : EnhancedAnsatz 𝔤 V)
          (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
          (u u' : LocalUnknowns 𝔤 V) (R : ℝ≥0∞),
          R ≠ ⊤ →
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) input.linearConn →
          VanishesEarly T (1 / 16) input.linearHiggs →
          VanishesEarly T (1 / 16) input.quadraticConn →
          VanishesEarly T (1 / 16) input.quadraticHiggsCurrent →
          VanishesEarly T (1 / 16) input.quadraticMixed →
          VanishesEarly T (1 / 16) Sd → VanishesEarly T (1 / 16) hd →
          u ∈ localBall S B T ϰ R (1 / 16) → u' ∈ localBall S B T ϰ R (1 / 16) →
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
          let σ := sigmaSq ρ ε
          let K := yKernel q p
          let J := m + 1
          let g := D.ansatz.linear
          let W := localW Sd hd D u
          let W' := localW Sd hd D u'
          let Wd := localDetY Sd hd
          let uFun : ℝ → Torus2 → Y := fun t x => linSum T J g t x + blockSum T W t x
          let uFun' : ℝ → Torus2 → Y := fun t x => linSum T J g t x + blockSum T W' t x
          let sFun : ℝ → Torus2 → Y := blockSum T Wd
          let ξ := enhancedDataSize S B ϰ T D
          let h := detBlockSize S B T ϰ Sd hd
          let R₁ := remainderNorm S B T ϰ D u
          let R₂ := remainderNorm S B T ϰ D u'
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (blockDuhamel K χ (powerRowForcing S σ uFun sFun) -
                blockDuhamel K χ (powerRowForcing S σ uFun' sFun)) ≤
            ENNReal.ofReal C * contractionFactor T ϰ ξ h R₁ R₂ *
              localUnknownsDist S B T ϰ u u' := by
  filter_upwards [nlPower_trilinear_le S, powerContraction_terms_le S] with C₀ hPower hTerms
  filter_upwards [hPower, hTerms, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)]
    with ϰ hPower hTerms hϰ
  intro χ hχ
  let L : Y₃ →ₗ[ℝ] Y := ∑ i : Fin 4, localPowerTensorMap S i
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨_, _, boundPower⟩ := hPower L χ hχ (1 / 16) hc
  obtain ⟨C, hC, boundTerms⟩ := hTerms L χ hχ
  refine ⟨1 / 128, by norm_num, le_rfl, C * 5, mul_pos hC (by norm_num), ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u u' R hR _ hT hTmax hFlow hLoss hq _ hp
    _ _ hQc hQh hQm hSd hhd hu hu'
    D ε σ K J g W W' Wd uFun uFun' sFun ξ h R₁ R₂
  let d := localUnknownsDist S B T ϰ u u'
  let F := powerRowForcing S σ uFun sFun
  let F' := powerRowForcing S σ uFun' sFun
  let A := contractionFactor T ϰ ξ h R₁ R₂
  change solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
    (blockDuhamel K χ F - blockDuhamel K χ F') ≤ ENNReal.ofReal (C * 5) * A * d
  have hzero (α η : ℝ) : solNorm (yAct S) B T α η (0 : Blocks) = 0 :=
    le_antisymm ((solNorm_le_iff α η _).2 fun j _ =>
      (solBlockNorm_zero α η ((2 : ℝ) ^ j)).le) bot_le
  -- Separate distance zero before using the top value of the contraction factor.
  by_cases hd0 : d = 0
  · have heq := eq_of_localUnknownsDist_eq_zero S B hc hu hu' hd0
    have hFF' : F = F' := congrArg (fun v =>
      powerRowForcing S σ (fun t x =>
        linSum T J g t x + blockSum T (localW Sd hd D v) t x) sFun) heq
    simp only [hFF', sub_self, hzero, hd0, mul_zero, le_refl]
  by_cases hA : A = ⊤
  · rw [hA, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hC (by norm_num))),
      ENNReal.top_mul hd0]
    exact le_top
  obtain ⟨hξ, hh, hR₁, hR₂⟩ := powerContraction_args_finite hT hA
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  have hdFinite : d ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num) hR)
    (localUnknownsDist_le_two_mul_of_mem_localBall S B hu hu')
  let η := -lambdaOf ϰ
  let β := 1 - reg1Of ϰ
  let κ := kappaOf ϰ
  let N := nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) η
  let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  let Q := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let a := ENNReal.ofReal (T ^ ((1 / 2 : ℝ) - lambda1Of ϰ))
  let Wr := localRemY D u
  let Wr' := localRemY D u'
  let Δ := Wr - Wr'
  let δ := blockSum T Δ
  let G := linSum T J g
  let w := blockSum T W
  let w' := blockSum T W'
  let U := modSolNorm (yAct S) B ϰ T (-κ) g
  let P₂ : ℝ → Torus2 → Y ⊗[ℝ] Y := D.powerTwo
  let X := U + timeRegLrENorm T (-κ) (ENNReal.ofReal (rOf ϰ)) P₂ ^ (1 / 2 : ℝ) +
    timeRegLrENorm T (-3 * κ / 2) (ENNReal.ofReal (rOf ϰ)) D.powerThree ^ (1 / 3 : ℝ)
  let Wn (Z : Blocks) := solNorm (yAct S) B T (5 * κ) η Wd + r * solNorm (yAct S) B T β η Z
  let v := r * solNorm (yAct S) B T β η Δ
  let z := h + ξ + r * (R₁ + R₂)
  have hWd : VanishesEarly T (1 / 16) Wd := by
    intro j hj t ht he
    funext x
    simp [Wd, localDetY, hSd j hj t ht he, hhd j hj t ht he]
  have remSupport {u₀ : LocalUnknowns 𝔤 V} (hu₀ : u₀ ∈ localBall S B T ϰ R (1 / 16)) :
      VanishesEarly T (1 / 16) (localRemY D u₀) := by
    obtain ⟨_, hw, hb, hx, hy, hh⟩ := hu₀
    intro j hj t ht he
    have hs : ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨
        t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2 ∨ T < t := Or.inr (Or.inl he.le)
    funext x
    simp [localRemY, D, makeEnhancedData, hQc j hj t ht he, hQh j hj t ht he,
      hQm j hj t ht he, hw j t hs, hb j t hs, hx j t hs, hy j t hs, hh j t hs]
  have hWr : VanishesEarly T (1 / 16) Wr := remSupport hu
  have hWr' : VanishesEarly T (1 / 16) Wr' := remSupport hu'
  have hΔ : VanishesEarly T (1 / 16) Δ := by
    intro j hj t ht he
    simp only [Δ, Pi.sub_apply, hWr j hj t ht he, hWr' j hj t ht he, sub_self]
  have hX : X ≤ ξ := by
    dsimp only [X, U, ξ, enhancedDataSize, g, P₂, κ]
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    repeat' (first | exact le_rfl | apply le_add_right)
  have hDet : solNorm (yAct S) B T (5 * κ) η Wd ≤ h :=
    powerContraction_det_le S B T ϰ Sd hd
  have hRem (v₀ : LocalUnknowns 𝔤 V) :
      solNorm (yAct S) B T β η (localRemY D v₀) ≤ remainderNorm S B T ϰ D v₀ :=
    powerContraction_pair_le S B T _ _ _ _
  have hΔle := powerContraction_delta_le S B T ϰ hT₁ hϰ.1.le D u u'
  have hΔFinite : solNorm (yAct S) B T β η Δ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdFinite) hΔle
  have hV : v ≤ r * (ENNReal.ofReal 5 * d) := mul_le_mul' le_rfl hΔle
  have hZ (Z : Blocks) {R₀ : ℝ≥0∞} (hZ : solNorm (yAct S) B T β η Z ≤ R₀)
      (hR₀ : R₀ ≤ R₁ + R₂) : Wn Z ≤ z := by
    exact add_le_add (hDet.trans le_self_add) (mul_le_mul' le_rfl (hZ.trans hR₀))
  have hWn := hZ Wr (hRem u) le_self_add
  have hWn' := hZ Wr' (hRem u') le_add_self
  have hXz : X ≤ z := (hX.trans le_add_self).trans le_self_add
  have hz : z ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hh, hξ⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hR₁, hR₂⟩)⟩
  -- All rearrangements of the reconstructed blocks are on the positive-time cylinder.
  have hsum (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      δ t x = w t x - w' t x := by
    have hDetPos : 0 < 5 * κ := mul_pos (by norm_num) (pow_pos hϰ.1 _)
    have hβ : 0 < β := by
      change 0 < 1 - ϰ ^ (32 : ℕ)
      have hp : ϰ ^ (32 : ℕ) < 1 ^ (32 : ℕ) :=
        pow_lt_pow_left₀ (hϰ.2.trans (by norm_num)) hϰ.1.le (by decide)
      simpa using sub_pos.mpr hp
    have sd := (xStructure_weighted_reconstruction_summable (yAct S) hT hTmax hDetPos Wd
      (hDet.trans_lt (lt_top_iff_ne_top.mpr hh)) ht x).of_norm
    have sr' := (xStructure_weighted_reconstruction_summable (yAct S) hT hTmax hβ Wr'
      ((hRem u').trans_lt (lt_top_iff_ne_top.mpr hR₂)) ht x).of_norm
    have sδ := (xStructure_weighted_reconstruction_summable (yAct S) hT hTmax hβ Δ
      (lt_top_iff_ne_top.mpr hΔFinite) ht x).of_norm
    apply eq_sub_of_add_eq
    change (∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, Δ j t x) +
      (∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, (Wd j t x + Wr' j t x)) = _
    rw [← sδ.tsum_add (sd.add sr')]
    refine tsum_congr fun j => ?_
    change (Wr j t x - Wr' j t x) + (Wd j t x + Wr' j t x) = Wd j t x + Wr j t x
    abel
  have hForce (f : ℝ → Torus2 → Y) : powerRowForcing S σ f sFun = fun t x =>
      L (powerContraction_wick σ (f t x)) -
        L ((sFun t x ⊗ₜ[ℝ] sFun t x) ⊗ₜ[ℝ] sFun t x) := by
    rw [localPowerRow_eq_wickCubic]
    funext t x
    simp only [L, powerContraction_wick, LinearMap.sum_apply, Finset.sum_sub_distrib]
  -- The one-point bounds give the integrability guards for subtracting Duhamel blocks.
  have hp₀ (v₀ : LocalUnknowns 𝔤 V) (hv₀ : VanishesEarly T (1 / 16) (localRemY D v₀))
      (hWv₀ : Wn (localRemY D v₀) ≤ z) :
      N (powerRowForcing S σ (fun t x =>
        G t x + blockSum T (localW Sd hd D v₀) t x) sFun) ≠ ⊤ := by
    rw [hForce]
    have hb := boundPower (U := g) (Wd := Wd) (Wr := localRemY D v₀)
      σ J hT hTmax hFlow hLoss hp (Or.inl hq) hWd hv₀
    apply ne_top_of_le_ne_top _ hb
    have hx : X ≠ ⊤ := ne_top_of_le_ne_top hz hXz
    have hw : Wn (localRemY D v₀) ≠ ⊤ := ne_top_of_le_ne_top hz hWv₀
    have hr : r * solNorm (yAct S) B T β η (localRemY D v₀) ≠ ⊤ :=
      ne_top_of_le_ne_top hw le_add_self
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.add_ne_top.mpr ⟨hx, hr⟩))
      (ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨hx, hw⟩))
  let f := powerContraction_terms L σ G w w' δ
  have hDecomp : N (F - F') = N f := by
    apply powerContraction_nl_congr
    intro t ht x
    simp only [F, F', Pi.sub_apply, hForce, sub_sub_sub_cancel_right]
    change L (powerContraction_wick σ (G t x + w t x)) -
      L (powerContraction_wick σ (G t x + w' t x)) = f t x
    simpa only [f, powerContraction_terms, Pi.add_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.rightComm_tmul, hsum t ht x] using!
      powerContraction_expansion L σ (G t x) (w t x) (w' t x)
  let H := Q * v * z ^ 2
  have hSum : N f ≤ ENNReal.ofReal C * H := by
    have hb : N f ≤ ENNReal.ofReal C * (Q * v * (max X (max (Wn Wr) (Wn Wr'))) ^ 2) :=
      boundTerms (g := g) (Wd := Wd) (Wr := Wr) (Wr' := Wr') (Δ := Δ)
        σ J hT hTmax hFlow hLoss hp hq hWd hWr hWr' hΔ
    exact hb.trans (mul_le_mul' le_rfl
      (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hXz (max_le hWn hWn')) 2)))
  have hTime : Q ≤ a := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow_of_exponent_ge hT hT₁
    have hLambda : 0 ≤ lambda1Of ϰ := sq_nonneg ϰ
    linarith
  have hFactor : a * r * z ^ 2 ≤ A := by
    calc
      _ = 1 * a * r * z ^ 2 := by rw [one_mul]
      _ ≤ 3 * a * r * z ^ 2 := by gcongr; norm_num
      _ ≤ _ := by
        unfold A contractionFactor
        exact ((le_add_self : _ ≤ _ + 3 * a * r * z ^ 2).trans le_self_add).trans le_self_add
  calc
    _ ≤ N (F - F') := powerContraction_duhamel_le S B T ϰ K χ F F'
      (hp₀ u hWr hWn) (hp₀ u' hWr' hWn')
    _ = N f := hDecomp
    _ ≤ ENNReal.ofReal C * H := hSum
    _ ≤ ENNReal.ofReal C * (a * (r * (ENNReal.ofReal 5 * d)) * z ^ 2) :=
      mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hTime hV) le_rfl)
    _ = ENNReal.ofReal (C * 5) * (a * r * z ^ 2) * d := by
      rw [ENNReal.ofReal_mul hC.le]
      ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hFactor) le_rfl

end YangMillsGlobal.Proofs

end
