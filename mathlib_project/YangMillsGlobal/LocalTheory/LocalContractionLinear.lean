/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.LocalTheory.LocalMap

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.LocalMapRows
import YangMillsGlobal.LocalTheory.NonlinearCounterterm
import YangMillsGlobal.LocalTheory.NonlinearNonresonant
import YangMillsGlobal.LocalTheory.NonlinearStochasticLow
import YangMillsGlobal.LocalTheory.NonlinearTotalDerivative
import YangMillsGlobal.LocalTheory.NonlinearXTerms
import YangMillsGlobal.LocalTheory.NonlinearYHighHigh
import YangMillsGlobal.LocalTheory.ParacontrolledSpecific
import YangMillsGlobal.LocalTheory.ParacontrolledTensors
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Linear rows of the local contraction estimate

The X outputs and the linear Y rows satisfy the contraction bound in the local product distance.
Source: `Yang-Mills_Global.tex`, L8124–8189 and L10610.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Bilin" => Y →ₗ[ℝ] Y →ₗ[ℝ] Y

private noncomputable def contractionX_directionForcing (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y) (Q : Fin 2 → Bilin) (i : Fin 2) : ℝ → Torus2 → Y :=
  fun t x => ∑ k ∈ cappedScales T J, ∑ l ∈ lowScales T θ k,
    Q i (W l t x) (linDeriv S B g i k t x)

private theorem contractionX_forcings_eq_sum (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y) :
    let F := contractionX_directionForcing S B T θ J g W
    xWhiteForcing S B T θ J g W = (∑ i, F (specificWhite S) i) ∧
    xBlackForcing S B T θ J g W = (∑ i, F (specificBlack S) i) ∧
    xHiggsForcing S B T θ J g W = (∑ i, F (specificPhi S) i) := by
  classical
  have hsplit (Q : Fin 2 → Bilin) (t : ℝ) (x : Torus2) :
      (∑ i, contractionX_directionForcing S B T θ J g W Q i) t x =
        ∑ k ∈ cappedScales T J, ∑ l ∈ lowScales T θ k,
          ∑ i, Q i (W l t x) (linDeriv S B g i k t x) := by
    simp only [Finset.sum_apply, contractionX_directionForcing]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hslot (w : Y) (v : Fin 2 → Y) (a : Fin 2)
      (f : Y →ₗ[ℝ] Y →ₗ[ℝ] 𝔤) :
      (∑ i : Fin 2, ((if a = i then f else 0) w) (v i)) = f w (v a) := by
    have h (i : Fin 2) : ((if a = i then f else 0) w) (v i) =
        if i = a then f w (v a) else 0 := by
      by_cases hi : i = a
      · subst i
        simp
      · simp [hi, Ne.symm hi]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hExt {u v : Y} (hLie : ∀ i, specificLieSlot i u = specificLieSlot i v)
      (hHiggs : specificHiggsSlot u = specificHiggsSlot v) : u = v := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).injective
    exact Prod.ext (PiLp.ext hLie) hHiggs
  refine ⟨?_, ?_, ?_⟩
  · funext t x
    rw [hsplit]
    unfold xWhiteForcing
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    let w := W l t x
    let v := fun i => linDeriv S B g i k t x
    apply hExt
    · intro a
      change _ = specificLieSlot a (∑ i, specificWhite S i w (v i))
      simp only [map_sum, specificWhite, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificLieSlot (V := V) a (yInl z) = z a from fun _ => rfl,
        LinearMap.sub_apply, LinearMap.smul_apply, specificBracket_apply, Finset.sum_sub_distrib]
      rw [hslot]
      simp only [LinearMap.sum_apply, specificBracket_apply]
      rfl
    · change _ = specificHiggsSlot (∑ i, specificWhite S i w (v i))
      simp only [map_sum, specificWhite, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificHiggsSlot (V := V) (yInl z) = 0 from fun _ => rfl,
        Finset.sum_const_zero]
  · funext t x
    rw [hsplit]
    unfold xBlackForcing
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    let w := W l t x
    let v := fun i => linDeriv S B g i k t x
    apply hExt
    · intro a
      change _ = specificLieSlot a (∑ i, specificBlack S i w (v i))
      simp only [map_sum, specificBlack, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificLieSlot (V := V) a (yInl z) = z a from fun _ => rfl]
      rw [hslot, specificBil_apply]
    · change _ = specificHiggsSlot (∑ i, specificBlack S i w (v i))
      simp only [map_sum, specificBlack, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificHiggsSlot (V := V) (yInl z) = 0 from fun _ => rfl,
        Finset.sum_const_zero]
  · funext t x
    rw [hsplit]
    unfold xHiggsForcing
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [specificPhi, specificHiggs_apply, LinearMap.smul_apply, specificRho_apply]
    rw [← map_sum, ← Finset.smul_sum]

private theorem contractionX_solNorm_pair_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ)
    (v : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (w : ℕ → ℝ → Torus2 → V) :
    solNorm (yAct S) B T α η (fun j t x => yInl (v j t x) + yInr (w j t x)) ≤
      solNorm (oneFormAct S.bracket) B T α η v + solNorm (higgsAct S) B T α η w := by
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  refine (solBlockNorm_add_le α η ((2 : ℝ) ^ j)
    (fun t x => yInl (v j t x)) (fun t x => yInr (w j t x))).trans ?_
  rw [solBlockNorm_yInl, solBlockNorm_yInr]
  exact add_le_add ((solNorm_le_iff α η v).1 le_rfl j hj)
    ((solNorm_le_iff α η w).1 le_rfl j hj)

private theorem contractionX_args_finite {T ϰ : ℝ} (hT : 0 < T) {ξ h R R' : ℝ≥0∞}
    (hF : contractionFactor T ϰ ξ h R R' ≠ ⊤) :
    ξ ≠ ⊤ ∧ h ≠ ⊤ ∧ R ≠ ⊤ ∧ R' ≠ ⊤ := by
  have hpow (s : ℝ) : ENNReal.ofReal (T ^ s) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he <;> apply hF <;>
    simp [contractionFactor, he, ENNReal.mul_top, ENNReal.top_mul, hpow]

omit [FiniteDimensional ℝ 𝔤] in
private theorem contractionX_solNorm_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ) :
    solNorm act B T α η (0 : ℕ → ℝ → Torus2 → E) = 0 :=
  le_antisymm ((solNorm_le_iff α η _).2 fun j _ =>
    (solBlockNorm_zero α η ((2 : ℝ) ^ j)).le) bot_le

private theorem contractionX_dist_le_iff (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (u u' : LocalUnknowns 𝔤 V) (d : ℝ≥0∞) :
    localUnknownsDist S B T ϰ u u' ≤ d ↔
      solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 (u.xWhite - u'.xWhite) ≤ d ∧
      solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 (u.xBlack - u'.xBlack) ≤ d ∧
      solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0 (u.xHiggs - u'.xHiggs) ≤ d ∧
      solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (u.yConn - u'.yConn) ≤ d ∧
      solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (u.yHiggs - u'.yHiggs) ≤ d := by
  simp only [localUnknownsDist, max_le_iff, and_assoc]

omit [FiniteDimensional ℝ 𝔤] in
private theorem contractionX_norm_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {T α α' η η' : ℝ} (hT : T ≤ 1) (hα : α ≤ α') (hη : η ≤ η')
    (z : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η z ≤ solNorm act B T α' η' z := by
  refine (solNorm_le_iff α η z).2 fun j hj => ?_
  refine (solBlockNorm_mono_eta α _ _ hη hT).trans ?_
  refine (solBlockNorm_mono_alpha η' _ _ hα (one_le_pow₀ (by norm_num))).trans ?_
  exact (solNorm_le_iff α' η' z).1 le_rfl j hj

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem contractionX_delta_eq (D : EnhancedData 𝔤 V) (u u' : LocalUnknowns 𝔤 V) :
    localRemY D u - localRemY D u' =
      (fun j t x => yInl (((u.xWhite - u'.xWhite) + (u.xBlack - u'.xBlack) +
        (u.yConn - u'.yConn)) j t x) +
        yInr (((u.xHiggs - u'.xHiggs) + (u.yHiggs - u'.yHiggs)) j t x)) := by
  funext j t x
  simp only [localRemY, Pi.add_apply, Pi.sub_apply]
  rw [add_sub_add_comm, ← map_sub, ← map_sub]
  congr 1 <;> congr 1 <;> abel

private theorem contractionX_delta_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (hT : T ≤ 1) (hϰ : 0 ≤ ϰ)
    (D : EnhancedData 𝔤 V) (u u' : LocalUnknowns 𝔤 V) :
    solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ)
        (localRemY D u - localRemY D u') ≤
      ENNReal.ofReal 5 * localUnknownsDist S B T ϰ u u' := by
  let d := localUnknownsDist S B T ϰ u u'
  let α := 1 - reg1Of ϰ
  let η := -lambdaOf ϰ
  obtain ⟨hw, hb, hx, hy, hh⟩ := (contractionX_dist_le_iff S B T ϰ u u' d).mp le_rfl
  have hη : η ≤ 0 := neg_nonpos.mpr (pow_nonneg hϰ _)
  have hreg₁ : 0 ≤ reg1Of ϰ := pow_nonneg hϰ _
  have hreg₂ : 0 ≤ reg2Of ϰ := pow_nonneg hϰ _
  have hα : α ≤ 1 + reg2Of ϰ := by dsimp [α]; linarith
  have hw' := (contractionX_norm_shift _ B hT (le_refl α) hη _).trans hw
  have hb' := (contractionX_norm_shift _ B hT (le_refl α) hη _).trans hb
  have hx' := (contractionX_norm_shift _ B hT (le_refl α) hη _).trans hx
  have hy' := (contractionX_norm_shift _ B hT hα (le_refl η) _).trans hy
  have hh' := (contractionX_norm_shift _ B hT hα (le_refl η) _).trans hh
  rw [contractionX_delta_eq]
  refine (contractionX_solNorm_pair_le S B T _ _ _ _).trans ?_
  have hc := (solNorm_add_le (act := oneFormAct S.bracket) (B := B) (T := T) _ _
      ((u.xWhite - u'.xWhite) + (u.xBlack - u'.xBlack)) (u.yConn - u'.yConn)).trans
    (add_le_add ((solNorm_add_le _ _ _ _).trans (add_le_add hw' hb')) hy')
  have hH := (solNorm_add_le (act := higgsAct S) (B := B) (T := T) _ _
    (u.xHiggs - u'.xHiggs) (u.yHiggs - u'.yHiggs)).trans (add_le_add hx' hh')
  refine (add_le_add hc hH).trans_eq ?_
  change d + d + d + (d + d) = ENNReal.ofReal 5 * d
  rw [show (5 : ℝ) = 1 + 1 + 1 + (1 + 1) by norm_num]
  simp only [ENNReal.ofReal_add (by positivity : 0 ≤ (1 : ℝ) + 1 + 1)
      (by positivity : 0 ≤ (1 : ℝ) + 1),
    ENNReal.ofReal_add (by positivity : 0 ≤ (1 : ℝ) + 1) zero_le_one,
    ENNReal.ofReal_add zero_le_one zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]

private theorem contraction_dyadic_sub (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T)
    {j : ℕ} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) (x : Torus2)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (γ η : ℝ) (F F' : ℝ → Torus2 → Y)
    (hF : nlNorm (yAct S) B K χ T γ η F ≠ ⊤)
    (hF' : nlNorm (yAct S) B K χ T γ η F' ≠ ⊤) :
    dyadicDuhamel K χ ((2 : ℝ) ^ j) F t x - dyadicDuhamel K χ ((2 : ℝ) ^ j) F' t x =
      dyadicDuhamel K χ ((2 : ℝ) ^ j) (F - F') t x := by
  have h₁ := integrableOn_of_nlBlockNorm_ne_top
    (ne_top_of_le_ne_top hF ((nlNorm_le_iff K χ γ η F).1 le_rfl j hj)) t ht x
  have h₂ := integrableOn_of_nlBlockNorm_ne_top
    (ne_top_of_le_ne_top hF' ((nlNorm_le_iff K χ γ η F').1 le_rfl j hj)) t ht x
  simp only [dyadicDuhamel, Pi.sub_apply, map_sub, integral_sub h₁ h₂]

private theorem contraction_gain_le {T ϰ : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) :
    ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) ≤
      ENNReal.ofReal (T ^ ((1 / 2 : ℝ) - lambda1Of ϰ)) :=
  ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by
      have : 0 ≤ lambda1Of ϰ := sq_nonneg _
      linarith))

private theorem contraction_gain_le_product {T ϰ : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) :
    ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) ≤
      ENNReal.ofReal (T ^ (-lambda1Of ϰ)) * ENNReal.ofReal (T ^ (1 / 2 : ℝ)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT, add_comm]
  exact contraction_gain_le hT hT₁
private noncomputable def contractionX_forcingSum (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (m : ℕ)
    (D : EnhancedData 𝔤 V) (W : ℕ → ℝ → Torus2 → Y) (a : Fin 3) : ℝ → Torus2 → Y :=
  let Q : Fin 3 → Fin 2 → Bilin := ![specificWhite S, specificBlack S, specificPhi S]
  ∑ i, contractionX_directionForcing S B T (thetaOf ϰ) (m + 1) D.ansatz.linear W (Q a) i

private theorem contractionX_project_row {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (F F' : ℝ → Torus2 → Y) (bound : ℝ≥0∞)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (L : Y →L[ℝ] E)
    (hL : ∀ (j : ℝ) (z : ℝ → Torus2 → Y),
      solBlockNorm act B T (1 - reg1Of ϰ) 0 j (fun t x => L (z t x)) ≤
        solBlockNorm (yAct S) B T (1 - reg1Of ϰ) 0 j z) :
    let N := nlNorm (yAct S) B K χ T (-1 - reg1Of ϰ) 0
    N F ≠ ⊤ → N F' ≠ ⊤ → N (F - F') ≤ bound →
    solNorm act B T (1 - reg1Of ϰ) 0
        ((localBlockGuard T (1 / 16) fun j t x =>
          L (dyadicDuhamel K χ ((2 : ℝ) ^ j) F t x)) -
        (localBlockGuard T (1 / 16) fun j t x =>
          L (dyadicDuhamel K χ ((2 : ℝ) ^ j) F' t x))) ≤ bound := by
  intro N hu hu' hDiff
  let α := 1 - reg1Of ϰ
  let γ := -1 - reg1Of ϰ
  let row f j t x := L (dyadicDuhamel K χ ((2 : ℝ) ^ j) f t x)
  let guarded f := localBlockGuard T (1 / 16) (row f)
  change solNorm act B T α 0 (guarded F - guarded F') ≤ bound
  refine (solNorm_le_iff α 0 _).2 fun j hj => ?_
  have hguard (f : ℝ → Torus2 → Y) : EqOn (guarded f j) (row f j) (Ioc 0 T) :=
    localBlockGuard_eq_on_Ioc_of_early hj fun s _ hs => funext fun x =>
      (congrArg L (dyadicDuhamel_eq_zero_of_le hχ K _ f
        (by simpa only [div_div] using hs) x)).trans L.map_zero
  have hd t (ht : t ∈ Ioc (0 : ℝ) T) : (guarded F - guarded F') j t = row (F - F') j t := by
    simp only [Pi.sub_apply, hguard F ht, hguard F' ht]
    funext x
    dsimp only [row, Pi.sub_apply]
    rw [← map_sub, contraction_dyadic_sub S B ht hj x K χ γ 0 F F' hu hu']
  rw [solBlockNorm_congr_Ioc α 0 _ hd]
  refine (hL _ _).trans (le_trans ?_ ((nlNorm_le_iff K χ γ 0 _).1 hDiff j hj))
  by_cases h : nlBlockNorm (yAct S) B K χ T γ 0 ((2 : ℝ) ^ j) (F - F') = ⊤
  · exact h ▸ le_top
  · rw [nlBlockNorm_eq_of_integrableOn K χ γ 0 _ (integrableOn_of_nlBlockNorm_ne_top h)]
    rw [show γ + 2 = α by dsimp [γ, α]; ring]

private theorem contractionX_project (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V)
    (ρ : ℝ → ℝ) (m : ℕ) (D : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u u' : LocalUnknowns 𝔤 V) (bound : ℝ≥0∞) :
    let Γ := localMap S B T ϰ χ q p ρ m D Sd hd u
    let Γ' := localMap S B T ϰ χ q p ρ m D Sd hd u'
    let F v := contractionX_forcingSum S B T ϰ m D (localW Sd hd D v)
    let N := nlNorm (yAct S) B (yKernel q p) χ T (-1 - reg1Of ϰ) 0
    (∀ a, N (F u a) ≠ ⊤) → (∀ a, N (F u' a) ≠ ⊤) →
    (∀ a, N (F u a - F u' a) ≤ bound) →
    solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 (Γ.xWhite - Γ'.xWhite) ≤ bound ∧
    solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 (Γ.xBlack - Γ'.xBlack) ≤ bound ∧
    solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0 (Γ.xHiggs - Γ'.xHiggs) ≤ bound := by
  intro Γ Γ' F N hu hu' hDiff
  let α := 1 - reg1Of ϰ
  let K := yKernel q p
  obtain ⟨hWh, hBl, hHi⟩ :=
    contractionX_forcings_eq_sum S B T (thetaOf ϰ) (m + 1) D.ansatz.linear (localW Sd hd D u)
  obtain ⟨hWh', hBl', hHi'⟩ :=
    contractionX_forcings_eq_sum S B T (thetaOf ϰ) (m + 1) D.ansatz.linear (localW Sd hd D u')
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Γ, Γ', localMap]
    rw [hWh, hWh']
    exact contractionX_project_row S B T ϰ K hχ (F u 0) (F u' 0) bound
      (oneFormAct S.bracket) (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V)
      (solBlockNorm_y_fst_le S B T α 0) (hu 0) (hu' 0) (hDiff 0)
  · dsimp only [Γ, Γ', localMap]
    rw [hBl, hBl']
    exact contractionX_project_row S B T ϰ K hχ (F u 1) (F u' 1) bound
      (oneFormAct S.bracket) (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V)
      (solBlockNorm_y_fst_le S B T α 0) (hu 1) (hu' 1) (hDiff 1)
  · dsimp only [Γ, Γ', localMap]
    rw [hHi, hHi']
    exact contractionX_project_row S B T ϰ K hχ (F u 2) (F u' 2) bound
      (higgsAct S) (WithLp.sndL 2 ℝ (OneFormVal 𝔤) V)
      (solBlockNorm_y_snd_le S B T α 0) (hu 2) (hu' 2) (hDiff 2)

private theorem contractionY_early (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (χ ρ : ℝ → ℝ) (m : ℕ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (input : EnhancedAnsatz 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (hc : VanishesEarly T (1 / 16) input.linearConn)
    (hh : VanishesEarly T (1 / 16) input.linearHiggs)
    (hqc : VanishesEarly T (1 / 16) input.quadraticConn)
    (hqh : VanishesEarly T (1 / 16) input.quadraticHiggsCurrent)
    (hqm : VanishesEarly T (1 / 16) input.quadraticMixed)
    (hs : VanishesEarly T (1 / 16) Sd) (hd' : VanishesEarly T (1 / 16) hd) :
    let D := makeEnhancedData S B ϰ T K χ ρ m input
    VanishesEarly T (1 / 16) D.ansatz.linear ∧
    VanishesEarly T (1 / 16) (localDetY Sd hd) ∧
    (∀ {R u}, u ∈ localBall S B T ϰ R (1 / 16) → VanishesEarly T (1 / 16) (localRemY D u)) ∧
    (∀ {R u}, u ∈ localBall S B T ϰ R (1 / 16) → VanishesEarly T (1 / 16) (localSmoothY u)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj t ht he
    funext x
    by_cases hcap : j ≤ m + 1 <;>
      simp [makeEnhancedData, EnhancedAnsatz.linear, hcap, hc j hj t ht he, hh j hj t ht he]
  · intro j hj t ht he
    funext x
    simp [localDetY, hs j hj t ht he, hd' j hj t ht he]
  · intro R u hu j hj t ht he
    obtain ⟨_, hw, hb, hx, hy, hz⟩ := hu
    have hout : ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨
        t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2 ∨ T < t := Or.inr (Or.inl he.le)
    funext x
    simp [localRemY, makeEnhancedData, hqc j hj t ht he, hqh j hj t ht he,
      hqm j hj t ht he, hw j t hout, hb j t hout, hx j t hout, hy j t hout, hz j t hout]
  · intro R u hu j _ t _ he
    have hout : ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨
        t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2 ∨ T < t := Or.inr (Or.inl he.le)
    funext x
    simp [localSmoothY, hu.2.2.2.2.1 j t hout, hu.2.2.2.2.2 j t hout]

private theorem contractionX_forcing_sub (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (m : ℕ) (D : EnhancedData 𝔤 V)
    (W W' : ℕ → ℝ → Torus2 → Y) (i : Fin 3) :
    contractionX_forcingSum S B T ϰ m D W i - contractionX_forcingSum S B T ϰ m D W' i =
      contractionX_forcingSum S B T ϰ m D (W - W') i := by
  funext t x
  simp only [contractionX_forcingSum, contractionX_directionForcing, Pi.sub_apply,
    Finset.sum_apply, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib]

/-- Internal (X, L8124–8127). The three X row differences satisfy the local contraction bound. -/
theorem localMap_xRows_contraction_le (S : YMHSetting n 𝔤 V) :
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
          let ξ := enhancedDataSize S B ϰ T D
          let h := detBlockSize S B T ϰ Sd hd
          let R := remainderNorm S B T ϰ D u
          let R' := remainderNorm S B T ϰ D u'
          let Γ := localMap S B T ϰ χ q p ρ m D Sd hd u
          let Γ' := localMap S B T ϰ χ q p ρ m D Sd hd u'
          let bound := ENNReal.ofReal C * contractionFactor T ϰ ξ h R R' *
            localUnknownsDist S B T ϰ u u'
          solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 (Γ.xWhite - Γ'.xWhite) ≤ bound ∧
          solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 (Γ.xBlack - Γ'.xBlack) ≤ bound ∧
          solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0 (Γ.xHiggs - Γ'.xHiggs) ≤ bound := by
  classical
  filter_upwards [nlXterms_bilinear_le S] with C₀ hP
  filter_upwards [hP, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ϰ hP hϰ
  intro χ hχ
  let Q : Fin 3 → Fin 2 → Bilin := ![specificWhite S, specificBlack S, specificPhi S]
  have hQ (a : Fin 3) : ∀ i, IsYEquivariant S (Q a i) := by
    fin_cases a
    · exact (specific_equivariant S).1
    · exact (specific_equivariant S).2.1
    · exact (specific_equivariant S).2.2.1
  choose C hC hP1 using fun (a : Fin 3 × Fin 2) =>
    hP (Q a.1 a.2) (hQ a.1 a.2) χ hχ (1 / 16) (by norm_num)
  let Csum := ∑ a, C a
  have hCsum : 0 < Csum := Finset.sum_pos (fun a _ => hC a) Finset.univ_nonempty
  refine ⟨1 / 128, by norm_num, le_rfl, Csum * 5, by positivity, ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u u' radius _ _ hT hTmax hFlow hLoss hq _ hp
    hgConn hgHiggs hQuad hCurrent hMixed hSd hhd hu hu' D ξ h R R' Γ Γ' bound
  let d := localUnknownsDist S B T ϰ u u'
  let factor := contractionFactor T ϰ ξ h R R'
  by_cases hd₀ : d = 0
  · have he := eq_of_localUnknownsDist_eq_zero S B (by norm_num) hu hu' hd₀
    have hΓ : Γ = Γ' := congrArg (localMap S B T ϰ χ q p ρ m D Sd hd) he
    simp only [hΓ, sub_self, contractionX_solNorm_zero, zero_le, and_self]
  by_cases hf : factor = ⊤
  · have hbound : bound = ⊤ := by
      change ENNReal.ofReal (Csum * 5) * factor * d = _
      rw [hf, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)),
        ENNReal.top_mul hd₀]
    simp only [hbound, le_top, and_self]
  obtain ⟨hξfin, hhfin, hRfin, hR'fin⟩ := contractionX_args_finite hT hf
  let g := D.ansatz.linear
  let Wd := localDetY Sd hd
  let Wr := localRemY D u
  let Wr' := localRemY D u'
  let Δ := Wr - Wr'
  let K := yKernel q p
  let τ := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
  let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  let α := 1 - reg1Of ϰ
  let γ := -1 - reg1Of ϰ
  let η := -lambdaOf ϰ
  let Z (w : ℕ → ℝ → Torus2 → Y) := solNorm (yAct S) B T α η w
  obtain ⟨hg, hWd, hRemEarly, _⟩ := contractionY_early S B T ϰ χ ρ m (yKernel p' p) input Sd hd
    hgConn hgHiggs hQuad hCurrent hMixed hSd hhd
  have hΔ : VanishesEarly T (1 / 16) Δ := by
    intro j hj t ht he
    change localRemY D u j t - localRemY D u' j t = 0
    rw [hRemEarly hu j hj t ht he, hRemEarly hu' j hj t ht he, sub_self]
  have hgNorm : modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) g ≤ ξ := by
    change _ ≤ enhancedDataSize S B ϰ T D
    unfold enhancedDataSize
    exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans le_self_add)))))
  let H (w : ℕ → ℝ → Torus2 → Y) :=
    solNorm (yAct S) B T (2 * kappaOf ϰ) (-3 * kappaOf ϰ) w +
    solNorm (yAct S) B T (1 - 3 * kappaOf ϰ) (-1 + 2 * kappaOf ϰ) w
  have hWdNorm : H Wd ≤ h := by
    refine (add_le_add (contractionX_solNorm_pair_le S B T _ _ Sd hd)
      (contractionX_solNorm_pair_le S B T _ _ Sd hd)).trans ?_
    simp only [h, detBlockSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact add_le_add_right (le_self_add : (_ : ℝ≥0∞) ≤ _ + _) _
  have hRem (v : LocalUnknowns 𝔤 V) : Z (localRemY D v) ≤ remainderNorm S B T ϰ D v :=
    contractionX_solNorm_pair_le S B T _ _ _ _
  let F := contractionX_forcingSum S B T ϰ m D
  have hSum (a : Fin 3) (v w : ℕ → ℝ → Torus2 → Y)
      (hv : VanishesEarly T (1 / 16) v) (hw : VanishesEarly T (1 / 16) w) :
      nlNorm (yAct S) B K χ T γ 0 (F (v + w) a) ≤
        ENNReal.ofReal Csum * (ξ * (H v + τ * Z w)) := by
    have hDir (i : Fin 2) :
        nlNorm (yAct S) B K χ T γ 0
            (contractionX_directionForcing S B T (thetaOf ϰ) (m + 1) g (v + w) (Q a) i) ≤
          ENNReal.ofReal (C (a, i)) * (ξ * (H v + τ * Z w)) := by
      refine (hP1 (a, i) (m + 1) hT hTmax hFlow hLoss hp hq hg hv hw i).trans ?_
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' hgNorm le_rfl)
    dsimp only [F, contractionX_forcingSum]
    rw [Fin.sum_univ_two]
    refine (nlNorm_add_le K χ _ _ _ _).trans ((add_le_add (hDir 0) (hDir 1)).trans ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (hC (a, 0)).le (hC (a, 1)).le]
    apply mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_)
    rw [← Fin.sum_univ_two (fun i => C (a, i))]
    change _ ≤ ∑ a, C a
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ => (hC (j, i)).le)
      (Finset.mem_univ a)
  have hOrig (v : LocalUnknowns 𝔤 V) (a : Fin 3)
      (hv : v ∈ localBall S B T ϰ radius (1 / 16)) (hvfin : remainderNorm S B T ϰ D v ≠ ⊤) :
      nlNorm (yAct S) B K χ T γ 0 (F (localW Sd hd D v) a) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (hSum a Wd (localRemY D v) hWd (hRemEarly hv))
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hξfin
      (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hhfin hWdNorm,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hvfin (hRem v))⟩))
  have hWsub : localW Sd hd D u - localW Sd hd D u' = Δ := by
    funext j t x
    change Wd j t x + Wr j t x - (Wd j t x + Wr' j t x) = Wr j t x - Wr' j t x
    exact add_sub_add_left_eq_sub (Wr j t x) (Wr' j t x) (Wd j t x)
  have hFsub (a : Fin 3) : F (localW Sd hd D u) a - F (localW Sd hd D u') a = F Δ a := by
    rw [← hWsub]
    exact contractionX_forcing_sub S B T ϰ m D _ _ a
  have hTime : τ ≤ b * r := contraction_gain_le_product hT (hTmax.trans (by norm_num))
  have hTerm : b * ξ * r ≤ factor := by
    dsimp only [b, r, factor, contractionFactor]
    repeat' (first | exact le_rfl | apply le_add_right)
  have hΔnorm (a : Fin 3) : nlNorm (yAct S) B K χ T γ 0 (F Δ a) ≤ bound := by
    have Hzero : H 0 = 0 := by simp only [H, contractionX_solNorm_zero, add_zero]
    have hzero : VanishesEarly T (1 / 16) (0 : ℕ → ℝ → Torus2 → Y) :=
      fun _ _ _ _ _ => rfl
    have hSumΔ := hSum a 0 Δ hzero hΔ
    rw [zero_add, Hzero, zero_add] at hSumΔ
    refine hSumΔ.trans ?_
    have hz : Z Δ ≤ ENNReal.ofReal 5 * d :=
      contractionX_delta_le S B T ϰ (hTmax.trans (by norm_num)) hϰ.1.le D u u'
    calc
      _ ≤ ENNReal.ofReal Csum * (ξ * ((b * r) * (ENNReal.ofReal 5 * d))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hTime hz))
      _ = ENNReal.ofReal (Csum * 5) * (b * ξ * r) * d := by
        rw [ENNReal.ofReal_mul hCsum.le]
        ac_rfl
      _ ≤ bound := mul_le_mul' (mul_le_mul' le_rfl hTerm) le_rfl
  refine contractionX_project S B T ϰ hχ q p ρ m D Sd hd u u' bound
    (fun a => hOrig u a hu hRfin) (fun a => hOrig u' a hu' hR'fin) ?_
  intro a
  change nlNorm (yAct S) B K χ T γ 0 (F (localW Sd hd D u) a - F (localW Sd hd D u') a) ≤ bound
  rw [hFsub]
  exact hΔnorm a

private abbrev contractionPairBound {ι : Type*} (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (F : ι → ℝ → Torus2 → Y) (size : ℝ≥0∞) : Prop :=
  solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (pairDuhamel K χ F) ≤ size ∧
  (size ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k →
    (∀ v, nlBlockNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
      ((2 : ℝ) ^ k) (F v) ≠ ⊤) ∧
    (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      Summable fun v => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (F v) t x‖))

private theorem contractionPair_difference_le {ι : Type*} (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (G G' : ι → ℝ → Torus2 → Y) (F F' FΔ : Fin 2 → ι → ℝ → Torus2 → Y)
    (size size' sizeΔ : Fin 2 → ℝ≥0∞)
    (hs : ∀ i, size i ≠ ⊤) (hs' : ∀ i, size' i ≠ ⊤)
    (hF : ∀ i, contractionPairBound S B T ϰ K χ (F i) (size i))
    (hF' : ∀ i, contractionPairBound S B T ϰ K χ (F' i) (size' i))
    (hFΔ : ∀ i, contractionPairBound S B T ϰ K χ (FΔ i) (sizeΔ i))
    (hG : ∀ v t, t ∈ Ioc (0 : ℝ) T → ∀ x, G v t x = ∑ i, F i v t x)
    (hG' : ∀ v t, t ∈ Ioc (0 : ℝ) T → ∀ x, G' v t x = ∑ i, F' i v t x)
    (hSub : ∀ i v t, t ∈ Ioc (0 : ℝ) T → ∀ x, F i v t x - F' i v t x = FΔ i v t x) :
    solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
      (pairDuhamel K χ G - pairDuhamel K χ G') ≤ ∑ i, sizeΔ i := by
  let α := 1 + reg2Of ϰ
  let γ := -1 + reg2Of ϰ
  let η := -lambdaOf ϰ
  refine (solNorm_le_iff α η _).2 fun j hj => ?_
  have split (P : ι → ℝ → Torus2 → Y) (Q : Fin 2 → ι → ℝ → Torus2 → Y)
      (z : Fin 2 → ℝ≥0∞) (hz : ∀ i, z i ≠ ⊤)
      (hQ : ∀ i, contractionPairBound S B T ϰ K χ (Q i) (z i))
      (hP : ∀ v t, t ∈ Ioc (0 : ℝ) T → ∀ x, P v t x = ∑ i, Q i v t x)
      (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      pairDuhamel K χ P j t x = ∑ i, pairDuhamel K χ (Q i) j t x := by
    have heq : pairDuhamel K χ P j t x =
        pairDuhamel K χ (fun v => ∑ i, Q i v) j t x := by
      apply tsum_congr
      intro v
      apply dyadicDuhamel_congr_Ioo
      intro s hs
      funext y
      simpa only [Finset.sum_apply] using hP v s ⟨hs.1, hs.2.le.trans ht.2⟩ y
    exact heq.trans (pairDuhamel_finset_sum S B K χ Finset.univ Q γ η j
      (fun i _ => ((hQ i).2 (hz i) j hj).1)
      (fun i _ => ((hQ i).2 (hz i) j hj).2) t ht x)
  have hRow (i : Fin 2) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      pairDuhamel K χ (F i) j t x - pairDuhamel K χ (F' i) j t x =
        pairDuhamel K χ (FΔ i) j t x := by
    have hA := (hF i).2 (hs i) j hj
    have hB := (hF' i).2 (hs' i) j hj
    unfold pairDuhamel
    rw [← ((hA.2 t ht x).of_norm).tsum_sub ((hB.2 t ht x).of_norm)]
    apply tsum_congr
    intro v
    have hD : dyadicDuhamel K χ ((2 : ℝ) ^ j) (F i v - F' i v) t x =
        dyadicDuhamel K χ ((2 : ℝ) ^ j) (FΔ i v) t x := by
      apply dyadicDuhamel_congr_Ioo
      intro s hs
      funext y
      exact hSub i v s ⟨hs.1, hs.2.le.trans ht.2⟩ y
    rw [← hD]
    simp only [dyadicDuhamel, Pi.sub_apply, map_sub]
    exact (integral_sub (integrableOn_of_nlBlockNorm_ne_top (hA.1 v) t ht x)
      (integrableOn_of_nlBlockNorm_ne_top (hB.1 v) t ht x)).symm
  have heq (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
      (pairDuhamel K χ G - pairDuhamel K χ G') j t =
        (∑ i, pairDuhamel K χ (FΔ i) j) t := by
    funext x
    simp only [Pi.sub_apply, Finset.sum_apply]
    rw [split G F size hs hF hG t ht x, split G' F' size' hs' hF' hG' t ht x,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hRow i t ht x
  rw [solBlockNorm_congr_Ioc α η _ heq]
  refine (solBlockNorm_sum_le α η _ Finset.univ _).trans ?_
  exact Finset.sum_le_sum fun i _ => (solNorm_le_iff α η _).1 (hFΔ i).1 j hj

private theorem contractionY_det_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ α η : ℝ)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (hm : (α, η) ∈
      let κ := kappaOf ϰ
      [(2 * κ, -3 * κ), (1 - 3 * κ, -1 + 2 * κ), (1 + 2 * κ, -1 - 3 * κ),
        (lambdaOf ϰ - κ, -lambdaOf ϰ), (1 - reg1Of ϰ, -1 + reg1Of ϰ - κ),
        (reg1Of ϰ + κ, -reg1Of ϰ - 2 * κ), (5 * κ, -lambdaOf ϰ)]) :
    solNorm (yAct S) B T α η (localDetY Sd hd) ≤ detBlockSize S B T ϰ Sd hd := by
  refine (contractionX_solNorm_pair_le S B T α η Sd hd).trans ?_
  let f (p : ℝ × ℝ) :=
    solNorm (oneFormAct S.bracket) B T p.1 p.2 Sd + solNorm (higgsAct S) B T p.1 p.2 hd
  change f (α, η) ≤ _
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := f) hm)

private theorem contractionY_linear_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (D : EnhancedData 𝔤 V) :
    solNorm (yAct S) B T (-kappaOf ϰ) 0 D.ansatz.linear ≤
      modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) D.ansatz.linear ∧
    modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) D.ansatz.linear ≤
      enhancedDataSize S B ϰ T D := by
  refine ⟨(solNorm_le_iff _ _ _).2 fun j hj =>
    le_self_add.trans ((modSolNorm_le_iff ϰ _ D.ansatz.linear).1 le_rfl j hj), ?_⟩
  unfold enhancedDataSize
  repeat' (first | exact le_rfl | apply le_add_right)

private theorem contractionY_smooth_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (u u' : LocalUnknowns 𝔤 V)
    (R : ℝ≥0∞) (hu : u ∈ localBall S B T ϰ R (1 / 16)) :
    solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (localSmoothY u) ≤ R + R ∧
    solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
        (localSmoothY u - localSmoothY u') ≤
      localUnknownsDist S B T ϰ u u' + localUnknownsDist S B T ϰ u u' := by
  have hz := (contractionX_dist_le_iff S B T ϰ u LocalUnknowns.zero R).1 hu.1
  have hz' := (contractionX_dist_le_iff S B T ϰ u u' _).1 le_rfl
  have hsub : localSmoothY u - localSmoothY u' =
      localDetY (u.yConn - u'.yConn) (u.yHiggs - u'.yHiggs) := by
    funext j t x
    simp only [localSmoothY, localDetY, Pi.sub_apply, map_sub, add_sub_add_comm]
  refine ⟨(contractionX_solNorm_pair_le S B T _ _ _ _).trans ?_, ?_⟩
  · simpa only [LocalUnknowns.zero, sub_zero] using add_le_add hz.2.2.2.1 hz.2.2.2.2
  · rw [hsub]
    exact (contractionX_solNorm_pair_le S B T _ _ _ _).trans
      (add_le_add hz'.2.2.2.1 hz'.2.2.2.2)

private theorem contraction_covD_sub (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {v w : Torus2 → Y} (hv : Differentiable ℝ (v ∘ torusProj))
    (hw : Differentiable ℝ (w ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    covD (yAct S) A i (v - w) x = covD (yAct S) A i v x - covD (yAct S) A i w x := by
  have hvw : Differentiable ℝ ((v - w) ∘ torusProj) := hv.sub hw
  have h := covD_add_of_differentiable (yAct S) A hvw hw i x
  change covD (yAct S) A i (v - w + w) x = _ at h
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem contractionPair_with_delta {ι : Type*} (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    {X ξ d factor : ℝ≥0∞} (hX : X ≤ ξ) (hξ : ξ ≠ ⊤)
    (Wd Wr Wr' : ℕ → ℝ → Torus2 → Y) (A Z : (ℕ → ℝ → Torus2 → Y) → ℝ≥0∞)
    (hA : A Wd ≠ ⊤) (hZ : Z Wr ≠ ⊤) (hZ' : Z Wr' ≠ ⊤) (hA₀ : A 0 = 0)
    (hZd : Z (Wr - Wr') ≤ ENNReal.ofReal 5 * d)
    (hWd : VanishesEarly T (1 / 16) Wd) (hWr : VanishesEarly T (1 / 16) Wr)
    (hWr' : VanishesEarly T (1 / 16) Wr')
    (G : (ℕ → ℝ → Torus2 → Y) → ι → ℝ → Torus2 → Y)
    (F : (ℕ → ℝ → Torus2 → Y) → Fin 2 → ι → ℝ → Torus2 → Y)
    (C : Fin 2 → ℝ) (hC : ∀ i, 0 < C i) {Csum : ℝ} (hCsum : C 0 + C 1 ≤ Csum)
    (hT : 0 < T) (hT₁ : T ≤ 1)
    (hTerm : ENNReal.ofReal (T ^ (-lambda1Of ϰ)) * ξ * ENNReal.ofReal (T ^ (1 / 2 : ℝ))
      ≤ factor) :
    let τ := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
    (∀ w r, VanishesEarly T (1 / 16) w → VanishesEarly T (1 / 16) r → ∀ i,
      contractionPairBound S B T ϰ K χ (F (w + r) i)
        (ENNReal.ofReal (C i) * X * (A w + τ * Z r))) →
    (∀ v t, t ∈ Ioc (0 : ℝ) T → ∀ x, G (Wd + Wr) v t x = ∑ i, F (Wd + Wr) i v t x) →
    (∀ v t, t ∈ Ioc (0 : ℝ) T → ∀ x, G (Wd + Wr') v t x = ∑ i, F (Wd + Wr') i v t x) →
    (∀ i v t, t ∈ Ioc (0 : ℝ) T → ∀ x,
      F (Wd + Wr) i v t x - F (Wd + Wr') i v t x = F (Wr - Wr') i v t x) →
    solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
      (pairDuhamel K χ (G (Wd + Wr)) - pairDuhamel K χ (G (Wd + Wr'))) ≤
      ENNReal.ofReal (Csum * 5) * factor * d := by
  intro τ hEst hg hg' hsub
  have hEarly : VanishesEarly T (1 / 16) (Wr - Wr') := by
    intro j hj t ht he
    change Wr j t - Wr' j t = 0
    rw [hWr j hj t ht he, hWr' j hj t ht he, sub_self]
  have hΔ (i : Fin 2) := hEst 0 (Wr - Wr') (fun _ _ _ _ _ => rfl) hEarly i
  simp only [zero_add, hA₀] at hΔ
  have hfin (i : Fin 2) {z : ℝ≥0∞} (hz : z ≠ ⊤) :
      ENNReal.ofReal (C i) * X * (A Wd + τ * z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hξ hX))
      (ENNReal.add_ne_top.mpr ⟨hA, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz⟩)
  refine (contractionPair_difference_le S B T ϰ K χ _ _ _ _ _ _ _ _
    (fun i => hfin i hZ) (fun i => hfin i hZ') (hEst Wd Wr hWd hWr)
    (hEst Wd Wr' hWd hWr') hΔ hg hg' hsub).trans ?_
  let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
  let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  have hτ : τ ≤ b * r := contraction_gain_le_product hT hT₁
  have hCnonneg := (add_pos (hC 0) (hC 1)).le.trans hCsum
  rw [Fin.sum_univ_two, ← add_mul, ← add_mul, ← ENNReal.ofReal_add (hC 0).le (hC 1).le]
  calc
    _ ≤ ENNReal.ofReal Csum * ξ * ((b * r) * (ENNReal.ofReal 5 * d)) :=
      mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hCsum) hX) (mul_le_mul' hτ hZd)
    _ = ENNReal.ofReal (Csum * 5) * (b * ξ * r) * d := by
      rw [ENNReal.ofReal_mul hCnonneg]
      ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hTerm) le_rfl

/-- Internal (G3–G6, L8141–8150 and L8177–8183). The four linear pair rows satisfy the
local contraction bound. -/
theorem localMap_pairRows_contraction_le (S : YMHSetting n 𝔤 V) :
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
          let ξ := enhancedDataSize S B ϰ T D
          let h := detBlockSize S B T ϰ Sd hd
          let R := remainderNorm S B T ϰ D u
          let R' := remainderNorm S B T ϰ D u'
          let bound := ENNReal.ofReal C * contractionFactor T ϰ ξ h R R' *
            localUnknownsDist S B T ϰ u u'
          let K := yKernel q p
          let g := D.ansatz.linear
          let W := localW Sd hd D
          let Ws := localDetSmoothY Sd hd
          let G3 v := pairDuhamel K χ (fun j : ResonantPairs T (thetaOf ϰ) =>
            highHighPairForcing S B g (Ws v) j.1.1 j.1.2)
          let G4 v := pairDuhamel K χ (fun j : ResonantPairs T (thetaOf ϰ) =>
            totalDerivativePairForcing S B g (W v) j.1.1 j.1.2)
          let G5 v := pairDuhamel K χ (fun j : LowHighPairs T (thetaOf ϰ) =>
            stochasticLowPairForcing S B g (W v) j.1.1 j.1.2)
          let G6 v := pairDuhamel K χ (fun j : NonresonantPairs T (thetaOf ϰ) =>
            nonresonantPairForcing S B g (W v) j.1.1 j.1.2)
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (G3 u - G3 u') ≤ bound ∧
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (G4 u - G4 u') ≤ bound ∧
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (G5 u - G5 u') ≤ bound ∧
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (G6 u - G6 u') ≤ bound := by
  filter_upwards [nlYHighHigh_bilinear_le S, nlTotalDerivative_bilinear_le S,
    nlStochasticLow_bilinear_le S, nlNonres_bilinear_le S] with C₀ h3 h4 h5 h6
  filter_upwards [h3, h4, h5, h6, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with
    ϰ h3 h4 h5 h6 hϰ
  intro χ hχ
  let Q3 (i : Fin 2) := (specificOutputOne S i + specificOutputTwo S i +
    specificOutputThree S i + specificOutputFour S i).flip
  choose C3 hC3 hEst3 using fun i =>
    h3 (Q3 i) (highHighPairMap_equivariant S i) χ hχ (1 / 16) (by norm_num)
  let Q4 (i : Fin 2) := totalDerivativeMap S i
  choose C4 hC4 hEst4 using fun i =>
    h4 (Q4 i) (totalDerivativeMap_equivariant S i) χ hχ (1 / 16) (by norm_num)
  let Q5 (i : Fin 2) := (specificWhite S i + specificBlack S i + specificPhi S i).flip
  choose C5 hC5 hEst5 using fun i =>
    h5 (Q5 i) (stochasticLowPairMap_equivariant S i) χ hχ (1 / 16) (by norm_num)
  let Q6 (i : Fin 2) := specificWhite S i + specificBlack S i + specificPhi S i
  choose C6 hC6 hEst6 using fun i =>
    h6 (Q6 i) (nonresonantPairMap_equivariant S i) χ hχ (1 / 16) (by norm_num)
  let Csum := (C3 0 + C3 1) + (C4 0 + C4 1) + (C5 0 + C5 1) + (C6 0 + C6 1)
  have hp3 := add_pos (hC3 0) (hC3 1)
  have hp4 := add_pos (hC4 0) (hC4 1)
  have hp5 := add_pos (hC5 0) (hC5 1)
  have hp6 := add_pos (hC6 0) (hC6 1)
  have hpos : 0 < Csum := by dsimp [Csum]; linarith
  have hc3 : C3 0 + C3 1 ≤ Csum := by dsimp [Csum]; linarith
  have hc4 : C4 0 + C4 1 ≤ Csum := by dsimp [Csum]; linarith
  have hc5 : C5 0 + C5 1 ≤ Csum := by dsimp [Csum]; linarith
  have hc6 : C6 0 + C6 1 ≤ Csum := by dsimp [Csum]; linarith
  refine ⟨1 / 128, by norm_num, le_rfl, Csum * 5, by positivity, ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u u' radius hRadius _ hT hTmax hFlow hLoss hq _ hp
    hLc hLh hQc hQh hQm hSd hhd hu hu' D ξ h R R' bound K g W Ws G3 G4 G5 G6
  let d := localUnknownsDist S B T ϰ u u'
  let factor := contractionFactor T ϰ ξ h R R'
  by_cases hd₀ : d = 0
  · have he := eq_of_localUnknownsDist_eq_zero S B (by norm_num) hu hu' hd₀
    simp only [he, sub_self, contractionX_solNorm_zero, zero_le, and_self]
  by_cases hf : factor = ⊤
  · have hb : bound = ⊤ := by
      change ENNReal.ofReal (Csum * 5) * factor * d = _
      rw [hf, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)),
        ENNReal.top_mul hd₀]
    simp only [hb, le_top, and_self]
  obtain ⟨hξfin, hhfin, hRfin, hR'fin⟩ := contractionX_args_finite hT hf
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  have hTerm : ENNReal.ofReal (T ^ (-lambda1Of ϰ)) * ξ * ENNReal.ofReal (T ^ (1 / 2 : ℝ))
      ≤ factor := by
    dsimp only [factor, contractionFactor]
    repeat' (first | exact le_rfl | apply le_add_right)
  obtain ⟨hg, hWd, hr, hs⟩ := contractionY_early S B T ϰ χ ρ m (yKernel p' p) input Sd hd
    hLc hLh hQc hQh hQm hSd hhd
  let Wd := localDetY Sd hd
  let β := 1 - reg1Of ϰ
  let η := -lambdaOf ϰ
  let Z w := solNorm (yAct S) B T β η w
  let Zs w := solNorm (yAct S) B T (1 + reg2Of ϰ) η w
  let X := solNorm (yAct S) B T (-kappaOf ϰ) 0 g
  let Xmod := modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) g
  obtain ⟨hX, hξ⟩ := contractionY_linear_le S B T ϰ D
  have hrem (v : LocalUnknowns 𝔤 V) (hv : remainderNorm S B T ϰ D v ≠ ⊤) :
      Z (localRemY D v) ≠ ⊤ :=
    ne_top_of_le_ne_top hv (contractionX_solNorm_pair_le S B T β η _ _)
  have hsmooth (v v' : LocalUnknowns 𝔤 V) (hv : v ∈ localBall S B T ϰ radius (1 / 16)) :
      Zs (localSmoothY v) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hRadius, hRadius⟩)
      (contractionY_smooth_le S B T ϰ v v' radius hv).1
  have hΔ := contractionX_delta_le S B T ϰ hT₁ hϰ.1.le D u u'
  have hΔs : Zs (localSmoothY u - localSmoothY u') ≤ ENNReal.ofReal 5 * d := by
    refine (contractionY_smooth_le S B T ϰ u u' radius hu).2.trans ?_
    change d + d ≤ ENNReal.ofReal 5 * d
    rw [← two_mul]
    exact mul_le_mul_left (by norm_num) _
  have slice (α η : ℝ) (z : ℕ → ℝ → Torus2 → Y)
      (hf : solNorm (yAct S) B T α η z ≠ ⊤) (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) :
      schauderSliceC1 T (z j) :=
    schauderSliceC1_of_solBlockNorm_lt_top S hFlow.2.1
      (((solNorm_le_iff α η z).1 le_rfl j hj).trans_lt (lt_top_iff_ne_top.mpr hf))
  have hgC1 := slice (-kappaOf ϰ) 0 g (ne_top_of_le_ne_top hξfin (hX.trans hξ))
  have hWdC1 := slice (lambdaOf ϰ - kappaOf ϰ) η Wd (ne_top_of_le_ne_top hhfin
    (contractionY_det_le S B T ϰ _ _ Sd hd (by simp [η])))
  have hWC1 (v : LocalUnknowns 𝔤 V) (hv : remainderNorm S B T ϰ D v ≠ ⊤)
      (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) : schauderSliceC1 T (W v j) :=
    fun t ht => (hWdC1 j hj t ht).add (slice β η _ (hrem v hv) j hj t ht)
  refine ⟨?_, ?_, ?_, ?_⟩
  · let A w := solNorm (yAct S) B T (1 + 2 * kappaOf ϰ) (-1 - 3 * kappaOf ϰ) w
    let F (W : ℕ → ℝ → Torus2 → Y) (i : Fin 2) (v : ResonantPairs T (thetaOf ϰ)) t x :=
      Q3 i (linDeriv S B g i v.1.1 t x) (W v.1.2 t x)
    have hA : A Wd ≠ ⊤ :=
      ne_top_of_le_ne_top hhfin (contractionY_det_le S B T ϰ _ _ Sd hd (by simp))
    let forcing (w : ℕ → ℝ → Torus2 → Y) (v : ResonantPairs T (thetaOf ϰ)) :=
      highHighPairForcing S B g w v.1.1 v.1.2
    change solNorm (yAct S) B T (1 + reg2Of ϰ) η
      (pairDuhamel K χ (forcing (Wd + localSmoothY u)) -
        pairDuhamel K χ (forcing (Wd + localSmoothY u'))) ≤ ENNReal.ofReal (Csum * 5) * factor * d
    refine contractionPair_with_delta (X := X) (d := d) S B T ϰ K χ (hX.trans hξ) hξfin
      Wd (localSmoothY u) (localSmoothY u') A Zs hA (hsmooth u u' hu) (hsmooth u' u hu')
      (contractionX_solNorm_zero _ _ _ _ _) hΔs hWd (hs hu) (hs hu')
      forcing
      F C3 hC3 hc3 hT hT₁ hTerm ?_
      (fun v => highHighPairForcing_eq_sum S B g _ v.1.1 v.1.2)
      (fun v => highHighPairForcing_eq_sum S B g _ v.1.1 v.1.2) ?_
    · intro w r hw hr i
      have e := hEst3 i hT hTmax hFlow hLoss hp hq hg hw hr i
      exact ⟨le_self_add.trans e.1, fun he k hk =>
        let z := e.2 he k hk
        ⟨z.1, z.2.2.1⟩⟩
    · intro i v t ht x
      simp only [F, Pi.add_apply, Pi.sub_apply, map_add, map_sub]
      abel
  · let A w := solNorm (yAct S) B T (lambdaOf ϰ - kappaOf ϰ) η w
    let F (W : ℕ → ℝ → Torus2 → Y) (i : Fin 2) (v : ResonantPairs T (thetaOf ϰ)) t x :=
      covD (yAct S) (B t) i (fun x => Q4 i (g v.1.1 t x) (W v.1.2 t x)) x
    have hA : A Wd ≠ ⊤ :=
      ne_top_of_le_ne_top hhfin (contractionY_det_le S B T ϰ _ _ Sd hd (by simp [η]))
    let forcing (w : ℕ → ℝ → Torus2 → Y) (v : ResonantPairs T (thetaOf ϰ)) :=
      totalDerivativePairForcing S B g w v.1.1 v.1.2
    change solNorm (yAct S) B T (1 + reg2Of ϰ) η
      (pairDuhamel K χ (forcing (Wd + localRemY D u)) -
        pairDuhamel K χ (forcing (Wd + localRemY D u'))) ≤ ENNReal.ofReal (Csum * 5) * factor * d
    refine contractionPair_with_delta (X := X) (d := d) S B T ϰ K χ (hX.trans hξ) hξfin
      Wd (localRemY D u) (localRemY D u') A Z hA (hrem u hRfin) (hrem u' hR'fin)
      (contractionX_solNorm_zero _ _ _ _ _) hΔ hWd (hr hu) (hr hu')
      forcing
      F C4 hC4 hc4 hT hT₁ hTerm ?_
      (fun v => totalDerivativePairForcing_eq_sum S B g _ _ _
        (hgC1 _ v.2.1) (hWC1 u hRfin _ v.2.2.1))
      (fun v => totalDerivativePairForcing_eq_sum S B g _ _ _
        (hgC1 _ v.2.1) (hWC1 u' hR'fin _ v.2.2.1)) ?_
    · intro w r hw hr i
      have e := hEst4 i hT hTmax hFlow hLoss hp hq hg hw hr i
      exact e
    · intro i v t ht x
      have hv := schauderSliceC1_bilinear (Q4 i) (hgC1 _ v.2.1) (hWC1 u hRfin _ v.2.2.1) t ht
      have hw := schauderSliceC1_bilinear (Q4 i) (hgC1 _ v.2.1) (hWC1 u' hR'fin _ v.2.2.1) t ht
      dsimp only [F]
      rw [← contraction_covD_sub S _
        (v := fun y => Q4 i (g v.1.1 t y) ((Wd + localRemY D u) v.1.2 t y))
        (w := fun y => Q4 i (g v.1.1 t y) ((Wd + localRemY D u') v.1.2 t y))
        (hv.differentiable one_ne_zero)
        (hw.differentiable one_ne_zero)]
      congr 1
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub]
      abel
  · let A w := solNorm (yAct S) B T β (-1 + reg1Of ϰ - kappaOf ϰ) w
    let F (W : ℕ → ℝ → Torus2 → Y) (i : Fin 2) (v : LowHighPairs T (thetaOf ϰ)) t x :=
      Q5 i (linDeriv S B g i v.1.1 t x) (W v.1.2 t x)
    have hA : A Wd ≠ ⊤ :=
      ne_top_of_le_ne_top hhfin (contractionY_det_le S B T ϰ _ _ Sd hd (by simp [β]))
    let forcing (w : ℕ → ℝ → Torus2 → Y) (v : LowHighPairs T (thetaOf ϰ)) :=
      stochasticLowPairForcing S B g w v.1.1 v.1.2
    change solNorm (yAct S) B T (1 + reg2Of ϰ) η
      (pairDuhamel K χ (forcing (Wd + localRemY D u)) -
        pairDuhamel K χ (forcing (Wd + localRemY D u'))) ≤ ENNReal.ofReal (Csum * 5) * factor * d
    refine contractionPair_with_delta (X := X) (d := d) S B T ϰ K χ (hX.trans hξ) hξfin
      Wd (localRemY D u) (localRemY D u') A Z hA (hrem u hRfin) (hrem u' hR'fin)
      (contractionX_solNorm_zero _ _ _ _ _) hΔ hWd (hr hu) (hr hu')
      forcing
      F C5 hC5 hc5 hT hT₁ hTerm ?_
      (fun v => stochasticLowPairForcing_eq_sum S B g _ v.1.1 v.1.2)
      (fun v => stochasticLowPairForcing_eq_sum S B g _ v.1.1 v.1.2) ?_
    · intro w r hw hr i
      have e := hEst5 i hT hTmax hFlow hLoss hp hq hg hw hr i
      exact e
    · intro i v t ht x
      simp only [F, Pi.add_apply, Pi.sub_apply, map_add, map_sub]
      abel
  · let A w := solNorm (yAct S) B T β (-1 + reg1Of ϰ - kappaOf ϰ) w
    let F (W : ℕ → ℝ → Torus2 → Y) (i : Fin 2) (v : NonresonantPairs T (thetaOf ϰ)) t x :=
      Q6 i (g v.1.1 t x) (covD (yAct S) (B t) i (W v.1.2 t) x)
    have hA : A Wd ≠ ⊤ :=
      ne_top_of_le_ne_top hhfin (contractionY_det_le S B T ϰ _ _ Sd hd (by simp [β]))
    let forcing (w : ℕ → ℝ → Torus2 → Y) (v : NonresonantPairs T (thetaOf ϰ)) :=
      nonresonantPairForcing S B g w v.1.1 v.1.2
    change solNorm (yAct S) B T (1 + reg2Of ϰ) η
      (pairDuhamel K χ (forcing (Wd + localRemY D u)) -
        pairDuhamel K χ (forcing (Wd + localRemY D u'))) ≤ ENNReal.ofReal (Csum * 5) * factor * d
    refine contractionPair_with_delta (X := Xmod) (d := d) S B T ϰ K χ (hξ) hξfin
      Wd (localRemY D u) (localRemY D u') A Z hA (hrem u hRfin) (hrem u' hR'fin)
      (contractionX_solNorm_zero _ _ _ _ _) hΔ hWd (hr hu) (hr hu')
      forcing
      F C6 hC6 hc6 hT hT₁ hTerm ?_
      (fun v => nonresonantPairForcing_eq_sum S B g _ v.1.1 v.1.2)
      (fun v => nonresonantPairForcing_eq_sum S B g _ v.1.1 v.1.2) ?_
    · intro w r hw hr i
      have e := hEst6 i hT hTmax hFlow hLoss hp hq hg hw hr i
      exact e
    · intro i v t ht x
      have hs : ((Wd + localRemY D u) v.1.2 t - (Wd + localRemY D u') v.1.2 t) =
          (localRemY D u - localRemY D u') v.1.2 t := by
        change Wd v.1.2 t + localRemY D u v.1.2 t -
          (Wd v.1.2 t + localRemY D u' v.1.2 t) = _
        exact add_sub_add_left_eq_sub _ _ _
      dsimp only [F]
      rw [← hs, contraction_covD_sub S _
        (v := (Wd + localRemY D u) v.1.2 t) (w := (Wd + localRemY D u') v.1.2 t)
        ((hWC1 u hRfin _ v.2.2.1 t ht).differentiable one_ne_zero)
        ((hWC1 u' hR'fin _ v.2.2.1 t ht).differentiable one_ne_zero), map_sub]

private theorem contraction_block_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (F F' Δ : ℝ → Torus2 → Y) (bound : ℝ≥0∞) :
    let N := nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
    N F ≠ ⊤ → N F' ≠ ⊤ → N Δ ≤ bound →
    (∀ t ∈ Ioc (0 : ℝ) T, ∀ x, F t x - F' t x = Δ t x) →
    solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
      (blockDuhamel K χ F - blockDuhamel K χ F') ≤ bound := by
  intro N hF hF' hΔ he
  let γ := -1 + reg2Of ϰ
  let η := -lambdaOf ϰ
  let α := 1 + reg2Of ϰ
  refine (solNorm_le_iff α η _).2 fun j hj => ?_
  have heq t (ht : t ∈ Ioc (0 : ℝ) T) :
      (blockDuhamel K χ F - blockDuhamel K χ F') j t = blockDuhamel K χ Δ j t := by
    funext x
    change dyadicDuhamel K χ _ F t x - dyadicDuhamel K χ _ F' t x = dyadicDuhamel K χ _ Δ t x
    rw [contraction_dyadic_sub S B ht hj x K χ γ η F F' hF hF']
    apply dyadicDuhamel_congr_Ioo
    intro s hs
    funext y
    exact he s ⟨hs.1, hs.2.le.trans ht.2⟩ y
  rw [solBlockNorm_congr_Ioc α η _ heq]
  refine le_trans ?_ ((nlNorm_le_iff K χ γ η Δ).1 hΔ j hj)
  by_cases H : nlBlockNorm (yAct S) B K χ T γ η ((2 : ℝ) ^ j) Δ = ⊤
  · exact H ▸ le_top
  · rw [nlBlockNorm_eq_of_integrableOn K χ γ η _ (integrableOn_of_nlBlockNorm_ne_top H)]
    rw [show γ + 2 = α by dsimp [γ, α]; ring]
    rfl

private theorem contraction_blockSum_summable (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T α η : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128)
    (hα : 0 < α) (φ : ℕ → ℝ → Torus2 → Y) (hφ : solNorm (yAct S) B T α η φ ≠ ⊤)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    Summable fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} => ‖φ j t x‖ := by
  classical
  let J : Set ℕ := {j | lowDyadicScale T ≤ (2 : ℝ) ^ j}
  let w (j : ℕ) := ((2 : ℝ) ^ j) ^ (-α)
  let c := t ^ (-η / 2)
  have hc : 0 < c := Real.rpow_pos_of_pos ht.1 _
  have hw : Summable fun j : J => w j := by
    obtain ⟨C, _, hdyadic⟩ := sum_dyadic_ge_lowScale_rpow_le (lam := 1 - α) (by linarith)
    apply (summable_subtype_iff_indicator (s := J) (f := w)).2
    refine summable_of_sum_range_le (c := C * T ^ (α / 2))
      (fun j => indicator_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _) j) fun L => ?_
    simpa only [Set.indicator_apply, J, Set.mem_ofPred_eq, ← Finset.sum_filter, w,
      show 1 - (1 - α) = α by ring] using hdyadic T hT _ (isGreatest_lowDyadicScale hT hT') L
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (hw.mul_right ((solNorm (yAct S) B T α η φ).toReal / c))
  intro j
  let a := ((2 : ℝ) ^ (j : ℕ)) ^ α
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hw₀ : ([] : List (Option (Fin 2))) ∈ spaceTimeWords (0 : Fin 11) := by
    simp [spaceTimeWords]
  have hpoint : ENNReal.ofReal c * ‖φ j t x‖ₑ ≤ weightedWordSup (yAct S) B T η (φ j) [] := by
    unfold weightedWordSup
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le x le_rfl))
  have hblock : ENNReal.ofReal a * weightedWordSup (yAct S) B T η (φ j) [] ≤
      solBlockNorm (yAct S) B T α η ((2 : ℝ) ^ (j : ℕ)) (φ j) := by
    simpa only [Fin.val_zero, Nat.cast_zero, sub_zero] using
      weightedWordSup_le_solBlockNorm (act := yAct S) (B := B) (T := T) α η _ (φ j) 0 hw₀
  have h := (mul_le_mul_right hpoint (ENNReal.ofReal a)).trans
    (hblock.trans ((solNorm_le_iff α η φ).1 le_rfl j j.property))
  have hreal := ENNReal.toReal_mono hφ h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hc.le,
    toReal_enorm] at hreal
  change ‖φ j t x‖ ≤ w j * (_ / c)
  rw [show w j = a⁻¹ from Real.rpow_neg (by positivity) _, ← div_eq_inv_mul,
    le_div_iff₀ ha, le_div_iff₀ hc]
  calc
    ‖φ j t x‖ * a * c = a * (c * ‖φ j t x‖) := by ring
    _ ≤ _ := hreal

private theorem contractionPara_tsum {E : Type*} [NormedAddCommGroup E]
    {T θ : ℝ} {J : ℕ} (hθ : θ ≤ 1 / 2)
    (f : ResonantPairs T θ → E) (hf : ∀ v, J < v.1.2 → f v = 0) :
    ∑' v, f v = ∑ v ∈ paracontrolledResonantFinset T θ J, f v := by
  classical
  refine tsum_eq_sum fun v hv => hf v ?_
  by_contra! h
  have h' := (paracontrolled_resonant_cap hθ v).1 h
  exact hv (by simp [paracontrolledResonantFinset, Nat.lt_succ_of_le h, Nat.lt_succ_of_le h'])

private theorem contractionPara_algebra (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ : ℝ) (J : ℕ)
    (g W W' Δ : ℕ → ℝ → Torus2 → Y)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) (cst t : ℝ)
    (x : Torus2) (hθ : θ ≤ 1 / 2) (hcap : ∀ j > J, ∀ i, linDeriv S B g i j t x = 0)
    (hSum : blockSum T Δ t x = blockSum T W t x - blockSum T W' t x)
    (hX : ∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      xOp S B T θ J g Δ K χ j t x = xOp S B T θ J g W K χ j t x - xOp S B T θ J g W' K χ j t x)
    (hH : ∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      xHiggsOp S B T θ J g Δ K χ j t x =
        xHiggsOp S B T θ J g W K χ j t x - xHiggsOp S B T θ J g W' K χ j t x) :
    let P w : Fin 4 → ℝ → Torus2 → Y :=
      ![paraRowOne S B T θ J g w K χ cst, paraRowTwo S B T θ J g w K χ cst,
        paraRowThree S B T θ J g w K χ cst, paraRowFour S B T θ J g w K χ]
    ∀ i, P W i t x - P W' i t x = P Δ i t x := by
  intro P i
  have hX' (v : ResonantPairs T θ) := hX v.1.1 v.2.1
  have hH' (v : ResonantPairs T θ) := hH v.1.1 v.2.1
  have fstSub (v w : Y) : (v - w).fst = v.fst - w.fst := rfl
  have sndSub (v w : Y) : (v - w).snd = v.snd - w.snd := rfl
  fin_cases i
  · change paraRowOne S B T θ J g W K χ cst t x - paraRowOne S B T θ J g W' K χ cst t x =
      paraRowOne S B T θ J g Δ K χ cst t x
    unfold paraRowOne
    rw [← map_sub, ← WithLp.toLp_sub]
    congr 2
    funext a
    simp only [Pi.sub_apply]
    repeat' rw [contractionPara_tsum (J := J) hθ _ (by intro v hv; simp [hcap _ hv])]
    simp only [hSum, hX', fstSub, PiLp.sub_apply, map_sub, LinearMap.sub_apply, smul_sub]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    abel
  · change paraRowTwo S B T θ J g W K χ cst t x - paraRowTwo S B T θ J g W' K χ cst t x =
      paraRowTwo S B T θ J g Δ K χ cst t x
    unfold paraRowTwo
    rw [← map_sub, ← WithLp.toLp_sub]
    congr 2
    funext a
    simp only [Pi.sub_apply]
    repeat' rw [contractionPara_tsum (J := J) hθ _ (by intro v hv; simp [hcap _ hv])]
    simp only [hSum, hH', fstSub, sndSub, PiLp.sub_apply, TensorProduct.sub_tmul, map_sub,
      Finset.sum_sub_distrib, smul_sub]
    abel
  · change paraRowThree S B T θ J g W K χ cst t x - paraRowThree S B T θ J g W' K χ cst t x = _
    change _ = paraRowThree S B T θ J g Δ K χ cst t x
    unfold paraRowThree
    rw [← map_sub]
    congr 1
    repeat' rw [contractionPara_tsum (J := J) hθ _ (by intro v hv; simp [hcap _ hv])]
    simp only [hSum, hX', fstSub, sndSub, PiLp.sub_apply, map_sub, sub_apply,
      Finset.sum_sub_distrib, smul_sub]
    abel
  · change paraRowFour S B T θ J g W K χ t x - paraRowFour S B T θ J g W' K χ t x = _
    change _ = paraRowFour S B T θ J g Δ K χ t x
    unfold paraRowFour
    rw [← map_sub]
    congr 1
    repeat' rw [contractionPara_tsum (J := J) hθ _ (by intro v hv; simp [hcap _ hv])]
    simp only [hH', sndSub,
      map_sub, Finset.sum_sub_distrib, smul_sub]
    abel

private theorem contractionPara_inner_sub (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (m : ℕ) (D : EnhancedData 𝔤 V)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (W W' : ℕ → ℝ → Torus2 → Y) {j : ℕ} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    let F := contractionX_forcingSum S B T ϰ m D
    let N := nlNorm (yAct S) B K χ T (-1 - reg1Of ϰ) 0
    (∀ a, N (F W a) ≠ ⊤) → (∀ a, N (F W' a) ≠ ⊤) →
    let X w := xOp S B T (thetaOf ϰ) (m + 1) D.ansatz.linear w K χ j t x
    let H w := xHiggsOp S B T (thetaOf ϰ) (m + 1) D.ansatz.linear w K χ j t x
    X (W - W') = X W - X W' ∧ H (W - W') = H W - H W' := by
  intro F N hW hW' X H
  have diff (a : Fin 3) :=
    (contraction_dyadic_sub S B ht hj x K χ (-1 - reg1Of ϰ) 0 _ _ (hW a) (hW' a)).trans
      (congrArg (fun f => dyadicDuhamel K χ ((2 : ℝ) ^ j) f t x)
        (contractionX_forcing_sub S B T ϰ m D W W' a))
  have ids (w : ℕ → ℝ → Torus2 → Y) :
      X w = dyadicDuhamel K χ ((2 : ℝ) ^ j) (F w 0) t x +
        dyadicDuhamel K χ ((2 : ℝ) ^ j) (F w 1) t x ∧
      H w = dyadicDuhamel K χ ((2 : ℝ) ^ j) (F w 2) t x := by
    obtain ⟨hw, hb, hh⟩ := contractionX_forcings_eq_sum S B T (thetaOf ϰ) (m + 1) D.ansatz.linear w
    dsimp only [X, H, xOp, xHiggsOp]
    rw [hw, hb, hh]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [(ids _).1, (ids _).1, (ids _).1, ← diff 0, ← diff 1, add_sub_add_comm]
  · rw [(ids _).2, (ids _).2, (ids _).2, diff 2]

/-- Internal (G2, L8139–8140 and L8174–8175). The sum of the four paracontrolled row
differences satisfies the local contraction bound. -/
theorem localMap_paraRows_contraction_le (S : YMHSetting n 𝔤 V) :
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
          let ξ := enhancedDataSize S B ϰ T D
          let h := detBlockSize S B T ϰ Sd hd
          let R := remainderNorm S B T ϰ D u
          let R' := remainderNorm S B T ϰ D u'
          let bound := ENNReal.ofReal C * contractionFactor T ϰ ξ h R R' *
            localUnknownsDist S B T ϰ u u'
          let K := yKernel q p
          let g := D.ansatz.linear
          let cst := sigmaSq ρ (((2 : ℝ) ^ m)⁻¹) + cRho ρ (((2 : ℝ) ^ m)⁻¹)
          let F v : Fin 4 → ℝ → Torus2 → Y :=
            let W := localW Sd hd D v
            ![paraRowOne S B T (thetaOf ϰ) (m + 1) g W K χ cst,
              paraRowTwo S B T (thetaOf ϰ) (m + 1) g W K χ cst,
              paraRowThree S B T (thetaOf ϰ) (m + 1) g W K χ cst,
              paraRowFour S B T (thetaOf ϰ) (m + 1) g W K χ]
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
            ((∑ i, blockDuhamel K χ (F u i)) - (∑ i, blockDuhamel K χ (F u' i))) ≤ bound := by
  classical
  filter_upwards [paracontrolled_specific_one S, paracontrolled_specific_two S,
    paracontrolled_specific_three S, paracontrolled_specific_four S, nlXterms_bilinear_le S] with
    C₀ h1 h2 h3 h4 hX
  filter_upwards [h1, h2, h3, h4, hX, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with
    ϰ h1 h2 h3 h4 hX hϰ
  intro χ hχ
  obtain ⟨T1, ht1, htMax, h1⟩ := h1 χ hχ
  obtain ⟨T2, ht2, _, h2⟩ := h2 χ hχ
  obtain ⟨T3, ht3, _, h3⟩ := h3 χ hχ
  obtain ⟨T4, ht4, _, h4⟩ := h4 χ hχ
  obtain ⟨C1, hc1, e1⟩ := h1 (1 / 16) (by norm_num)
  obtain ⟨C2, hc2, e2⟩ := h2 (1 / 16) (by norm_num)
  obtain ⟨C3, hc3, e3⟩ := h3 (1 / 16) (by norm_num)
  obtain ⟨C4, hc4, e4⟩ := h4 (1 / 16) (by norm_num)
  let C : Fin 4 → ℝ := ![C1, C2, C3, C4]
  have hC (i : Fin 4) : 0 < C i := by fin_cases i <;> assumption
  let Csum := ∑ i, C i
  have hpos : 0 < Csum := Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty
  refine ⟨min (min T1 T2) (min T3 T4), by positivity,
    (min_le_left _ _).trans ((min_le_left _ _).trans htMax), Csum * 5, by positivity, ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u u' radius _ hρ hT hT₀ hFlow hLoss hq hp' hp
    hLc hLh hQc hQh hQm hSd hhd hu hu' D ξ h R R' bound K g cst F
  let d := localUnknownsDist S B T ϰ u u'
  let factor := contractionFactor T ϰ ξ h R R'
  by_cases hd₀ : d = 0
  · have he := eq_of_localUnknownsDist_eq_zero S B (by norm_num) hu hu' hd₀
    simp only [he, sub_self, contractionX_solNorm_zero, zero_le]
  by_cases hf : factor = ⊤
  · have hb : bound = ⊤ := by
      change ENNReal.ofReal (Csum * 5) * factor * d = _
      rw [hf, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)),
        ENNReal.top_mul hd₀]
    rw [hb]
    exact le_top
  obtain ⟨hξfin, hhfin, hRfin, hR'fin⟩ := contractionX_args_finite hT hf
  obtain ⟨⟨hTT1, hTT2⟩, hTT3, hTT4⟩ := le_min_iff.mp hT₀ |>.imp le_min_iff.mp le_min_iff.mp
  have hTmax := hTT1.trans htMax
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  obtain ⟨hg, hWd, hWr, _⟩ := contractionY_early S B T ϰ χ ρ m (yKernel p' p) input Sd hd
    hLc hLh hQc hQh hQm hSd hhd
  let Wd := localDetY Sd hd
  let W := localW Sd hd D
  let Δ := localRemY D u - localRemY D u'
  let β := 1 - reg1Of ϰ
  let η := -1 + reg1Of ϰ - kappaOf ϰ
  let ν := -lambdaOf ϰ
  let τ := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let a := ENNReal.ofReal (T ^ ((1 / 2 : ℝ) - lambda1Of ϰ))
  let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  let Z w := solNorm (yAct S) B T β η w
  let P w : Fin 4 → ℝ → Torus2 → Y := ![paraRowOne S B T (thetaOf ϰ) (m + 1) g w K χ cst,
    paraRowTwo S B T (thetaOf ϰ) (m + 1) g w K χ cst,
    paraRowThree S B T (thetaOf ϰ) (m + 1) g w K χ cst,
    paraRowFour S B T (thetaOf ϰ) (m + 1) g w K χ]
  have hsmall : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hreg : reg1Of ϰ ≤ lambdaOf ϰ :=
    pow_le_pow_of_le_one hϰ.1.le hsmall (by decide)
  have h4p : 2 * lambdaOf ϰ ≤ lambda1Of ϰ := by
    have hsq : ϰ ^ (2 : ℕ) ≤ 1 / 4 := by
      convert pow_le_pow_left₀ hϰ.1.le hϰ.2.le 2 using 1; norm_num
    dsimp [lambdaOf, lambda1Of]
    nlinarith [mul_nonneg (sq_nonneg ϰ) (show 0 ≤ 1 / 4 - ϰ ^ 2 by linarith)]
  have hgap : reg1Of ϰ + lambdaOf ϰ ≤ lambda1Of ϰ := by linarith
  have hlam : lambda1Of ϰ ≤ 1 := pow_le_one₀ hϰ.1.le hsmall
  have hκ : 0 ≤ kappaOf ϰ := pow_nonneg hϰ.1.le _
  have hην : η ≤ ν := by dsimp [η, ν]; linarith
  have hbpos : 0 < β := by
    have h : ϰ ^ (32 : ℕ) ≤ ϰ := by
      simpa only [pow_one] using pow_le_pow_of_le_one hϰ.1.le hsmall (by decide : 1 ≤ 32)
    dsimp [β, reg1Of]
    linarith [hϰ.2]
  let shift := ENNReal.ofReal (T ^ ((ν - η) / 2))
  have hShift (v : ℕ → ℝ → Torus2 → Y) : Z v ≤ shift * solNorm (yAct S) B T β ν v :=
    solNorm_le_rpow_mul_of_eta_le hT hην β v
  have hDet : Z Wd ≤ h := contractionY_det_le S B T ϰ _ _ Sd hd (by simp [β, η])
  have hRem (v : LocalUnknowns 𝔤 V) :
      solNorm (yAct S) B T β ν (localRemY D v) ≤ remainderNorm S B T ϰ D v :=
    contractionX_solNorm_pair_le S B T β ν _ _
  have hWFin (v : LocalUnknowns 𝔤 V) (hv : remainderNorm S B T ϰ D v ≠ ⊤) : Z (W v) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hhfin,
      ENNReal.mul_ne_top (ENNReal.ofReal_ne_top : shift ≠ ⊤) hv⟩)
      ((solNorm_add_le β η Wd (localRemY D v)).trans ?_)
    exact add_le_add hDet ((hShift _).trans (mul_le_mul' le_rfl (hRem v)))
  have addEarly (v w : ℕ → ℝ → Torus2 → Y) (hv : VanishesEarly T (1 / 16) v)
      (hw : VanishesEarly T (1 / 16) w) :
      ∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc (0 : ℝ) T,
        t < (1 / 16) / ((2 : ℝ) ^ j) ^ 2 → (v + w) j t = 0 := by
    intro j hj t ht he
    change v j t + w j t = 0
    rw [hv j hj t ⟨ht.1.le, ht.2⟩ he, hw j hj t ⟨ht.1.le, ht.2⟩ he, add_zero]
  have hΔearly : VanishesEarly T (1 / 16) Δ := by
    intro j hj t ht he
    change localRemY D u j t - localRemY D u' j t = 0
    rw [hWr hu j hj t ht he, hWr hu' j hj t ht he, sub_self]
  let N := nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) ν
  have est (w : ℕ → ℝ → Torus2 → Y)
      (hw : ∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc (0 : ℝ) T,
        t < (1 / 16) / ((2 : ℝ) ^ j) ^ 2 → w j t = 0) (i : Fin 4) :
      N (P w i) ≤ ENNReal.ofReal (C i) * τ * Z w * ξ ^ 2 := by
    fin_cases i
    · exact e1 m input hρ hT hTT1 hFlow hLoss hq hp' hp hw
    · exact e2 m input hρ hT hTT2 hFlow hLoss hq hp' hp hw
    · exact e3 m input hρ hT hTT3 hFlow hLoss hq hp' hp hw
    · exact e4 m input hρ hT hTT4 hFlow hLoss hq hp' hp hw
  have hfin (v : LocalUnknowns 𝔤 V) (hv : v ∈ localBall S B T ϰ radius (1 / 16))
      (hR : remainderNorm S B T ϰ D v ≠ ⊤) (i : Fin 4) : N (P (W v) i) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (hWFin v hR)) (by simpa only [pow_two] using ENNReal.mul_ne_top hξfin hξfin))
      (est (W v) (addEarly Wd _ hWd (hWr hv)) i)
  have hτ : τ * shift ≤ a * r := by
    dsimp only [τ, shift, a, r, ν, η]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith))
  have hΔsize : Z Δ ≤ shift * (ENNReal.ofReal 5 * d) :=
    (hShift Δ).trans (mul_le_mul' le_rfl (contractionX_delta_le S B T ϰ hT₁ hϰ.1.le D u u'))
  have boundΔ (i : Fin 4) : N (P Δ i) ≤ ENNReal.ofReal (C i * 5) * factor * d := by
    refine (est Δ (fun j hj t ht => hΔearly j hj t ⟨ht.1.le, ht.2⟩) i).trans ?_
    have hterm : a * ξ ^ 2 * r ≤ factor := le_add_self
    calc
      _ ≤ ENNReal.ofReal (C i) * τ * (shift * (ENNReal.ofReal 5 * d)) * ξ ^ 2 :=
        mul_le_mul' (mul_le_mul' le_rfl hΔsize) le_rfl
      _ = ENNReal.ofReal (C i * 5) * ((τ * shift) * ξ ^ 2) * d := by
        rw [ENNReal.ofReal_mul (hC i).le]
        ac_rfl
      _ ≤ ENNReal.ofReal (C i * 5) * (a * ξ ^ 2 * r) * d := by
        rw [mul_right_comm a]
        exact mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' hτ le_rfl)) le_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hterm) le_rfl
  let XN := nlNorm (yAct S) B K χ T (-1 - reg1Of ϰ) 0
  let Q : Fin 3 → Fin 2 → Bilin := ![specificWhite S, specificBlack S, specificPhi S]
  have hQ (b : Fin 3) : ∀ i, IsYEquivariant S (Q b i) := by
    fin_cases b
    · exact (specific_equivariant S).1
    · exact (specific_equivariant S).2.1
    · exact (specific_equivariant S).2.2.1
  have hgFin := ne_top_of_le_ne_top hξfin (contractionY_linear_le S B T ϰ D).2
  have hDetFin (α η : ℝ) (hb : solNorm (yAct S) B T α η Wd ≤ h) :
      solNorm (yAct S) B T α η Wd ≠ ⊤ := ne_top_of_le_ne_top hhfin hb
  have xFin (v : LocalUnknowns 𝔤 V) (hv : v ∈ localBall S B T ϰ radius (1 / 16))
      (hR : remainderNorm S B T ϰ D v ≠ ⊤) (b : Fin 3) :
      XN (contractionX_forcingSum S B T ϰ m D (W v) b) ≠ ⊤ := by
    have dir (i : Fin 2) :
        XN (contractionX_directionForcing S B T (thetaOf ϰ) (m + 1) g (W v) (Q b) i) ≠ ⊤ := by
      obtain ⟨C, _, e⟩ := hX (Q b i) (hQ b i) χ hχ (1 / 16) (by norm_num)
      refine ne_top_of_le_ne_top ?_ (e (m + 1) hT hTmax hFlow hLoss hp hq hg hWd (hWr hv) i)
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgFin)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
          ⟨hDetFin _ _ (contractionY_det_le S B T ϰ _ _ Sd hd (by simp)),
            hDetFin _ _ (contractionY_det_le S B T ϰ _ _ Sd hd (by simp))⟩,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hR (hRem v))⟩)
    dsimp only [contractionX_forcingSum]
    rw [Fin.sum_univ_two]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨dir 0, dir 1⟩) (nlNorm_add_le K χ _ _ _ _)
  have hθ : thetaOf ϰ ≤ 1 / 2 := by
    exact (pow_le_pow_of_le_one hϰ.1.le hsmall (by decide : 1 ≤ 16)).trans
      ((pow_one ϰ).le.trans hϰ.2.le)
  have hWsub : W u - W u' = Δ := add_sub_add_left_eq_sub _ _ _
  have diff (i : Fin 4) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      P (W u) i t x - P (W u') i t x = P Δ i t x := by
    have hcap j (hj : m + 1 < j) (i : Fin 2) : linDeriv S B g i j t x = 0 := by
      change linDeriv S B D.ansatz.linear i j t x = 0
      rw [(makeEnhancedData_linear_cap S B ϰ T (yKernel p' p) χ ρ m input).1]
      simp [linDeriv, xStructureCappedBlocks, hj.not_ge, covD, torusPartial]
    have hs v (hv : Z v ≠ ⊤) := (contraction_blockSum_summable S B hT hTmax hbpos v hv ht x).of_norm
    have hsum : blockSum T Δ t x = blockSum T (W u) t x - blockSum T (W u') t x := by
      rw [← hWsub]
      exact (hs _ (hWFin u hRfin)).tsum_sub (hs _ (hWFin u' hR'fin))
    have hX (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) :=
      contractionPara_inner_sub S B T ϰ m D K χ (W u) (W u') (j := j) hj ht x
        (xFin u hu hRfin) (xFin u' hu' hR'fin)
    exact contractionPara_algebra S B T _ _ g _ _ Δ K χ cst t x hθ hcap hsum
      (fun j hj => hWsub ▸ (hX j hj).1) (fun j hj => hWsub ▸ (hX j hj).2) i
  rw [← Finset.sum_sub_distrib]
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  simp only [Finset.sum_apply]
  refine (solBlockNorm_sum_le _ _ _ Finset.univ _).trans ?_
  calc
    _ ≤ ∑ i, ENNReal.ofReal (C i * 5) * factor * d :=
      Finset.sum_le_sum fun i _ => (solNorm_le_iff _ _ _).1
        (contraction_block_le S B T ϰ K χ _ _ _ _ (hfin u hu hRfin i) (hfin u' hu' hR'fin i)
          (boundΔ i) (diff i)) j hj
    _ = bound := by
      simp only [bound, factor, d, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
        (fun i _ => mul_nonneg (hC i).le (by norm_num : 0 ≤ (5 : ℝ))), Csum]

private noncomputable def contractionCountertermMap (S : YMHSetting n 𝔤 V) : Y →ₗ[ℝ] Y :=
  let L := LinearMap.pi fun i =>
    (-(1 / (8 * Real.pi)) : ℝ) •
      (casimirGV S (stdOrthonormalBasis ℝ V)).comp (specificLieSlot i)
  (yInl : OneFormVal 𝔤 →L[ℝ] Y).toLinearMap.comp
      ((WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm.toLinearMap.comp L) +
    (yInr : V →L[ℝ] Y).toLinearMap.comp ((-S.mass.toLinearMap).comp specificHiggsSlot)

/-- Internal (G9, L8160 and L8189). The linear counterterm row satisfies the contraction bound. -/
theorem localMap_countertermRow_contraction_le (S : YMHSetting n 𝔤 V) :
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
          let ξ := enhancedDataSize S B ϰ T D
          let h := detBlockSize S B T ϰ Sd hd
          let R := remainderNorm S B T ϰ D u
          let R' := remainderNorm S B T ϰ D u'
          let bound := ENNReal.ofReal C * contractionFactor T ϰ ξ h R R' *
            localUnknownsDist S B T ϰ u u'
          let K := yKernel q p
          let F v := countertermRowForcing S
            (linSum T (m + 1) D.ansatz.linear + blockSum T (localW Sd hd D v))
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
            (blockDuhamel K χ (F u) - blockDuhamel K χ (F u')) ≤ bound := by
  filter_upwards [nlCounterterm_linear_le S] with C₀ hP
  filter_upwards [hP, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ϰ hP hϰ
  intro χ hχ
  obtain ⟨C, hc, hP⟩ := hP (contractionCountertermMap S) χ hχ
  refine ⟨1 / 128, by norm_num, le_rfl, C * 5, by positivity, ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u u' radius _ _ hT hTmax hFlow hLoss hq _ hp
    _ _ _ _ _ _ _ hu hu' D ξ h R R' bound K F
  let d := localUnknownsDist S B T ϰ u u'
  let factor := contractionFactor T ϰ ξ h R R'
  by_cases he : u = u'
  · simp only [he, sub_self, contractionX_solNorm_zero, zero_le]
  by_cases hf : factor = ⊤
  · have hd : d ≠ 0 := fun hz => he (eq_of_localUnknownsDist_eq_zero S B (by norm_num) hu hu' hz)
    change _ ≤ ENNReal.ofReal (C * 5) * factor * d
    rw [hf, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)), ENNReal.top_mul hd]
    exact le_top
  obtain ⟨hξ, hh, hR, hR'⟩ := contractionX_args_finite hT hf
  let Wd := localDetY Sd hd
  let W := localW Sd hd D
  let Δ := localRemY D u - localRemY D u'
  let L := contractionCountertermMap S
  let τ := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let a := ENNReal.ofReal (T ^ ((1 / 2 : ℝ) - lambda1Of ϰ))
  let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  let β := 1 - reg1Of ϰ
  let η := -lambdaOf ϰ
  let Z w := solNorm (yAct S) B T β η w
  let N := nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) η
  have hdFin : solNorm (yAct S) B T (5 * kappaOf ϰ) η Wd ≠ ⊤ :=
    ne_top_of_le_ne_top hh (contractionY_det_le S B T ϰ _ _ Sd hd (by simp [η]))
  have hrFin (v : LocalUnknowns 𝔤 V) (hv : remainderNorm S B T ϰ D v ≠ ⊤) :
      Z (localRemY D v) ≠ ⊤ := ne_top_of_le_ne_top hv (contractionX_solNorm_pair_le S B T β η _ _)
  have hg := ne_top_of_le_ne_top hξ (contractionY_linear_le S B T ϰ D).2
  have est (z : LocalUnknowns 𝔤 V) (hz : remainderNorm S B T ϰ D z ≠ ⊤) : N (F z) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (hP (U := D.ansatz.linear) (Wd := Wd)
      (Wr := localRemY D z) (m + 1) hT hTmax hFlow hLoss hp (Or.inl hq))
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hg, hdFin⟩,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hrFin z hz)⟩)
  refine contraction_block_le S B T ϰ K χ _ _ (fun t x => L (blockSum T Δ t x)) _
    (est u hR) (est u' hR') ?_ ?_
  · have e := hP (U := 0) (Wd := 0) (Wr := Δ) 0 hT hTmax hFlow hLoss hp (Or.inl hq)
    dsimp only at e
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add, contractionX_solNorm_zero] at e
    have hz : modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) (0 : ℕ → ℝ → Torus2 → Y) = 0 :=
      le_antisymm ((modSolNorm_le_iff _ _ _).2 fun j _ => (modSolBlockNorm_zero _ _ _).le) bot_le
    simp only [hz, zero_add] at e
    refine e.trans ?_
    have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
    have gain : τ ≤ a := contraction_gain_le hT hT₁
    have term : a * r ≤ factor := le_add_right le_add_self
    calc
      _ ≤ ENNReal.ofReal C * a * (r * (ENNReal.ofReal 5 * d)) :=
        mul_le_mul' (mul_le_mul' le_rfl gain) (mul_le_mul' le_rfl
          (contractionX_delta_le S B T ϰ hT₁ hϰ.1.le D u u'))
      _ = ENNReal.ofReal (C * 5) * (a * r) * d := by rw [ENNReal.ofReal_mul hc.le]; ac_rfl
      _ ≤ bound := mul_le_mul' (mul_le_mul' le_rfl term) le_rfl
  · intro t ht x
    have hκ : 0 < 5 * kappaOf ϰ := by exact mul_pos (by norm_num) (pow_pos hϰ.1 _)
    have hβ : 0 < β := sub_pos.mpr (pow_lt_one₀ hϰ.1.le hϰ.2 (by decide))
    have sum (z : LocalUnknowns 𝔤 V) (hz : remainderNorm S B T ϰ D z ≠ ⊤) :
        Summable fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} => W z j t x :=
      (contraction_blockSum_summable S B hT hTmax hκ Wd hdFin ht x).of_norm.add
        (contraction_blockSum_summable S B hT hTmax hβ _ (hrFin z hz) ht x).of_norm
    have hw : W u - W u' = Δ := add_sub_add_left_eq_sub _ _ _
    have heq : blockSum T (W u) t x - blockSum T (W u') t x = blockSum T Δ t x := by
      rw [← hw]
      exact ((sum u hR).tsum_sub (sum u' hR')).symm
    change L (_ + blockSum T (W u) t x) - L (_ + blockSum T (W u') t x) = _
    rw [← map_sub, add_sub_add_left_eq_sub, heq]

end YangMillsGlobal.Proofs
