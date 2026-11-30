/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundRegularity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import YangMillsGlobal.YMFlow.DeTurck.Translation
import YangMillsGlobal.YMFlow.DeTurck.Persistence
import YangMillsGlobal.YMFlow.AdmissibleTimeScale
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial first-jet gain for nonlinear mild heat paths -/

public section

open Filter Set
open scoped Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable local instance chartJetCoefficientDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance chartJetCoefficientDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance chartJetCoefficientFieldsGroup :
    NormedAddCommGroup (TorusJetFields E) := inferInstance

noncomputable local instance chartJetCoefficientFieldsSpace :
    NormedSpace ℝ (TorusJetFields E) := inferInstance

noncomputable local instance chartJetCoefficientFieldPathGroup (T : ℝ) :
    NormedAddCommGroup C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance

noncomputable local instance chartJetCoefficientFieldPathSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance

private theorem exists_weightedJetCoefficientCLM {T : ℝ} (hT₁ : T ≤ 1)
    (A : C(Icc (0 : ℝ) T × Torus2, (E × ((Fin 2 → ℝ) →L[ℝ] E)) →L[ℝ] E)) :
    ∃ L : C(Icc (0 : ℝ) T, TorusJetFields E) →L[ℝ] C(Icc (0 : ℝ) T, C(Torus2, E)),
      ‖L‖ ≤ ‖A‖ ∧ ∀ u t x,
        L u t x = A (t, x) ((t : ℝ) ^ (1 / 2 : ℝ) • (u t).1 x, (u t).2 x) := by
  let I := Icc (0 : ℝ) T
  let X := C(I, C(Torus2, E))
  let Y := C(I, TorusJetFields E)
  let Pw (t : I) := (t : ℝ) ^ (1 / 2 : ℝ)
  have hPw : Continuous Pw :=
    (Real.continuous_rpow_const (by norm_num)).comp continuous_subtype_val
  let f (u : Y) (tx : I × Torus2) :=
    A tx (Pw tx.1 • (u tx.1).1 tx.2, (u tx.1).2 tx.2)
  have hf (u : Y) : Continuous (f u) := by
    have h₁ : Continuous (fun tx : I × Torus2 => (u tx.1).1 tx.2) :=
      continuous_eval.comp ((u.continuous.fst.comp continuous_fst).prodMk continuous_snd)
    have h₂ : Continuous (fun tx : I × Torus2 => (u tx.1).2 tx.2) :=
      continuous_eval.comp ((u.continuous.snd.comp continuous_fst).prodMk continuous_snd)
    exact A.continuous.clm_apply (((hPw.comp continuous_fst).smul h₁).prodMk h₂)
  let F₀ (u : Y) (t : I) : C(Torus2, E) :=
    ⟨fun x => f u (t, x), (hf u).comp (continuous_const.prodMk continuous_id)⟩
  let F (u : Y) : X := ⟨F₀ u, ContinuousMap.continuous_of_continuous_uncurry _ (hf u)⟩
  have hF (u : Y) (t : I) (x : Torus2) :
      F u t x = A (t, x) (Pw t • (u t).1 x, (u t).2 x) := rfl
  let L₀ : Y →ₗ[ℝ] X :=
    { toFun := F
      map_add' := by
        intro u v
        apply ContinuousMap.ext
        intro t
        apply ContinuousMap.ext
        intro x
        change F (u + v) t x = F u t x + F v t x
        rw [hF, hF, hF]
        have hZ : (Pw t • ((u + v) t).1 x, ((u + v) t).2 x) =
            (Pw t • (u t).1 x, (u t).2 x) + (Pw t • (v t).1 x, (v t).2 x) := by
          exact Prod.ext (smul_add ..) rfl
        rw [hZ, map_add]
      map_smul' := by
        intro m u
        apply ContinuousMap.ext
        intro t
        apply ContinuousMap.ext
        intro x
        change F (m • u) t x = m • F u t x
        rw [hF, hF]
        have hZ : (Pw t • ((m • u) t).1 x, ((m • u) t).2 x) =
            m • (Pw t • (u t).1 x, (u t).2 x) := by
          exact Prod.ext (smul_comm ..) rfl
        rw [hZ, map_smul] }
  have hBound (u : Y) : ‖L₀ u‖ ≤ ‖A‖ * ‖u‖ := by
    apply (ContinuousMap.norm_le (L₀ u) (mul_nonneg (norm_nonneg A) (norm_nonneg u))).mpr
    intro t
    apply (ContinuousMap.norm_le (L₀ u t) (mul_nonneg (norm_nonneg A) (norm_nonneg u))).mpr
    intro x
    change ‖F u t x‖ ≤ ‖A‖ * ‖u‖
    rw [hF]
    apply ((A (t, x)).le_opNorm _).trans
    apply mul_le_mul (A.norm_coe_le_norm _) _ (norm_nonneg _) (norm_nonneg _)
    rw [Prod.norm_def]
    apply max_le
    · have hPow0 : 0 ≤ Pw t := Real.rpow_nonneg t.2.1 _
      have hPow1 : Pw t ≤ 1 := by
        exact Real.rpow_le_one (t.2.1) (t.2.2.trans hT₁) (by norm_num)
      rw [norm_smul, Real.norm_of_nonneg hPow0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hPow1).trans
        (((u t).1.norm_coe_le_norm x).trans
          ((le_max_left ..).trans (u.norm_coe_le_norm t)))
    · exact ((u t).2.norm_coe_le_norm x).trans ((le_max_right ..).trans (u.norm_coe_le_norm t))
  exact ⟨L₀.mkContinuous ‖A‖ hBound, L₀.mkContinuous_norm_le (norm_nonneg A) hBound, hF⟩

private theorem exists_short_weightedJetDuhamel [CompleteSpace E] (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ δ →
      ∃ Q : C(Icc (0 : ℝ) T, C(Torus2, E)) →L[ℝ] C(Icc (0 : ℝ) T, TorusJetFields E),
        ‖Q‖ * M ≤ 1 / 4 ∧
        ∀ f (t : Icc (0 : ℝ) T),
          Q f t = roughJetWeight 0 t (roughFlatJetDuhamel hT (1 / 2) f t) := by
  obtain ⟨C, hC, hQ⟩ := exists_roughFlatJetDuhamelCLM (E := E)
    0 (1 / 2) le_rfl (by norm_num)
  have hContinuity : Continuous (fun t : ℝ => C * M * t ^ (1 / 2 : ℝ)) :=
    (Real.continuous_rpow_const (show 0 ≤ (1 / 2 : ℝ) by norm_num)).const_mul (C * M)
  have hLimit := (hContinuity.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  have hSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, C * M * t ^ (1 / 2 : ℝ) < 1 / 4 := by
    rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] at hLimit
    exact hLimit.eventually_lt_const (by norm_num)
  have hI : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨δ, hδ, hδSmall⟩ := (hI.and hSmall).exists
  refine ⟨δ, hδ, ?_⟩
  intro T hT hTδ
  obtain ⟨Q, hQnorm, hQeq⟩ := hQ hT (hTδ.trans hδ.2)
  refine ⟨Q, ?_, hQeq⟩
  have hPow : 1 + (0 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hPow] at hQnorm
  calc
    _ ≤ (C * T ^ (1 / 2 : ℝ)) * M := mul_le_mul_of_nonneg_right hQnorm hM
    _ = C * M * T ^ (1 / 2 : ℝ) := mul_right_comm ..
    _ ≤ C * M * δ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hT hTδ (by norm_num)) (mul_nonneg hC hM)
    _ ≤ _ := hδSmall.le

end YangMillsGlobal

open Set MeasureTheory
open scoped Interval

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance chartTranslatedJetSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

private theorem chartJetDuhamel_apply_map {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (L : C(Torus2, E) →L[ℝ] C(Torus2, E))
    (M : torusC1Submodule E →L[ℝ] torusC1Submodule E)
    (hComm : ∀ t (g : C(Torus2, E)), M (flatHeatSmoothing E t g) = flatHeatSmoothing E t (L g))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (t : Icc (0 : ℝ) T) :
    M (roughFlatJetDuhamel hT 0 f t) =
      roughFlatJetDuhamel hT 0 (L.compLeftContinuous ℝ _ f) t := by
  by_cases ht : 0 < (t : ℝ)
  · have hInt := intervalIntegrable_roughFlatJetDuhamel hT hT₁ zero_lt_one f ⟨ht, t.2.2⟩
    change M (∫ s in 0..(t : ℝ), flatHeatSmoothing E (t - s) (roughHeatUnweight hT 0 f s)) =
      ∫ s in 0..(t : ℝ), flatHeatSmoothing E (t - s)
        (roughHeatUnweight hT 0 (L.compLeftContinuous ℝ _ f) s)
    rw [← M.intervalIntegral_comp_comm hInt]
    apply intervalIntegral.integral_congr_Ioo_of_le t.2.1
    intro s hs
    change M (flatHeatSmoothing E (t - s) (roughHeatUnweight hT 0 f s)) =
      flatHeatSmoothing E (t - s) (roughHeatUnweight hT 0 (L.compLeftContinuous ℝ _ f) s)
    rw [hComm]
    let s' : Icc (0 : ℝ) T := ⟨s, hs.1.le, hs.2.le.trans t.2.2⟩
    change flatHeatSmoothing E (t - s) (L ((s ^ (-(0 : ℝ))) • IccExtend hT f s')) =
      flatHeatSmoothing E (t - s) ((s ^ (-(0 : ℝ))) • IccExtend hT (L.compLeftContinuous ℝ _ f) s')
    rw [IccExtend_val hT f s', IccExtend_val hT (L.compLeftContinuous ℝ _ f) s']
    simp only [neg_zero, Real.rpow_zero, one_smul, ContinuousLinearMap.compLeftContinuous_apply]
    rfl
  · have ht₀ : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.2.1
    simp only [ht₀, roughFlatJetDuhamel, intervalIntegral.integral_same, map_zero]

private theorem chartRoughFlatJetDuhamel_reweight_half {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (t : Icc (0 : ℝ) T) :
    roughFlatJetDuhamel hT 0 f t = roughFlatJetDuhamel hT (1 / 2)
      ⟨fun s => (s : ℝ) ^ (1 / 2 : ℝ) • f s,
        ((Real.continuous_rpow_const (by norm_num)).comp continuous_subtype_val).smul f.continuous⟩
      t := by
  let f' : C(Icc (0 : ℝ) T, C(Torus2, E)) :=
    ⟨fun s => (s : ℝ) ^ (1 / 2 : ℝ) • f s,
      ((Real.continuous_rpow_const (by norm_num)).comp continuous_subtype_val).smul f.continuous⟩
  change roughFlatJetDuhamel hT 0 f t = roughFlatJetDuhamel hT (1 / 2) f' t
  rw [roughFlatJetDuhamel, roughFlatJetDuhamel]
  apply intervalIntegral.integral_congr_Ioo_of_le t.2.1
  intro s hs
  let s' : Icc (0 : ℝ) T := ⟨s, hs.1.le, hs.2.le.trans t.2.2⟩
  change flatHeatSmoothing E (t - s) (s ^ (-(0 : ℝ)) • IccExtend hT f s') =
    flatHeatSmoothing E (t - s) (s ^ (-(1 / 2 : ℝ)) • IccExtend hT f' s')
  rw [IccExtend_val hT f s', IccExtend_val hT f' s']
  change flatHeatSmoothing E (t - s) (s ^ (-(0 : ℝ)) • f s') =
    flatHeatSmoothing E (t - s) (s ^ (-(1 / 2 : ℝ)) • (s ^ (1 / 2 : ℝ) • f s'))
  simp only [neg_zero, Real.rpow_zero, one_smul, smul_smul, ← Real.rpow_add hs.1,
    neg_add_cancel]

private theorem torusTranslate_sub_roughFlatJetMild
    {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1) (a : Torus2) (m : ℝ)
    (g : torusC1Submodule E) (J : C(Icc (0 : ℝ) T, torusC1Submodule E))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E)))
    (hJ : ∀ (t : Icc (0 : ℝ) T), J t = flatHeatC1 t g + roughFlatJetDuhamel hT 0 f t) :
    ∃ f' : C(Icc (0 : ℝ) T, C(Torus2, E)),
      (∀ t, f' t = (t : ℝ) ^ (1 / 2 : ℝ) • (m • (torusTranslate a (f t) - f t))) ∧
      ∀ (t : Icc (0 : ℝ) T),
        m • (torusTranslateJet a (J t) - J t) =
          flatHeatC1 t (m • (torusTranslateJet a g - g)) +
            roughFlatJetDuhamel hT (1 / 2) f' t := by
  let I := Icc (0 : ℝ) T
  let L : C(Torus2, E) →L[ℝ] C(Torus2, E) :=
    m • (torusTranslate a - ContinuousLinearMap.id ℝ _)
  let M : torusC1Submodule E →L[ℝ] torusC1Submodule E :=
    m • (torusTranslateJet a - ContinuousLinearMap.id ℝ _)
  let f₀ : C(I, C(Torus2, E)) := L.compLeftContinuous ℝ _ f
  let f' : C(I, C(Torus2, E)) :=
    ⟨fun t => (t : ℝ) ^ (1 / 2 : ℝ) • f₀ t,
      ((Real.continuous_rpow_const (by norm_num)).comp continuous_subtype_val).smul f₀.continuous⟩
  have hComm (r : ℝ) (v : C(Torus2, E)) :
      M (flatHeatSmoothing E r v) = flatHeatSmoothing E r (L v) := by
    simp only [M, L, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, torusTranslateJet_smoothing, map_smul, map_sub]
  have hHeat (r : ℝ) : M (flatHeatC1 r g) = flatHeatC1 r (M g) := by
    apply torusC1_ext_value
    intro x
    change (m • ((torusTranslateJet a (flatHeatC1 r g)).1.1 - (flatHeatC1 r g).1.1)) x =
      (flatHeatC1 r (M g)).1.1 x
    rw [torusTranslateJet_flatHeatC1, flatHeatC1_value, flatHeatC1_value, flatHeatC1_value]
    change _ = flatHeatOperator r (m • ((torusTranslateJet a g).1.1 - g.1.1)) x
    rw [map_smul, map_sub]
  refine ⟨f', fun t => rfl, fun t => ?_⟩
  have hTrans : M (roughFlatJetDuhamel hT 0 f t) = roughFlatJetDuhamel hT 0 f₀ t :=
    chartJetDuhamel_apply_map hT hT₁ L M hComm f t
  have hWeight : roughFlatJetDuhamel hT 0 f₀ t = roughFlatJetDuhamel hT (1 / 2) f' t :=
    chartRoughFlatJetDuhamel_reweight_half hT f₀ t
  change M (J t) = flatHeatC1 t (M g) + roughFlatJetDuhamel hT (1 / 2) f' t
  rw [hJ t, map_add, hHeat, hTrans, hWeight]

end YangMillsGlobal

open Filter
open scoped Topology

namespace YangMillsGlobal

private theorem tendsto_zero_of_affine_eq_of_relative_residual
    {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter ι}
    (Q : X →L[ℝ] Y) (L : Y →L[ℝ] X) (hQL : ‖Q‖ * ‖L‖ ≤ 1 / 4)
    {a u : ι → Y} {g r : ι → X} {a₀ : Y} {g₀ : X}
    (ha : Tendsto a l (𝓝 a₀)) (hg : Tendsto g l (𝓝 g₀))
    (heq : ∀ᶠ i in l, u i = a i + Q (L (u i) + g i + r i))
    {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ‖r i‖ ≤ ε * (‖u i‖ + B)) :
    Tendsto r l (𝓝 0) := by
  let η : ℝ := 1 / (4 * (1 + ‖Q‖))
  have hDen : 0 < 4 * (1 + ‖Q‖) := by positivity
  have hη : 0 < η := div_pos zero_lt_one hDen
  have hQη : ‖Q‖ * η ≤ 1 / 4 := by
    rw [show ‖Q‖ * η = ‖Q‖ / (4 * (1 + ‖Q‖)) from mul_one_div _ _]
    rw [div_le_iff₀ hDen]
    linarith
  let A : ℝ := ‖a₀‖ + 1
  let G : ℝ := ‖g₀‖ + 1
  let M : ℝ := 2 * (A + ‖Q‖ * (G + η * B))
  have hM : 0 ≤ M := by
    dsimp only [M, A, G]
    positivity
  have ha' : ∀ᶠ i in l, ‖a i‖ < A := ha.norm.eventually_lt_const (by dsimp [A]; linarith)
  have hg' : ∀ᶠ i in l, ‖g i‖ < G := hg.norm.eventually_lt_const (by dsimp [G]; linarith)
  have hU : ∀ᶠ i in l, ‖u i‖ ≤ M := by
    filter_upwards [heq, ha', hg', hr η hη] with i hi hai hgi hri
    have h₁ : (‖Q‖ * ‖L‖) * ‖u i‖ ≤ (1 / 4 : ℝ) * ‖u i‖ :=
      mul_le_mul_of_nonneg_right hQL (norm_nonneg _)
    have h₂ : (‖Q‖ * η) * ‖u i‖ ≤ (1 / 4 : ℝ) * ‖u i‖ :=
      mul_le_mul_of_nonneg_right hQη (norm_nonneg _)
    have hb : ‖u i‖ ≤ A + ‖Q‖ * (‖L‖ * ‖u i‖ + G + η * (‖u i‖ + B)) := calc
      _ = ‖a i + Q (L (u i) + g i + r i)‖ := congrArg (fun y : Y => ‖y‖) hi
      _ ≤ ‖a i‖ + ‖Q‖ * ‖L (u i) + g i + r i‖ :=
        (norm_add_le ..).trans (add_le_add le_rfl (Q.le_opNorm _))
      _ ≤ _ := by
        refine add_le_add hai.le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact (norm_add_le ..).trans (add_le_add
          ((norm_add_le ..).trans (add_le_add (L.le_opNorm _) hgi.le)) hri)
    have hb' : ‖u i‖ ≤ A + ‖Q‖ * (G + η * B) +
        ((‖Q‖ * ‖L‖) * ‖u i‖ + (‖Q‖ * η) * ‖u i‖) :=
      hb.trans_eq (by ring)
    dsimp only [M]
    linarith only [hb', h₁, h₂]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hPos : 0 < M + B + 1 := by linarith
  let θ := ε / (M + B + 1)
  have hθ : 0 < θ := div_pos hε hPos
  filter_upwards [hU, hr θ hθ] with i hui hri
  rw [dist_zero_right]
  refine hri.trans_lt ?_
  calc
    _ ≤ θ * (M + B) := mul_le_mul_of_nonneg_left (add_le_add hui le_rfl) hθ.le
    _ < θ * (M + B + 1) :=
      mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hθ
    _ = ε := div_mul_cancel₀ ε hPos.ne'

end YangMillsGlobal

open Filter Set
open scoped Topology

namespace YangMillsGlobal

private theorem exists_uniform_fderiv_remainder_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U K : Set X} (hOpen : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : X → Y} (hF : ContDiffOn ℝ 1 F U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y : X, dist y x < δ →
      ‖F y - F x - fderiv ℝ F x (y - x)‖ ≤ ε * ‖y - x‖ := by
  obtain ⟨r, hr, hThick⟩ := hK.exists_cthickening_subset_open hOpen hKU
  let C := Metric.cthickening r K
  have hC : IsCompact C := hK.cthickening
  have hCont := (hF.continuousOn_fderiv_of_isOpen hOpen le_rfl).mono hThick
  obtain ⟨η, hη, hClose⟩ :=
    Metric.uniformContinuousOn_iff.mp (hC.uniformContinuousOn_of_continuous hCont) ε hε
  refine ⟨min r η, lt_min hr hη, fun x hx y hy => ?_⟩
  let B := Metric.ball x (min r η)
  have hBC : B ⊆ C := by
    intro z hz
    exact Metric.mem_cthickening_of_dist_le z x r K hx
      ((Metric.mem_ball.mp hz).le.trans (min_le_left _ _))
  have hxB : x ∈ B := Metric.mem_ball_self (lt_min hr hη)
  have hDer (z : X) (hz : z ∈ B) : HasFDerivWithinAt F (fderiv ℝ F z) B z := by
    have hd := (hF.contDiffAt (hOpen.mem_nhds (hThick (hBC hz)))).differentiableAt one_ne_zero
    exact hd.hasFDerivAt.hasFDerivWithinAt
  have hBound (z : X) (hz : z ∈ B) : ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hClose z (hBC hz) x (hBC hxB)
      ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))).le
  exact (convex_ball x (min r η)).norm_image_sub_le_of_norm_hasFDerivWithin_le' hDer hBound
    hxB (Metric.mem_ball.mpr hy)

private theorem hasDerivAt_continuousMap_of_pointwise_at_zero
    {K E : Type*} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F D : ℝ → C(K, E))
    (hD : ContinuousAt D 0)
    (hPoint : ∀ t x, HasDerivAt (fun r => F r x) (D t x) t) :
    HasDerivAt F (D 0) 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hBall⟩ :=
    Metric.mem_nhds_iff.mp (hD (Metric.ball_mem_nhds (D 0) hc))
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with t ht
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).mpr
  intro x
  let f (r : ℝ) := F r x - r • D 0 x
  have hf (r : ℝ) (_hr : r ∈ Metric.ball 0 δ) :
      HasDerivWithinAt f (D r x - D 0 x) (Metric.ball 0 δ) r := by
    apply HasDerivAt.hasDerivWithinAt
    exact (hPoint r x).sub (by
      simpa only [id_eq, one_smul] using (hasDerivAt_id r).smul_const (D 0 x))
  have hNorm (r : ℝ) (hr : r ∈ Metric.ball 0 δ) : ‖D r x - D 0 x‖ ≤ c := by
    calc
      _ ≤ ‖D r - D 0‖ := by
        simpa only [ContinuousMap.sub_apply] using (D r - D 0).norm_coe_le_norm x
      _ ≤ c := by
        exact le_of_lt (by
          simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hBall hr)
  have h := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le hf hNorm
    (Metric.mem_ball_self hδ) ht
  have hSwap : F t x - t • D 0 x - F 0 x = F t x - F 0 x - t • D 0 x :=
    sub_right_comm ..
  simp only [f, zero_smul, sub_zero, hSwap] at h
  simpa only [sub_zero, ContinuousMap.sub_apply, ContinuousMap.smul_apply] using h

end YangMillsGlobal

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type*} [TopologicalSpace I] [CompactSpace I]

private noncomputable def chartCurryCLM :
    C(I × Torus2, E) →L[ℝ] C(I, C(Torus2, E)) := by
  let L : C(I × Torus2, E) →ₗ[ℝ] C(I, C(Torus2, E)) :=
    { toFun := ContinuousMap.curry
      map_add' := fun _ _ => ContinuousMap.ext fun _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => ContinuousMap.ext fun _ => rfl }
  refine L.mkContinuous 1 fun f => ?_
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  exact fun x => f.norm_coe_le_norm (t, x)

private theorem chartCurryCLM_apply (f : C(I × Torus2, E)) (t : I) (x : Torus2) :
    chartCurryCLM f t x = f (t, x) := rfl

private theorem exists_uniform_torusTranslateFirstJet_derivative (j : Fin 2)
    (J : C(I, torusC1Submodule E)) :
    ∃ (F : ℝ → C(I, C(Torus2, E))) (D : C(I, C(Torus2, E))),
      (∀ q t x, F q t x = (J t).1.1 (x + torusProj (q • Pi.single j 1))) ∧
      (∀ t x, D t x = torusFirstJetPartialCLM j (J t) x) ∧ HasDerivAt F D 0 := by
  let e : Fin 2 → ℝ := Pi.single j 1
  let a (q : ℝ) := torusProj (q • e)
  let xq (p : ℝ × (I × Torus2)) := p.2.2 + a p.1
  have ha : Continuous a :=
    torusProj_isOpenQuotientMap.continuous.comp (continuous_id.smul continuous_const)
  have hxq : Continuous xq := (continuous_snd.comp continuous_snd).add (ha.comp continuous_fst)
  have hJ : Continuous (fun p : ℝ × (I × Torus2) => J p.2.1) :=
    J.continuous.comp (continuous_fst.comp continuous_snd)
  let FA (p : ℝ × (I × Torus2)) := (J p.2.1).1.1 (xq p)
  let DA (p : ℝ × (I × Torus2)) := torusFirstJetPartialCLM j (J p.2.1) (xq p)
  have hFA : Continuous FA := by
    apply (continuous_eval.comp (((torusC1ValueCLM (E := E)).continuous.comp hJ).prodMk hxq)).congr
    intro p
    simp only [FA, Function.comp_apply, torusC1ValueCLM_apply]
  have hDA : Continuous DA :=
    continuous_eval.comp (((torusFirstJetPartialCLM j).continuous.comp hJ).prodMk hxq)
  let F (q : ℝ) : C(I × Torus2, E) := ⟨fun p => FA (q, p),
    hFA.comp (continuous_const.prodMk continuous_id)⟩
  let D (q : ℝ) : C(I × Torus2, E) := ⟨fun p => DA (q, p),
    hDA.comp (continuous_const.prodMk continuous_id)⟩
  have hD : Continuous D := ContinuousMap.continuous_of_continuous_uncurry D hDA
  have hPoint (q : ℝ) (p : I × Torus2) : HasDerivAt (fun r => F r p) (D q p) q := by
    obtain ⟨y, hy⟩ := torusProj_surjective p.2
    let U := J p.1
    have hLine : HasDerivAt (fun r : ℝ => y + r • e) e q := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id q).smul_const e).const_add y
    have hDer := (U.2 (y + q • e)).comp_hasDerivAt q hLine
    have hAdd (r : ℝ) : torusProj (y + r • e) = p.2 + a r := by
      rw [← hy]
      rfl
    change HasDerivAt (fun r => U.1.1 (torusProj (y + r • e)))
      (U.1.2 (torusProj (y + q • e)) e) q at hDer
    simp only [hAdd] at hDer
    change HasDerivAt (fun r => U.1.1 (p.2 + a r))
      (torusFirstJetPartialCLM j U (p.2 + a q)) q
    rw [torusFirstJetPartialCLM_apply, torusPartial_eq_torusC1Submodule_snd]
    exact hDer
  have h := hasDerivAt_continuousMap_of_pointwise_at_zero F D hD.continuousAt hPoint
  refine ⟨fun q => chartCurryCLM (F q), chartCurryCLM (D 0), fun _ _ _ => rfl, ?_, ?_⟩
  · intro t x
    rw [chartCurryCLM_apply]
    change torusFirstJetPartialCLM j (J t) (x + a 0) = _
    have h0 : a 0 = 0 := by
      ext k
      simp only [a, zero_smul, torusProj, Pi.zero_apply, AddCircle.coe_zero]
    rw [h0, add_zero]
  · exact (chartCurryCLM (E := E) (I := I)).hasFDerivAt.comp_hasDerivAt 0 h

end YangMillsGlobal

namespace YangMillsGlobal

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance chartWeightedTranslateJetSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

private theorem exists_weighted_torusTranslateJetMild
    {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1) (i : Fin 2)
    (J : C(Icc (0 : ℝ) T, torusC1Submodule E))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E)))
    (hJ : ∀ (t : Icc (0 : ℝ) T), J t =
      flatHeatC1 t (J ⟨0, le_rfl, hT⟩) + roughFlatJetDuhamel hT 0 f t)
    (H : C(Torus2, E) →L[ℝ] C(Icc (0 : ℝ) T, TorusJetFields E))
    (hH₀ : ∀ g, H g ⟨0, le_rfl, hT⟩ = (g, 0))
    (hH : ∀ g (t : Icc (0 : ℝ) T), 0 < (t : ℝ) →
      H g t = roughJetWeight 0 t (flatHeatSmoothing E t g))
    (Q : C(Icc (0 : ℝ) T, C(Torus2, E)) →L[ℝ] C(Icc (0 : ℝ) T, TorusJetFields E))
    (hQ : ∀ g (t : Icc (0 : ℝ) T), Q g t =
      roughJetWeight 0 t (roughFlatJetDuhamel hT (1 / 2) g t)) :
    ∃ (W : ℝ → C(Icc (0 : ℝ) T, TorusJetFields E))
      (F : ℝ → C(Icc (0 : ℝ) T, C(Torus2, E))),
      ∀ q : ℝ,
        (∀ (t : Icc (0 : ℝ) T), W q t = roughJetWeight 0 t
          (q⁻¹ • (torusTranslateJet (torusProj (q • Pi.single i 1)) (J t) - J t))) ∧
        (∀ (t : Icc (0 : ℝ) T) x, F q t x =
          (t : ℝ) ^ (1 / 2 : ℝ) • (q⁻¹ • (f t (x + torusProj (q • Pi.single i 1)) - f t x))) ∧
        W q = H (W q ⟨0, le_rfl, hT⟩).1 + Q (F q) := by
  let I := Icc (0 : ℝ) T
  let t₀ : I := ⟨0, le_rfl, hT⟩
  let a (q : ℝ) := torusProj (q • Pi.single i 1)
  let K (q : ℝ) t := q⁻¹ • (torusTranslateJet (a q) (J t) - J t)
  have hK (q : ℝ) : Continuous (K q) :=
    (((torusTranslateJet (a q)).continuous.comp J.continuous).sub J.continuous).const_smul q⁻¹
  let P (t : I) := (t : ℝ) ^ (1 / 2 : ℝ)
  have hP : Continuous P :=
    (Real.continuous_rpow_const (by norm_num)).comp continuous_subtype_val
  let W (q : ℝ) : C(I, TorusJetFields E) :=
    ⟨fun t => ((K q t).1.1, P t • (K q t).1.2),
      ((continuous_fst.comp (continuous_subtype_val.comp (hK q))).prodMk
        (hP.smul (continuous_snd.comp (continuous_subtype_val.comp (hK q)))))⟩
  have hW (q : ℝ) (t : I) : W q t = roughJetWeight 0 t (K q t) := by
    simp [W, P, roughJetWeight]
  have hTrans (q : ℝ) := torusTranslate_sub_roughFlatJetMild hT hT₁ (a q) q⁻¹ (J t₀) J f hJ
  choose F hF hEq using hTrans
  refine ⟨W, F, fun q => ⟨hW q, ?_, ?_⟩⟩
  · intro t x
    rw [hF, ContinuousMap.smul_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      torusTranslate_apply]
  · apply ContinuousMap.ext
    intro t
    change W q t = H (W q t₀).1 t + Q (F q) t
    rw [hW q t, hW q t₀, hQ]
    have hZero : roughJetWeight 0 (t₀ : ℝ) (K q t₀) = ((K q t₀).1.1, 0) := by
      simp only [t₀, roughJetWeight, Real.rpow_zero, one_smul, zero_add,
        Real.zero_rpow (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
      apply Prod.ext
      · rfl
      · change (0 : ℝ) • (K q t₀).1.2 = 0
        exact zero_smul ℝ (K q t₀).1.2
    rw [hZero]
    by_cases ht : 0 < (t : ℝ)
    · rw [hH _ _ ht]
      have hE : flatHeatSmoothing E t (K q t₀).1.1 = flatHeatC1 t (K q t₀) := by
        apply torusC1_ext_value
        intro x
        rw [flatHeatSmoothing_value ht, flatHeatC1_value]
      rw [hE]
      change roughJetWeight 0 t (K q t) =
        roughJetWeight 0 t (flatHeatC1 t (K q t₀)) +
          roughJetWeight 0 t (roughFlatJetDuhamel hT (1 / 2) (F q) t)
      have hh : K q t = flatHeatC1 t (K q t₀) + roughFlatJetDuhamel hT (1 / 2) (F q) t :=
        hEq q t
      conv_lhs => rw [hh]
      exact Prod.ext (smul_add ..) (smul_add ..)
    · have ht₀ : t = t₀ := Subtype.ext (le_antisymm (le_of_not_gt ht) t.2.1)
      subst t
      rw [hZero, hH₀]
      change ((K q t₀).1.1, 0) = _ + roughJetWeight 0 0 (roughFlatJetDuhamel hT (1 / 2) (F q) 0)
      rw [roughFlatJetDuhamel, intervalIntegral.integral_same]
      have hZ : roughJetWeight 0 0 (0 : torusC1Submodule E) = 0 :=
        Prod.ext (smul_zero _) (smul_zero _)
      rw [hZ, add_zero]

end YangMillsGlobal

open Filter Set
open scoped Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance chartWeightedDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance chartWeightedDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance chartWeightedDerivativeGroup :
    NormedAddCommGroup C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance

noncomputable local instance chartWeightedDerivativeSpace :
    NormedSpace ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance

noncomputable local instance chartWeightedJetGroup :
    NormedAddCommGroup (torusC1Submodule E) := inferInstance

noncomputable local instance chartWeightedJetSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

noncomputable local instance chartWeightedFieldsGroup :
    NormedAddCommGroup (TorusJetFields E) := inferInstance

noncomputable local instance chartWeightedFieldsSpace :
    NormedSpace ℝ (TorusJetFields E) := inferInstance

noncomputable local instance chartWeightedFieldsPathGroup (T : ℝ) :
    NormedAddCommGroup C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance

noncomputable local instance chartWeightedFieldsPathSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance

noncomputable local instance chartWeightedValuePathSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, C(Torus2, E)) := inferInstance

private theorem exists_weightedFlatHeatFirstJetCLM :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ 1 →
      ∃ H : C(Torus2, E) →L[ℝ] C(Icc (0 : ℝ) T, TorusJetFields E),
        ‖H‖ ≤ C ∧
        (∀ g, H g ⟨0, le_rfl, hT⟩ = (g, 0)) ∧
        ∀ g (t : Icc (0 : ℝ) T), 0 < (t : ℝ) →
          H g t = roughJetWeight 0 t (flatHeatSmoothing E t g) := by
  obtain ⟨A, hA, hK⟩ := exists_norm_flatHeatSmoothing_le E
  refine ⟨1 + A, by positivity, ?_⟩
  intro T hT hT₁
  let I := Icc (0 : ℝ) T
  let z : I := ⟨0, le_rfl, hT⟩
  choose H hH₀ hH using fun g : C(Torus2, E) =>
    exists_weighted_flatHeatFirstJet_of_continuous hT hT₁ g
  let H₀ : C(Torus2, E) →ₗ[ℝ] C(I, TorusJetFields E) :=
    { toFun := H
      map_add' := by
        intro f g
        apply ContinuousMap.ext
        intro t
        by_cases ht : 0 < (t : ℝ)
        · simp only [ContinuousMap.add_apply, hH _ _ ht, map_add, roughJetWeight]
          exact Prod.ext (smul_add ..) (smul_add ..)
        · have ht0 : t = z := Subtype.ext (le_antisymm (le_of_not_gt ht) t.2.1)
          rw [ht0, ContinuousMap.add_apply, hH₀, hH₀, hH₀]
          apply Prod.ext
          · rfl
          · change (0 : C(Torus2, (Fin 2 → ℝ) →L[ℝ] E)) = 0 + 0
            exact (zero_add _).symm
      map_smul' := by
        intro a g
        apply ContinuousMap.ext
        intro t
        by_cases ht : 0 < (t : ℝ)
        · simp only [RingHom.id_apply, ContinuousMap.smul_apply, hH _ _ ht, map_smul,
            roughJetWeight]
          exact Prod.ext (smul_comm ..) (smul_comm ..)
        · have ht0 : t = z := Subtype.ext (le_antisymm (le_of_not_gt ht) t.2.1)
          rw [ht0, RingHom.id_apply, ContinuousMap.smul_apply, hH₀, hH₀]
          apply Prod.ext
          · rfl
          · change (0 : C(Torus2, (Fin 2 → ℝ) →L[ℝ] E)) = a • 0
            exact (smul_zero a).symm }
  have hB (g : C(Torus2, E)) : ‖H₀ g‖ ≤ (1 + A) * ‖g‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (norm_nonneg _))).mpr
    intro t
    change ‖H g t‖ ≤ (1 + A) * ‖g‖
    by_cases ht : 0 < (t : ℝ)
    · rw [hH _ _ ht, roughJetWeight, Real.rpow_zero, one_smul, zero_add, Prod.norm_def]
      apply max_le
      · rw [flatHeatSmoothing_value ht]
        exact (((flatHeatOperator (E := E) t).le_opNorm g).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_flatHeatOperator_le_one _))).trans
            (le_mul_of_one_le_left (norm_nonneg _) (by linarith only [hA]))
      · have ht₁ : (t : ℝ) ≤ 1 := t.2.2.trans hT₁
        have hD : 1 ≤ (t : ℝ) ^ (-(1 : ℝ) / 2) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁ (by norm_num)
        have hOp : ‖flatHeatSmoothing E t‖ ≤ (1 + A) * (t : ℝ) ^ (-(1 : ℝ) / 2) :=
          (hK t ht).trans (by rw [add_mul, one_mul]; exact add_le_add_left hD _)
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
        calc
          _ ≤ (t : ℝ) ^ (1 / 2 : ℝ) * ‖flatHeatSmoothing E t g‖ :=
            mul_le_mul_of_nonneg_left (le_max_right ..) (Real.rpow_nonneg ht.le _)
          _ ≤ (t : ℝ) ^ (1 / 2 : ℝ) *
                (((1 + A) * (t : ℝ) ^ (-(1 : ℝ) / 2)) * ‖g‖) :=
            mul_le_mul_of_nonneg_left (((flatHeatSmoothing E t).le_opNorm g).trans
              (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))) (Real.rpow_nonneg ht.le _)
          _ = ((1 + A) * ‖g‖) *
                ((t : ℝ) ^ (1 / 2 : ℝ) * (t : ℝ) ^ (-(1 : ℝ) / 2)) := by ring
          _ = _ := by rw [neg_div, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, mul_one]
    · have ht0 : t = z := Subtype.ext (le_antisymm (le_of_not_gt ht) t.2.1)
      rw [ht0, hH₀, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith only [hA])
  refine ⟨H₀.mkContinuous (1 + A) hB, H₀.mkContinuous_norm_le (by positivity) hB, hH₀, hH⟩

private theorem exists_tendsto_weightedFlatJetMild_affine {T : ℝ} {ι : Type*} {l : Filter ι}
    {Q : C(Icc (0 : ℝ) T, C(Torus2, E)) →L[ℝ] C(Icc (0 : ℝ) T, TorusJetFields E)}
    {a u : ι → C(Icc (0 : ℝ) T, TorusJetFields E)}
    {g : ι → C(Icc (0 : ℝ) T, C(Torus2, E))}
    {L : ι → C(Icc (0 : ℝ) T, TorusJetFields E) →L[ℝ] C(Icc (0 : ℝ) T, C(Torus2, E))}
    {a₀ : C(Icc (0 : ℝ) T, TorusJetFields E)}
    {g₀ : C(Icc (0 : ℝ) T, C(Torus2, E))}
    {L₀ : C(Icc (0 : ℝ) T, TorusJetFields E) →L[ℝ] C(Icc (0 : ℝ) T, C(Torus2, E))}
    (ha : Tendsto a l (𝓝 a₀)) (hg : Tendsto g l (𝓝 g₀)) (hL : Tendsto L l (𝓝 L₀))
    (hSmall : ‖Q‖ * ‖L₀‖ ≤ 1 / 2)
    (hq : ∀ᶠ q in l, ‖Q‖ * ‖L q‖ ≤ 1 / 2 ∧ u q = a q + Q (L q (u q) + g q)) :
    ∃ v : C(Icc (0 : ℝ) T, TorusJetFields E),
      v = a₀ + Q (L₀ v + g₀) ∧ Tendsto u l (𝓝 v) := by
  let X := C(Icc (0 : ℝ) T, C(Torus2, E))
  let Y := C(Icc (0 : ℝ) T, TorusJetFields E)
  let F (b : Y) (h : X) (M : Y →L[ℝ] X) (w : Y) := b + Q (M w + h)
  have hContr (b : Y) (h : X) (M : Y →L[ℝ] X) (hM : ‖Q‖ * ‖M‖ ≤ 1 / 2) :
      ContractingWith (1 / 2) (F b h M) := by
    refine ⟨by norm_num, lipschitzWith_iff_norm_sub_le.2 fun v w => ?_⟩
    have hEq : F b h M v - F b h M w = Q (M (v - w)) := by
      simp only [F, map_sub, map_add]
      abel
    rw [hEq]
    calc
      _ ≤ ‖Q‖ * ‖M (v - w)‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * (‖M‖ * ‖v - w‖) :=
        mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg Q)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)
  let hC := hContr a₀ g₀ L₀ hSmall
  let v := hC.fixedPoint (F a₀ g₀ L₀)
  have hv : v = F a₀ g₀ L₀ v := hC.fixedPoint_isFixedPt.symm
  refine ⟨v, hv, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hEval : Tendsto (fun q => L q v) l (𝓝 (L₀ v)) :=
    ((ContinuousLinearMap.apply ℝ X v).continuous.tendsto L₀).comp hL
  have hLim : Tendsto (fun q => F (a q) (g q) (L q) v) l (𝓝 v) := by
    have h : Tendsto (fun q => F (a q) (g q) (L q) v) l (𝓝 (F a₀ g₀ L₀ v)) :=
      ha.add ((Q.continuous.tendsto (L₀ v + g₀)).comp (hEval.add hg))
    rwa [← hv] at h
  filter_upwards [hq, Metric.tendsto_nhds.mp hLim (ε / 2) (half_pos hε)] with q hq hNear
  have hFixed : Function.IsFixedPt (F (a q) (g q) (L q)) (u q) := hq.2.symm
  have hBound := (hContr (a q) (g q) (L q) hq.1).dist_le_of_fixedPoint v hFixed
  rw [dist_comm]
  refine hBound.trans_lt ?_
  norm_num at hBound ⊢
  rw [dist_comm] at hNear
  linarith only [hNear]

omit [CompleteSpace E] in
private theorem exists_continuous_firstJet_of_tendsto_weighted
    {T : ℝ} {ι : Type*} {l : Filter ι} [l.NeBot]
    (u : ι → C(Icc (0 : ℝ) T, TorusJetFields E))
    (v : C(Icc (0 : ℝ) T, TorusJetFields E))
    (hLim : Tendsto u l (𝓝 v))
    (hGraph : ∀ᶠ q in l, ∀ (t : Icc (0 : ℝ) T), 0 < (t : ℝ) →
      ∃ J : torusC1Submodule E, u q t = roughJetWeight 0 t J) :
    ∃ W : C(Ioc (0 : ℝ) T, torusC1Submodule E),
      ∀ (t : Ioc (0 : ℝ) T), roughJetWeight 0 t (W t) = v ⟨t, t.2.1.le, t.2.2⟩ := by
  let I := Ioc (0 : ℝ) T
  let embed (t : I) : Icc (0 : ℝ) T := ⟨t, t.2.1.le, t.2.2⟩
  let undo (t : I) (z : TorusJetFields E) : TorusJetFields E :=
    (z.1, (t : ℝ) ^ (-(1 / 2 : ℝ)) • z.2)
  have hUndo (t : I) (J : torusC1Submodule E) :
      undo t (roughJetWeight 0 t J) = J.1 := by
    simp only [undo, roughJetWeight, Real.rpow_zero, one_smul, zero_add, smul_smul,
      ← Real.rpow_add t.2.1, neg_add_cancel]
  have mem (t : I) : undo t (v (embed t)) ∈ torusC1Submodule E := by
    have hConst : Continuous (fun _ : TorusJetFields E => (t : ℝ) ^ (-(1 / 2 : ℝ))) :=
      continuous_const
    have hc : Continuous (undo t) :=
      continuous_fst.prodMk (hConst.smul continuous_snd)
    have h := (hc.tendsto (v (embed t))).comp
      ((continuous_eval_const (embed t)).tendsto v |>.comp hLim)
    apply (isClosed_torusC1Submodule E).mem_of_tendsto h
    filter_upwards [hGraph] with q hq
    obtain ⟨J, hJ⟩ := hq (embed t) t.2.1
    change undo t (u q (embed t)) ∈ torusC1Submodule E
    rw [hJ, hUndo]
    exact J.2
  let W (t : I) : torusC1Submodule E := ⟨undo t (v (embed t)), mem t⟩
  have hEmbed : Continuous embed := continuous_subtype_val.subtype_mk _
  have hv := v.continuous.comp hEmbed
  have hPow : Continuous (fun t : I => (t : ℝ) ^ (-(1 / 2 : ℝ))) :=
    continuous_subtype_val.rpow_const fun t => Or.inl t.2.1.ne'
  have hW : Continuous W :=
    (hv.fst.prodMk (hPow.smul hv.snd)).subtype_mk _
  refine ⟨⟨W, hW⟩, fun t => ?_⟩
  change roughJetWeight 0 t (W t) = _
  simp only [W, undo, roughJetWeight, Real.rpow_zero, one_smul, zero_add, smul_smul,
    ← Real.rpow_add t.2.1, add_neg_cancel]
  rfl

omit [CompleteSpace E] in
private theorem exists_continuous_firstJetPartial_of_tendsto_weighted
    {T : ℝ} (j : Fin 2) (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (u : ℝ → C(Icc (0 : ℝ) T, TorusJetFields E))
    (v : C(Icc (0 : ℝ) T, TorusJetFields E))
    (hLim : Tendsto u (𝓝[≠] 0) (𝓝 v))
    (hGraph : ∀ᶠ q in 𝓝[≠] 0, ∀ (t : Icc (0 : ℝ) T), 0 < (t : ℝ) →
      ∃ Z : torusC1Submodule E, u q t = roughJetWeight 0 t Z)
    (hVal : ∀ᶠ q in 𝓝[≠] 0, ∀ (t : Icc (0 : ℝ) T) x,
      (u q t).1 x = q⁻¹ • ((J t).1.1 (x + torusProj (q • Pi.single j 1)) - (J t).1.1 x)) :
    ∃ W : C(Ioc (0 : ℝ) T, torusC1Submodule E),
      ∀ t, (W t).1.1 = torusFirstJetPartialCLM j (J ⟨t, t.2.1.le, t.2.2⟩) := by
  obtain ⟨W, hW⟩ := exists_continuous_firstJet_of_tendsto_weighted u v hLim hGraph
  refine ⟨W, fun t => ?_⟩
  let s : Icc (0 : ℝ) T := ⟨t, t.2.1.le, t.2.2⟩
  apply ContinuousMap.ext
  intro x
  have hWval : (W t).1.1 x = (v s).1 x := by
    have h := congrArg (fun z : TorusJetFields E => z.1 x) (hW t)
    simpa only [roughJetWeight, Real.rpow_zero, one_smul] using h
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  let e : Fin 2 → ℝ := Pi.single j 1
  let L (q : ℝ) := (J s).1.1 (torusProj (z + q • e))
  have hPow : HasDerivAt (fun q : ℝ => z + q • e) e 0 := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z)
  have hF : HasDerivAt L ((J s).1.2 (torusProj z) e) 0 := by
    have hd : HasFDerivAt ((J s).1.1 ∘ torusProj) ((J s).1.2 (torusProj z))
        (z + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using (J s).2 z
    exact hd.comp_hasDerivAt (0 : ℝ) hPow
  have hPt := ((((continuous_eval_const (torusProj z)).comp continuous_fst).comp
    (continuous_eval_const s)).tendsto v).comp hLim
  have hLim' : Tendsto (fun q : ℝ => q⁻¹ • (L q - L 0)) (𝓝[≠] 0) (𝓝 ((v s).1 (torusProj z))) := by
    apply hPt.congr'
    filter_upwards [hVal] with q hq
    have hAdd : torusProj (z + q • e) = torusProj z + torusProj (q • e) := rfl
    simpa only [Function.comp_apply, L, zero_smul, add_zero, hAdd, e] using hq s (torusProj z)
  rw [hWval, torusFirstJetPartialCLM_apply, torusPartial_eq_torusC1Submodule_snd]
  exact tendsto_nhds_unique hLim' (by simpa only [zero_add, e, s] using hF.tendsto_slope_zero)

end YangMillsGlobal

namespace YangMillsGlobal

open Filter Set
open scoped Topology

section

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable local instance chartFirstGainDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance chartFirstGainDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance chartFirstGainFieldsGroup :
    NormedAddCommGroup (TorusJetFields E) := inferInstance

noncomputable local instance chartFirstGainFieldsSpace :
    NormedSpace ℝ (TorusJetFields E) := inferInstance

noncomputable local instance chartFirstGainFieldsPathGroup (T : ℝ) :
    NormedAddCommGroup C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance

noncomputable local instance chartFirstGainFieldsPathSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance

local notation "JetPoint" => (E × ((Fin 2 → ℝ) →L[ℝ] E))

/-- A restarted mild heat path with smooth first-jet forcing acquires continuous
spatial derivatives with values in the first-jet graph on a short slab. -/
theorem exists_short_firstJetPartials_of_smoothJetForcing
    (M : ℝ) (hM : 0 ≤ M) {U : Set (P × JetPoint)} (hU : IsOpen U)
    {Ψ : P × JetPoint → E} (hΨ : ContDiffOn ℝ 1 Ψ U) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ δ →
      ∀ (J : C(Icc (0 : ℝ) T, torusC1Submodule E))
        (Bg : C(Icc (0 : ℝ) T, torusC1Submodule P))
        (f : C(Icc (0 : ℝ) T, C(Torus2, E))),
        (∀ t : Icc (0 : ℝ) T, J t =
          flatHeatC1 t (J ⟨0, le_rfl, hT⟩) + roughFlatJetDuhamel hT 0 f t) →
        (∀ (t : Icc (0 : ℝ) T) x, ((Bg t).1.1 x, (J t).1.1 x, (J t).1.2 x) ∈ U) →
        (∀ (t : Icc (0 : ℝ) T) x,
          f t x = Ψ ((Bg t).1.1 x, (J t).1.1 x, (J t).1.2 x)) →
        (∀ (t : Icc (0 : ℝ) T) x,
          ‖fderiv ℝ Ψ ((Bg t).1.1 x, (J t).1.1 x, (J t).1.2 x)‖ ≤ M) →
        ∃ W : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule E),
          ∀ i (t : Ioc (0 : ℝ) T),
            (W i t).1.1 = torusFirstJetPartialCLM i (J ⟨t, t.2.1.le, t.2.2⟩) := by
  obtain ⟨δ, hδ, hSmall⟩ := exists_short_weightedJetDuhamel (E := E) M hM
  refine ⟨δ, hδ, ?_⟩
  intro T hT hTδ J Bg f hJ hDomain hf hMPoint
  have hT₁ := hTδ.trans hδ.2
  obtain ⟨Q, hQnorm, hQ⟩ := hSmall hT hTδ
  obtain ⟨_, _, hHeat⟩ := exists_weightedFlatHeatFirstJetCLM (E := E)
  obtain ⟨H, _, hH₀, hH⟩ := hHeat hT hT₁
  let I := Icc (0 : ℝ) T
  let t₀ : I := ⟨0, le_rfl, hT⟩
  let X := C(I, C(Torus2, E))
  let Y := C(I, TorusJetFields E)
  let Pth := C(I, C(Torus2, P))
  let z (p : I × Torus2) : P × JetPoint :=
    ((Bg p.1).1.1 p.2, (J p.1).1.1 p.2, (J p.1).1.2 p.2)
  have hz : Continuous z := by
    have hBg : Continuous (fun p : I × Torus2 => (Bg p.1).1.1 p.2) := by
      apply (continuous_eval.comp (((torusC1ValueCLM (E := P)).continuous.comp
        (Bg.continuous.comp continuous_fst)).prodMk continuous_snd)).congr
      intro p
      simp only [Function.comp_apply, torusC1ValueCLM_apply]
    have hV : Continuous (fun p : I × Torus2 => (J p.1).1.1 p.2) := by
      apply (continuous_eval.comp (((torusC1ValueCLM (E := E)).continuous.comp
        (J.continuous.comp continuous_fst)).prodMk continuous_snd)).congr
      intro p
      simp only [Function.comp_apply, torusC1ValueCLM_apply]
    have hD : Continuous (fun p : I × Torus2 => (J p.1).1.2 p.2) :=
      continuous_eval.comp (((continuous_snd.comp continuous_subtype_val).comp
        (J.continuous.comp continuous_fst)).prodMk continuous_snd)
    exact hBg.prodMk (hV.prodMk hD)
  have hzU (p : I × Torus2) : z p ∈ U := hDomain p.1 p.2
  have hcompact : IsCompact (range z) := isCompact_range hz
  have hsub : range z ⊆ U := fun _ ⟨p, hp⟩ => hp ▸ hzU p
  let D (p : I × Torus2) := fderiv ℝ Ψ (z p)
  have hD : Continuous D := by
    apply continuousOn_univ.mp
    exact (hΨ.continuousOn_fderiv_of_isOpen hU le_rfl).comp hz.continuousOn
      (fun p _ => hzU p)
  let Rproj : JetPoint →L[ℝ] (P × JetPoint) := ContinuousLinearMap.inr ℝ P JetPoint
  let Lproj : P →L[ℝ] (P × JetPoint) := ContinuousLinearMap.inl ℝ P JetPoint
  let A : C(I × Torus2, JetPoint →L[ℝ] E) :=
    ⟨fun p => (D p).comp Rproj, hD.clm_comp continuous_const⟩
  let Cbg : C(I × Torus2, P →L[ℝ] E) :=
    ⟨fun p => (D p).comp Lproj, hD.clm_comp continuous_const⟩
  have hA : ‖A‖ ≤ M := by
    apply (A.norm_le hM).mpr
    intro p
    exact ((D p).opNorm_comp_le Rproj).trans
      (mul_le_of_le_one_right (norm_nonneg (D p)) (ContinuousLinearMap.norm_inr_le_one ℝ P JetPoint)
        |>.trans (hMPoint p.1 p.2))
  obtain ⟨L, hLnorm, hL⟩ := exists_weightedJetCoefficientCLM hT₁ A
  have hQL : ‖Q‖ * ‖L‖ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (hLnorm.trans hA) (norm_nonneg Q)).trans hQnorm
  let β (t : I) := (t : ℝ) ^ (1 / 2 : ℝ)
  let βc : C(I, ℝ) :=
    ⟨β, (Real.continuous_rpow_const (by norm_num)).comp continuous_subtype_val⟩
  let Bop : Pth →L[ℝ] X :=
    (persistenceLiftBilinear
      (persistenceLiftBilinear (ContinuousLinearMap.apply ℝ (E' := P) E).flip)
      Cbg.curry).comp (persistenceLiftBilinear
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] C(Torus2, P) →L[ℝ] C(Torus2, P)) βc)
  have hBop (p : Pth) (t : I) (x : Torus2) :
      Bop p t x = D (t, x) (β t • p t x, 0) := rfl
  have hβ (t : I) : β t ≤ 1 := Real.rpow_le_one t.2.1 (t.2.2.trans hT₁) (by norm_num)
  have hβ₀ (t : I) : 0 ≤ β t := Real.rpow_nonneg t.2.1 _
  have each (i : Fin 2) : ∃ W : C(Ioc (0 : ℝ) T, torusC1Submodule E),
      ∀ t : Ioc (0 : ℝ) T, (W t).1.1 = torusFirstJetPartialCLM i (J ⟨t, t.2.1.le, t.2.2⟩) := by
    let a (q : ℝ) := torusProj (q • Pi.single i 1)
    have ha₀ : a 0 = 0 := by
      ext k
      simp only [a, zero_smul, torusProj, Pi.zero_apply, AddCircle.coe_zero]
    have ha : Continuous a :=
      torusProj_isOpenQuotientMap.continuous.comp (continuous_id.smul continuous_const)
    obtain ⟨W, Φ, hWF⟩ := exists_weighted_torusTranslateJetMild hT hT₁ i J f hJ H hH₀ hH Q hQ
    have hW₀ (q : ℝ) (t : I) (x : Torus2) :
        (W q t).1 x = q⁻¹ • ((J t).1.1 (x + a q) - (J t).1.1 x) := by
      rw [(hWF q).1 t, roughJetWeight, Real.rpow_zero, one_smul]
      change q⁻¹ • (((torusTranslateJet (a q) (J t)).1.1) x - (J t).1.1 x) = _
      rw [torusTranslateJet_value, torusTranslate_apply]
    have hW₁ (q : ℝ) (t : I) (x : Torus2) :
        (W q t).2 x = β t • (q⁻¹ • ((J t).1.2 (x + a q) - (J t).1.2 x)) := by
      rw [(hWF q).1 t, roughJetWeight, zero_add]
      change β t • (q⁻¹ • (((torusTranslateJet (a q) (J t)).1.2) x - (J t).1.2 x)) = _
      rw [torusTranslateJet_deriv, torusTranslate_apply]
    obtain ⟨Fv, Dv, hFv, _, hDv⟩ := exists_uniform_torusTranslateFirstJet_derivative i J
    obtain ⟨Fc, Dc, hFc, _, hDc⟩ := exists_uniform_torusTranslateFirstJet_derivative i Bg
    let vq (q : ℝ) : X := q⁻¹ • (Fv q - Fv 0)
    let cq (q : ℝ) : Pth := q⁻¹ • (Fc q - Fc 0)
    have hVq : Tendsto vq (𝓝[≠] 0) (𝓝 Dv) := by
      simpa only [vq, zero_add] using hDv.tendsto_slope_zero
    have hCq : Tendsto cq (𝓝[≠] 0) (𝓝 Dc) := by
      simpa only [cq, zero_add] using hDc.tendsto_slope_zero
    have hCpt (q : ℝ) (t : I) (x : Torus2) :
        cq q t x = q⁻¹ • ((Bg t).1.1 (x + a q) - (Bg t).1.1 x) := by
      have h0 := hFc 0 t x
      change Fc 0 t x = (Bg t).1.1 (x + a 0) at h0
      rw [ha₀, add_zero] at h0
      change q⁻¹ • (Fc q t x - Fc 0 t x) = _
      rw [h0, hFc]
    let free (q : ℝ) := H ((W q t₀).1)
    have hFree : Tendsto free (𝓝[≠] 0) (𝓝 (H (Dv t₀))) := by
      have hLim := (H.continuous.tendsto (Dv t₀)).comp
        ((continuous_eval_const t₀).tendsto Dv |>.comp hVq)
      apply hLim.congr
      intro q
      apply congrArg H
      apply ContinuousMap.ext
      intro x
      have h0 := hFv 0 t₀ x
      change Fv 0 t₀ x = (J t₀).1.1 (x + a 0) at h0
      rw [ha₀, add_zero] at h0
      simp only [Function.comp_apply, vq, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
        h0, hFv, hW₀]
      rfl
    let G (q : ℝ) := Bop (cq q)
    have hG : Tendsto G (𝓝[≠] 0) (𝓝 (Bop Dc)) := (Bop.continuous.tendsto Dc).comp hCq
    let loss (q : ℝ) : X := Φ q - (L (W q) + G q)
    have hAt (q : ℝ) (p : I × Torus2) :
        loss q p.1 p.2 = (β p.1 * q⁻¹) •
          (Ψ (z (p.1, p.2 + a q)) - Ψ (z p) - D p (z (p.1, p.2 + a q) - z p)) := by
      let d := z (p.1, p.2 + a q) - z p
      have hScale : (β p.1 * q⁻¹) • d =
          (β p.1 • cq q p.1 p.2, β p.1 • (W q p.1).1 p.2, (W q p.1).2 p.2) := by
        rw [hCpt, hW₀, hW₁, mul_smul]
        rfl
      have hDsplit : D p ((β p.1 * q⁻¹) • d) =
          D p (0, β p.1 • (W q p.1).1 p.2, (W q p.1).2 p.2) +
            D p (β p.1 • cq q p.1 p.2, 0) := by
        rw [hScale, ← map_add]
        congr 1
        simp
      have hFpoint := (hWF q).2.1 p.1 p.2
      change Φ q p.1 p.2 = β p.1 • (q⁻¹ • (f p.1 (p.2 + a q) - f p.1 p.2)) at hFpoint
      have hLpoint : L (W q) p.1 p.2 = D p (0, β p.1 • (W q p.1).1 p.2, (W q p.1).2 p.2) :=
        hL (W q) p.1 p.2
      have hBpoint : G q p.1 p.2 = D p (β p.1 • cq q p.1 p.2, 0) :=
        hBop (cq q) p.1 p.2
      change Φ q p.1 p.2 - (L (W q) p.1 p.2 + G q p.1 p.2) = _
      rw [hFpoint, hLpoint, hBpoint, ← hDsplit, map_smul, ← mul_smul, ← smul_sub, hf, hf]
    let B : ℝ := ‖Dc‖ + 1
    have hB₀ : 0 ≤ B := by dsimp [B]; positivity
    have hBc : ∀ᶠ q in 𝓝[≠] 0, ‖cq q‖ ≤ B :=
      (hCq.norm.eventually_lt_const (by dsimp [B]; linarith)).mono fun _ h => h.le
    let ζ (q : ℝ) : C(I × Torus2, P × JetPoint) :=
      ⟨fun p => z (p.1, p.2 + a q), hz.comp (continuous_fst.prodMk
        (continuous_snd.add continuous_const))⟩
    have hζ : Continuous ζ := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact hz.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).add (ha.comp continuous_fst)))
    have hSmallness (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ q in 𝓝[≠] 0, ‖loss q‖ ≤ ε * (‖W q‖ + B) := by
      obtain ⟨r, hr, hLocal⟩ := exists_uniform_fderiv_remainder_le hU hcompact hsub hΨ hε
      have hζlim : Tendsto ζ (𝓝[≠] 0) (𝓝 (ζ 0)) :=
        (hζ.tendsto 0).mono_left nhdsWithin_le_nhds
      have hClose := Metric.tendsto_nhds.mp hζlim r hr
      filter_upwards [hClose, hBc] with q hq hBq
      apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (add_nonneg (norm_nonneg _) hB₀))).mpr
      intro t
      apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (add_nonneg (norm_nonneg _) hB₀))).mpr
      intro x
      let p : I × Torus2 := (t, x)
      have hd : dist (z (t, x + a q)) (z p) < r := by
        have h := (ContinuousMap.dist_apply_le_dist p).trans_lt hq
        simpa only [ζ, ContinuousMap.coe_mk, ha₀, add_zero] using h
      have hRem := hLocal (z p) (mem_range_self p) (z (t, x + a q)) hd
      let d := z (t, x + a q) - z p
      have hScale : (β t * q⁻¹) • d =
          (β t • cq q t x, β t • (W q t).1 x, (W q t).2 x) := by
        rw [hCpt, hW₀, hW₁, mul_smul]
        rfl
      have hWeighted : ‖(β t * q⁻¹) • d‖ ≤ ‖W q‖ + B := by
        rw [hScale, Prod.norm_def, Prod.norm_def]
        apply max_le
        · rw [norm_smul, Real.norm_of_nonneg (hβ₀ t)]
          exact ((mul_le_of_le_one_left (norm_nonneg _) (hβ t)).trans
            (((cq q t).norm_coe_le_norm x).trans ((cq q).norm_coe_le_norm t))).trans
              (hBq.trans (le_add_of_nonneg_left (norm_nonneg _)))
        · apply max_le
          · rw [norm_smul, Real.norm_of_nonneg (hβ₀ t)]
            exact ((mul_le_of_le_one_left (norm_nonneg _) (hβ t)).trans
              (((W q t).1.norm_coe_le_norm x).trans ((le_max_left ..).trans
                ((W q).norm_coe_le_norm t)))).trans (le_add_of_nonneg_right hB₀)
          · exact (((W q t).2.norm_coe_le_norm x).trans ((le_max_right ..).trans
              ((W q).norm_coe_le_norm t))).trans (le_add_of_nonneg_right hB₀)
      change ‖loss q p.1 p.2‖ ≤ _
      rw [hAt, norm_smul]
      calc
        _ ≤ ‖β t * q⁻¹‖ * (ε * ‖d‖) :=
          mul_le_mul_of_nonneg_left hRem (norm_nonneg _)
        _ = ε * ‖(β t * q⁻¹) • d‖ := by rw [norm_smul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hWeighted hε.le
    have hEq (q : ℝ) : W q = free q + Q (L (W q) + G q + loss q) := by
      have h : L (W q) + G q + loss q = Φ q := by dsimp only [loss]; abel
      rw [h]
      exact (hWF q).2.2
    have hLoss := tendsto_zero_of_affine_eq_of_relative_residual Q L hQL hFree hG
      (Eventually.of_forall hEq) hB₀ hSmallness
    have hG' : Tendsto (fun q => G q + loss q) (𝓝[≠] 0) (𝓝 (Bop Dc)) := by
      simpa only [add_zero] using hG.add hLoss
    have hHalf : ‖Q‖ * ‖L‖ ≤ 1 / 2 := hQL.trans (by norm_num)
    obtain ⟨w, _, hw⟩ := exists_tendsto_weightedFlatJetMild_affine hFree hG'
      tendsto_const_nhds hHalf
      (Eventually.of_forall fun q => ⟨hHalf, by simpa only [add_assoc] using hEq q⟩)
    exact exists_continuous_firstJetPartial_of_tendsto_weighted i J W w hw
      (Eventually.of_forall fun q t _ => ⟨_, (hWF q).1 t⟩)
      (Eventually.of_forall hW₀)
  choose W hW using each
  exact ⟨W, hW⟩

end

end YangMillsGlobal
