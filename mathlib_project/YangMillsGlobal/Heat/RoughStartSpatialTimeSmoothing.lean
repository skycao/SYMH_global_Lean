/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.RoughStartSpatialSmoothing
public import YangMillsGlobal.Heat.RoughStartTemporalWords

import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.CovariantCommutators

/-! # Rough-start smoothing with one innermost time derivative -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔨 E V : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Inside-position time derivative: `D^w ∂_t v = ∑ j, D^w D_j D_j v` (L3072–3098),
including the terminal endpoint `t = T`. -/
theorem spaceTimeDerivativeWord_map_some_append_none_of_isClassicalSolOn
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {v : ℝ → Torus2 → E} (hv : IsClassicalSolOn (fun r => covLap act (B r)) (Ioc 0 T) v)
    (w : List (Fin 2)) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    spaceTimeDerivativeWord act B T v (w.map some ++ [none]) t x =
      ∑ j : Fin 2, covariantDerivativeWord act (B t) (v t) (w ++ [j, j]) x := by
  induction w generalizing x with
  | nil =>
    have h := spaceTimeDerivativeWord_cons_none_map_some_of_isClassicalSolOn
      S act hact hB hv [] ht x
    simp only [List.map_nil, scalarHeatWordForcing, scalarHeatCommutatorTerms,
      List.sum_nil, add_zero] at h
    simpa only [List.map_nil, List.nil_append, covLap, covariantDerivativeWord] using h
  | cons i w ih =>
    let a := t / 2
    have ha : 0 < a := half_pos ht.1
    have hat : a < t := half_lt_self ht.1
    have haT : a < T := hat.trans_le ht.2
    have hsub : Icc a T ⊆ Ioc (0 : ℝ) T := fun _ hs => ⟨ha.trans_le hs.1, hs.2⟩
    have hBslab := hB.1.mono (prod_mono_left hsub)
    have hvslab := hv.1.mono (prod_mono_left hsub)
    have htI : t ∈ Icc a T := ⟨hat.le, ht.2⟩
    have hdiff (j : Fin 2) :
        Differentiable ℝ (covariantDerivativeWord act (B t) (v t) (w ++ [j, j]) ∘ torusProj) :=
      (contDiff_torusLift_slice
        (f := fun r => covariantDerivativeWord act (B r) (v r) (w ++ [j, j]))
        (contDiffOn_covariantDerivativeWord act haT hBslab hvslab (w ++ [j, j])) htI
        ).differentiable (by simp)
    have hfun : spaceTimeDerivativeWord act B T v (w.map some ++ [none]) t =
        fun y => covariantDerivativeWord act (B t) (v t) (w ++ [0, 0]) y +
          covariantDerivativeWord act (B t) (v t) (w ++ [1, 1]) y := by
      funext y
      simpa only [Fin.sum_univ_two] using ih y
    simp only [List.map_cons, List.cons_append, spaceTimeDerivativeWord]
    rw [hfun, covD_add_of_differentiable act (B t) (hdiff 0) (hdiff 1)]
    simp only [Fin.sum_univ_two, covariantDerivativeWord]

end YangMillsGlobal.Proofs

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- One inside time derivative of an order-`k` spatial word costs two spatial derivatives:
`√t^{k+2} ‖D^w ∂_t v‖ ≤ 2 · (spatial bound of order k+2)`. -/
theorem exists_ofReal_norm_spaceTimeDerivativeWord_map_some_append_none_le_rpow
    (S : YMHSetting n 𝔤 V) (k : ℕ)
    {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 1 ≤ r → ∀ {f : Torus2 → V}, MemLp f (ENNReal.ofReal r) →
      ∀ {v₀ : TestDual V}, IsRepresentedBy v₀ f →
      ∀ {v : ℝ → Torus2 → V},
        IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v →
        ∀ {t : ℝ}, t ∈ Ioc 0 T → t ≤ 2 → ∀ w : List (Fin 2), w.length = k → ∀ x : Torus2,
          ENNReal.ofReal (Real.sqrt t ^ (k + 2) *
              ‖spaceTimeDerivativeWord ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B T v
                (w.map some ++ [none]) t x‖) ≤
            2 * (ENNReal.ofReal (C * t ^ (-(1 / r)) * (∫ y, ‖f y‖ ^ r) ^ (1 / r)) *
              (1 + curvNorm S B (fun r => curvature S (B r)) (t / 2) t (k + 2 - 1) ^ (k + 2))) := by
  obtain ⟨C, hC, hmain⟩ :=
    exists_ofReal_norm_covariantDerivativeWord_isCovHeatPropagation_le_rpow
      S (k + 2) hκ hκ' hT hB hDF
  refine ⟨C, hC, ?_⟩
  intro r hr f hf v₀ hrep v hv t ht ht₂ w hw x
  set act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  have hact : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u) :=
    fun X Y u => S.ρStar_act X Y u
  rw [Proofs.spaceTimeDerivativeWord_map_some_append_none_of_isClassicalSolOn
    S act hact hB hv.1 w ht x, Fin.sum_univ_two]
  have hj (j : Fin 2) :
      ENNReal.ofReal (Real.sqrt t ^ (k + 2) *
        ‖covariantDerivativeWord act (B t) (v t) (w ++ [j, j]) x‖) ≤
      ENNReal.ofReal (C * t ^ (-(1 / r)) * (∫ y, ‖f y‖ ^ r) ^ (1 / r)) *
        (1 + curvNorm S B (fun r => curvature S (B r)) (t / 2) t (k + 2 - 1) ^ (k + 2)) :=
    hmain hr hf hrep hv ht ht₂ (w ++ [j, j]) (by simp [hw]) x
  have hnn : 0 ≤ Real.sqrt t ^ (k + 2) := by positivity
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt t ^ (k + 2) *
          (‖covariantDerivativeWord act (B t) (v t) (w ++ [0, 0]) x‖ +
           ‖covariantDerivativeWord act (B t) (v t) (w ++ [1, 1]) x‖)) :=
      ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) hnn)
    _ = ENNReal.ofReal (Real.sqrt t ^ (k + 2) *
            ‖covariantDerivativeWord act (B t) (v t) (w ++ [0, 0]) x‖) +
        ENNReal.ofReal (Real.sqrt t ^ (k + 2) *
            ‖covariantDerivativeWord act (B t) (v t) (w ++ [1, 1]) x‖) := by
      rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by rw [two_mul]; exact add_le_add (hj 0) (hj 1)

end YangMillsGlobal

end
