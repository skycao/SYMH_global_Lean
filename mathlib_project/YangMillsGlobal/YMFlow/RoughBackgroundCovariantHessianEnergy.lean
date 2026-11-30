/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantHessian

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The differentiated forcing and weighted energy pairing -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

section CovariantGradient

open Proofs

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Differentiating a forced one-form heat equation produces the two
curvature actions on the derivative and form indices, the derivative of
the curvature potential, and the covariant derivative of the force. -/
theorem hasDerivAt_covariantGradientOneForm_forced (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b t T : ℝ} (ha : 0 < a) (hb : b ≤ T) (ht : t ∈ Ioo a b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E} {G : Torus2 → OneFormVal E}
    (hu : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hG : ContDiff ℝ 1 (G ∘ torusProj))
    (hEq : ∀ x, HasDerivAt (fun r => u r x) (covLapCurv S act (B t) (u t) x + G x) t)
    (x : Torus2) (i j : Fin 2) :
    let D (r : ℝ) := covariantGradientOneForm act (B r) (u r)
    let F (i l : Fin 2) (y : Torus2) := curvature S (B t) y i l
    HasDerivAt (fun r => D r x i j)
      (covLap act (B t) (fun y => D t y i j) x +
        curvatureContraction act (fun l => F j l x) (fun l => D t x i l) +
        curvatureContraction act (fun l => F i l x) (fun l => D t x l j) +
        curvatureContraction act (fun l => covD S.bracket (B t) j (F i l) x) (fun l => u t x l) +
        covD act (B t) j (fun y => G y i) x) t := by
  let U (i : Fin 2) (r : ℝ) (x : Torus2) := u r x i
  let F (i l : Fin 2) (y : Torus2) := curvature S (B t) y i l
  let P (y : Torus2) := curvatureHeatPotential S act (B t) y (u t y) i
  let π (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hUL (i : Fin 2) : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) =>
      U i p.1 (torusProj p.2)) (Icc a b ×ˢ univ) := (π i).contDiff.comp_contDiffOn hu
  have hU (i : Fin 2) : ContDiff ℝ 3 (U i t ∘ torusProj) :=
    contDiff_torusLift_slice (f := U i) (hUL i) (Ioo_subset_Icc_self ht)
  have hab : a < b := ht.1.trans ht.2
  have hBs : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (Set.prod_mono
      (fun _ h => ⟨ha.trans_le h.1, h.2.trans hb⟩) Subset.rfl)
  have hF (q l : Fin 2) : ContDiff ℝ 1 (F q l ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun r y => curvature S (B r) y q l)
      (contDiffOn_curvature_torusLift S hab (m := 1) (by norm_num; exact hBs) q l)
      (Ioo_subset_Icc_self ht)
  have hP : P = fun y => curvatureContraction act (fun l => F i l y) (fun l => u t y l) := by
    funext y
    dsimp only [P]
    rw [curvatureHeatPotential_apply]
    rfl
  have hPd : Differentiable ℝ (P ∘ torusProj) := by
    rw [hP]
    exact (contDiff_curvatureContraction act (hF i)
      (fun l => (hU l).of_le (by norm_num))).differentiable (by simp)
  have hGd : Differentiable ℝ ((fun x => G x i) ∘ torusProj) :=
    ((π i).contDiff.comp hG).differentiable (by simp)
  have hDU (x : Torus2) : HasDerivAt (fun r => U i r x)
      (covLap act (B t) (U i t) x + (P x + G x i)) t := by
    have h := (π i).hasFDerivAt.comp_hasDerivAt t (hEq x)
    apply h.congr_deriv
    rw [map_add, covLapCurv, map_add]
    change covLap act (B t) (U i t) x +
      ((2 : ℝ) • curvAct S act (B t) x (u t x)) i + G x i = _
    rw [← curvatureHeatPotential_apply]
    exact add_assoc _ _ _
  have h := hasDerivAt_covD_forced_heat_of_isYMFlowOn S act hAct ha hb ht hB
    (u := U i) (F := fun y => P y + G y i)
    ((hUL i).of_le (by norm_num)) (hU i) (hPd.add hGd) hDU j x
  rw [covD_add_of_differentiable act (B t) hPd hGd,
    covD_curvatureHeatPotential_component S act hAct (B t)
      (fun i l => (hF i l).differentiable (by simp))
      (fun l => (hU l).differentiable (by simp))] at h
  exact h.congr_deriv (by
    simp only [curvatureContraction, covariantGradientOneForm, covariantGradient,
      PiLp.toLp_apply, U]
    abel)

end CovariantGradient

section WeightedPairing

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The spatial integration by parts used in weighted forced energy.
Differentiation of the weight contributes a separate flat derivative. -/
theorem integral_weighted_inner_covD_eq (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {A : Torus2 → OneFormVal 𝔤} {u H : Torus2 → E} {K : Torus2 → ℝ}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hH : ContDiff ℝ 1 (H ∘ torusProj)) (hK : ContDiff ℝ 1 (K ∘ torusProj)) (j : Fin 2) :
    (∫ x, K x * inner ℝ (u x) (covD act A j H x)) =
      -(∫ x, K x * inner ℝ (covD act A j u x) (H x)) -
        (∫ x, torusPartial j K x * inner ℝ (u x) (H x)) := by
  let f (x : Torus2) := inner ℝ (u x) (H x)
  have hf : ContDiff ℝ 1 (f ∘ torusProj) := hu.inner ℝ hH
  have hD (x : Torus2) : torusPartial j f x =
      inner ℝ (covD act A j u x) (H x) + inner ℝ (u x) (covD act A j H x) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hu' := hu.differentiable (by simp) ξ
    have hH' := hH.differentiable (by simp) ξ
    rw [torusPartial_torusProj (hf.differentiable (by simp) ξ),
      covD, covD, torusPartial_torusProj hu', torusPartial_torusProj hH']
    have h := fderiv_inner_apply ℝ hu' hH' (Pi.single j 1)
    change fderiv ℝ (f ∘ torusProj) ξ (Pi.single j 1) = _ at h
    rw [h, inner_add_left, inner_add_right, hSkew]
    simp only [Function.comp_apply]
    abel
  have hCov {v : Torus2 → E} (hv : ContDiff ℝ 1 (v ∘ torusProj)) :
      Continuous (covD act A j v) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_covD_comp_torusProj act (m := 0) (hA.of_le (by norm_num))
        (by simpa only [zero_add] using hv) j).continuous
  have hKc := continuous_of_continuous_comp_torusProj hK.continuous
  have hL : Integrable (fun x => K x * inner ℝ (covD act A j u x) (H x)) volume :=
    (hKc.mul ((hCov hu).inner (continuous_of_continuous_comp_torusProj hH.continuous)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hR : Integrable (fun x => K x * inner ℝ (u x) (covD act A j H x)) volume :=
    (hKc.mul ((continuous_of_continuous_comp_torusProj hu.continuous).inner (hCov hH)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := integral_torusPartial_smul_eq_neg (E := ℝ) hK hf j
  simp only [smul_eq_mul, hD, mul_add] at h
  rw [integral_add hL hR] at h
  change (∫ x, torusPartial j K x * inner ℝ (u x) (H x)) = _ at h
  linarith only [h]

private theorem abs_integral_le_sqrt_mul {f g h : Torus2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hBound : ∀ x, |h x| ≤ f x * g x) :
    |∫ x, h x| ≤ Real.sqrt (∫ x, f x ^ 2) * Real.sqrt (∫ x, g x ^ 2) := by
  have hLp {w : Torus2 → ℝ} (hw : Continuous w) : MemLp w (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).2
      ((hw.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hf₀) (Eventually.of_forall hg₀) (hLp hf) (hLp hg)
  calc
    _ ≤ ∫ x, |h x| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm h
    _ ≤ ∫ x, f x * g x := integral_mono
      (hh.abs.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hf.mul hg).integrable_of_hasCompactSupport (.of_compactSpace _)) hBound
    _ ≤ _ := by simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using hCS

/-- The two Cauchy–Schwarz bounds for the spatial divergence forcing.
The derivative of the positive weight enters through its squared
derivative divided by the weight. -/
theorem abs_integral_weighted_inner_covD_le (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {A : Torus2 → OneFormVal 𝔤} {u H : Torus2 → E} {K : Torus2 → ℝ}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hH : ContDiff ℝ 1 (H ∘ torusProj)) (hK : ContDiff ℝ 1 (K ∘ torusProj))
    (hK₀ : ∀ x, 0 < K x) (j : Fin 2) :
    |∫ x, K x * inner ℝ (u x) (covD act A j H x)| ≤
      Real.sqrt (∫ x, K x * ‖covD act A j u x‖ ^ 2) *
        Real.sqrt (∫ x, K x * ‖H x‖ ^ 2) +
      Real.sqrt (∫ x, K x * ‖u x‖ ^ 2) *
        Real.sqrt (∫ x, (torusPartial j K x) ^ 2 / K x * ‖H x‖ ^ 2) := by
  let P := torusPartial j K
  let D := covD act A j u
  let R (x : Torus2) := Real.sqrt (K x)
  let U (x : Torus2) := R x * ‖u x‖
  let V (x : Torus2) := R x * ‖D x‖
  let G (x : Torus2) := R x * ‖H x‖
  let J (x : Torus2) := |P x| / R x * ‖H x‖
  have hcD : Continuous D :=
    continuous_of_continuous_comp_torusProj
      (contDiff_covD_comp_torusProj act (m := 0) (hA.of_le (by norm_num))
        (by simpa only [zero_add] using hu) j).continuous
  have hcU := continuous_of_continuous_comp_torusProj hu.continuous
  have hcH := continuous_of_continuous_comp_torusProj hH.continuous
  have hcK := continuous_of_continuous_comp_torusProj hK.continuous
  have hcP : Continuous P := continuous_torusPartial hK j
  have hcR : Continuous R := Real.continuous_sqrt.comp hcK
  have hR (x : Torus2) : 0 < R x := Real.sqrt_pos.mpr (hK₀ x)
  have hR₂ (x : Torus2) : R x ^ 2 = K x := Real.sq_sqrt (hK₀ x).le
  have hSq (h : Torus2 → E) : (fun x => (R x * ‖h x‖) ^ 2) =
      (fun x => K x * ‖h x‖ ^ 2) := by
    funext x
    rw [mul_pow, hR₂]
  have hJSq : (fun x => J x ^ 2) = (fun x => (P x) ^ 2 / K x * ‖H x‖ ^ 2) := by
    funext x
    dsimp only [J]
    rw [mul_pow, div_pow, sq_abs, hR₂]
  have hA₁ : |∫ x, K x * inner ℝ (D x) (H x)| ≤
      Real.sqrt (∫ x, V x ^ 2) * Real.sqrt (∫ x, G x ^ 2) := by
    apply abs_integral_le_sqrt_mul (hcR.mul hcD.norm) (hcR.mul hcH.norm)
      (hcK.mul (hcD.inner hcH))
    · intro x
      exact mul_nonneg (hR x).le (norm_nonneg _)
    · intro x
      exact mul_nonneg (hR x).le (norm_nonneg _)
    · intro x
      simp only [Pi.mul_apply, abs_mul, abs_of_nonneg (hK₀ x).le]
      calc
        _ ≤ K x * (‖D x‖ * ‖H x‖) := mul_le_mul_of_nonneg_left
          (abs_real_inner_le_norm _ _) (hK₀ x).le
        _ = _ := by rw [← hR₂ x]; ring
  have hA₂ : |∫ x, P x * inner ℝ (u x) (H x)| ≤
      Real.sqrt (∫ x, U x ^ 2) * Real.sqrt (∫ x, J x ^ 2) := by
    apply abs_integral_le_sqrt_mul (hcR.mul hcU.norm)
      ((hcP.abs.div hcR (fun x => (hR x).ne')).mul hcH.norm) (hcP.mul (hcU.inner hcH))
    · intro x
      exact mul_nonneg (hR x).le (norm_nonneg _)
    · intro x
      exact mul_nonneg (div_nonneg (abs_nonneg _) (hR x).le) (norm_nonneg _)
    · intro x
      simp only [Pi.mul_apply, Pi.div_apply, abs_mul]
      calc
        _ ≤ |P x| * (‖u x‖ * ‖H x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ = _ := by field_simp [(hR x).ne']
  dsimp only [V, G] at hA₁
  rw [hSq D, hSq H] at hA₁
  dsimp only [U] at hA₂
  rw [hSq u, hJSq] at hA₂
  rw [integral_weighted_inner_covD_eq act hSkew hA hu hH hK j]
  calc
    _ ≤ |-(∫ x, K x * inner ℝ (D x) (H x))| + |∫ x, P x * inner ℝ (u x) (H x)| :=
      abs_sub _ _
    _ ≤ _ := by rw [abs_neg]; exact add_le_add hA₁ hA₂

end WeightedPairing

end YangMillsGlobal

end
