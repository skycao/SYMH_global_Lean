/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
public import YangMillsGlobal.Heat.RayTransport
public import YangMillsGlobal.Heat.CurvatureKernelBounds
public import YangMillsGlobal.Heat.CurvatureGradientLocalization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.ActualRayCurvatureNorm
import YangMillsGlobal.Heat.InverseRayTransportDerivatives
import YangMillsGlobal.Heat.LocalizedRayTransport
import YangMillsGlobal.Heat.TransportInverse
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Kernel half of the annular forcing (`prop:qB-perturb-near-YM#annulus-forcing`)

Size and first ordinary derivative of the inverse-transport-conjugated curvature kernel
`pt_B⁻¹ 𝔮_B` (TeX L5940–5967, with eq:covd-pt-inverse L3223–3224 and L5037–5039).
The column lemma holds for every base time `s`, including the source pole `s = 0` with a
flow smooth on the closed slab. The kernel instantiation needs `0 < s`, because the frozen
kernel predicate excludes the slice `s = 0` (R-021 (5)). Internal helpers only. -/

public section

namespace YangMillsGlobal

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Inverse ray transport is an isometry (`remark:pt-isometry`). -/
theorem norm_adjoint_transportAlongRay_apply [CompleteSpace E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s)) (u : E) :
    ‖(transportAlongRay act hSkew hB y lag δ 1).adjoint u‖ = ‖u‖ := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hR := (transportAlongRay_adjoint_inverse act hSkew hB y δ hlag h1).2
  have hu : transportAlongRay act hSkew hB y lag δ 1
      ((transportAlongRay act hSkew hB y lag δ 1).adjoint u) = u := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun L : E →L[ℝ] E => L u) hR
  rw [← norm_transportAlongRay_apply act hSkew hB y δ hlag h1
    ((transportAlongRay act hSkew hB y lag δ 1).adjoint u), hu]

/-- (L5579, L5584, L3223–3224, L5037) For any column `g` differentiable at `y + δ`, the
ordinary `j`-derivative of `u ↦ pt(δ + u eⱼ)⁻¹ g(y + δ + u eⱼ)` exists and is bounded by
the covariant derivative of `g` plus the ray-curvature majorant times `‖g‖`.
No positivity of the base time `s` is needed. -/
theorem exists_hasDerivAt_adjoint_transportAlongRay_column_norm_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioc 0 (T - s)) (j : Fin 2)
    {δ : Fin 2 → ℝ} (hδ : ∀ i, |δ i| < Real.pi)
    {g : Torus2 → E} (hg : DifferentiableAt ℝ (g ∘ torusProj) (y + δ))
    {a f : ℝ → ℝ}
    (ha0 : ∀ t ∈ Icc s (s + lag), 0 ≤ a t) (hf0 : ∀ t ∈ Icc s (s + lag), 0 ≤ f t)
    (ha : IntervalIntegrable a volume s (s + lag))
    (hf : IntervalIntegrable f volume s (s + lag))
    (hf₂ : IntervalIntegrable (fun t => f t ^ 2) volume s (s + lag))
    (hTime : ∀ t ∈ Ioo s (s + lag), ∀ x, ‖deriv (fun r => B r x) t j‖ ≤ a t)
    (hCurv : ∀ t ∈ Ioo s (s + lag), ∀ x i, ‖curvature S (B t) x i j‖ ≤ f t) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P (w : Fin 2 → ℝ) := transportAlongRay act hSkew hB.continuousOn y lag w 1
    let ℓ := ‖act.toContinuousBilinearMap‖ *
      ((∫ t in s..(s + lag), a t) +
        ((∑ i : Fin 2, |δ i|) / Real.sqrt (3 * lag)) *
          Real.sqrt (∫ t in s..(s + lag), f t ^ 2))
    ∃ D : E,
      HasDerivAt (fun u : ℝ => (P (δ + u • Pi.single j 1)).adjoint
        (g (torusProj (y + δ + u • Pi.single j 1)))) D 0 ∧
      ‖D‖ ≤ ‖covD act (B (s + lag)) j g (torusProj (y + δ))‖ +
        ℓ * ‖g (torusProj (y + δ))‖ := by
  intro _ P ℓ
  have hsT : s < T := sub_pos.mp (hlag.1.trans_le hlag.2)
  have hlag' : lag ∈ Icc 0 (T - s) := Ioc_subset_Icc_self hlag
  let K (u : ℝ) : E := g (torusProj (y + δ + u • Pi.single j 1))
  have hline : HasDerivAt (fun u : ℝ => y + δ + u • (Pi.single j (1 : ℝ) : Fin 2 → ℝ))
      (Pi.single j 1) 0 := by
    simpa only [id, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Fin 2 → ℝ)).const_add (y + δ)
  have hK : HasDerivAt K (torusPartial j g (torusProj (y + δ))) 0 := by
    have hg' : HasFDerivAt (g ∘ torusProj) (fderiv ℝ (g ∘ torusProj) (y + δ))
        (y + δ + (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin 2 → ℝ)) := by
      simpa only [zero_smul, add_zero] using hg.hasFDerivAt
    rw [torusPartial_torusProj hg j]
    exact hg'.comp_hasDerivAt (0 : ℝ) hline
  have hK0 : K 0 = g (torusProj (y + δ)) := by
    change g (torusProj (y + δ + (0 : ℝ) • Pi.single j 1)) = g (torusProj (y + δ))
    rw [zero_smul, add_zero]
  have hD := hasDerivAt_adjoint_transportAlongRay_apply_space act
    S.bracket.toContinuousBilinearMap hSkew hBracket hB y hsT hlag' δ j hK
  dsimp only at hD
  rw [hK0] at hD
  have hw : torusPartial j g (torusProj (y + δ)) +
      act.toContinuousBilinearMap (B (s + lag) (torusProj (y + δ)) j) (g (torusProj (y + δ))) =
      covD act (B (s + lag)) j g (torusProj (y + δ)) := by
    simp only [covD, LinearMap.toContinuousBilinearMap_apply]
  -- the curvature-integral term, via the localized field with the constant cutoff 1
  have hIe : ‖actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap hSkew
      hB.continuousOn y lag j δ
        ((transportAlongRay act hSkew hB.continuousOn y lag δ 1).adjoint
          (g (torusProj (y + δ))))‖ ≤ ℓ * ‖g (torusProj (y + δ))‖ := by
    have hEq := (covD_localizedRayTransportField_eventuallyEq_curvatureIntegral act
      S.bracket.toContinuousBilinearMap hSkew hBracket hB y hsT hlag' j
      ((transportAlongRay act hSkew hB.continuousOn y lag δ 1).adjoint
        (g (torusProj (y + δ)))) (ψ := fun _ => (1 : ℝ)) hδ
      (Eventually.of_forall fun _ => rfl)).self_of_nhds
    simp only [add_sub_cancel_left] at hEq
    have hN := norm_covD_localizedRayTransportField_le_time_curvature_majorants_lagWalls S act
      hSkew hBracket hB y hlag j
      ((transportAlongRay act hSkew hB.continuousOn y lag δ 1).adjoint
        (g (torusProj (y + δ)))) hδ (ψ := fun _ => (1 : ℝ))
      (Eventually.of_forall fun _ => rfl) ha0 hf0 ha hf hf₂ hTime hCurv
    rw [hEq, norm_transportAlongRay_apply act hSkew hB.continuousOn y δ hlag'
      ⟨zero_le_one, le_rfl⟩, norm_adjoint_transportAlongRay_apply act hSkew hB.continuousOn
      y δ hlag'] at hN
    exact hN
  refine ⟨_, hD, (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) hIe)⟩
  rw [norm_adjoint_transportAlongRay_apply act hSkew hB.continuousOn y δ hlag', hw]

/-- Smoothness of a positive-time flow on a closed slab above a positive time. -/
theorem contDiffOn_slab_of_isYMFlowOn {S : YMHSetting n 𝔤 V} {T s : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B) (hs : 0 < s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ) :=
  hB.1.mono fun _ hp => ⟨⟨hs.trans_le hp.1.1, hp.1.2⟩, hp.2⟩

/-- (L5963–5967, kernel half, positive pole) Size and first ordinary derivative of a
component of the inverse-transported curvature kernel column `pt⁻¹ 𝔮_B(s, y; s+lag, ·) v`,
transport based at `(s, y)`. The constant `C` is uniform in `s`. -/
theorem exists_conjugated_isCovHeatKernelCurv_column_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (_hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
      (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
      {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
      IsCovHeatKernelCurv S act T B q →
      ∀ {s lag : ℝ} (hs : 0 < s), 0 < lag → s + lag ≤ T → lag ≤ 1 →
      ∀ (y : Fin 2 → ℝ) {δ : Fin 2 → ℝ}, (∀ l, |δ l| < Real.pi) →
      ∀ (j i : Fin 2) (v : OneFormVal E) {a f : ℝ → ℝ},
      (∀ t ∈ Icc s (s + lag), 0 ≤ a t) → (∀ t ∈ Icc s (s + lag), 0 ≤ f t) →
      IntervalIntegrable a volume s (s + lag) → IntervalIntegrable f volume s (s + lag) →
      IntervalIntegrable (fun t => f t ^ 2) volume s (s + lag) →
      (∀ t ∈ Ioo s (s + lag), ∀ x, ‖deriv (fun r => B r x) t j‖ ≤ a t) →
      (∀ t ∈ Ioo s (s + lag), ∀ x l, ‖curvature S (B t) x l j‖ ≤ f t) →
      let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
      let P (w : Fin 2 → ℝ) := transportAlongRay act hSkew
        (contDiffOn_slab_of_isYMFlowOn hB hs).continuousOn y lag w 1
      let x := torusProj (y + δ)
      let J := ∫ r in s..(s + lag), ⨆ z : Torus2,
        ‖Proofs.curvatureHeatPotential S act (B r) z‖
      let G₀ := Real.exp J * torusHeatKernel lag (x - torusProj y) * ‖v‖
      let G₁ := Real.exp (2 * J) * (C * (1 + weightedCurvatureGradient01L1 S act B s (s + lag)) *
        ‖v‖ * Real.exp (-(dist x (torusProj y)) ^ 2 / (16 * lag)) / (lag * Real.sqrt lag))
      let ℓ := ‖act.toContinuousBilinearMap‖ *
        ((∫ t in s..(s + lag), a t) +
          ((∑ l : Fin 2, |δ l|) / Real.sqrt (3 * lag)) *
            Real.sqrt (∫ t in s..(s + lag), f t ^ 2))
      ‖(P δ).adjoint (q s (torusProj y) (s + lag) x v i)‖ ≤ G₀ ∧
      ∃ D : E, HasDerivAt (fun u : ℝ => (P (δ + u • Pi.single j 1)).adjoint
          (q s (torusProj y) (s + lag) (torusProj (y + δ + u • Pi.single j 1)) v i)) D 0 ∧
        ‖D‖ ≤ G₁ + ℓ * G₀ := by
  obtain ⟨C, hC, hGrad⟩ :=
    Proofs.exists_norm_covariantGradientOneForm_isCovHeatKernelCurv_le_gaussian
      (𝔨 := 𝔤) (E := E) (V := V) (n := n)
  refine ⟨C, hC, ?_⟩
  intro S act hact hSkew T B hB q hq s lag hs hlag hT hone y δ hδ j i v a f
    ha0 hf0 ha hf hf₂ hTime hCurv _ P x J G₀ G₁ ℓ
  have hst : s < s + lag := lt_add_of_pos_right s hlag
  have hBs := contDiffOn_slab_of_isYMFlowOn hB hs
  have hBr : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X) := by
    intro X Y
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [LinearMap.toContinuousBilinearMap_apply, sub_apply,
      ContinuousLinearMap.comp_apply]
    exact hact X Y w
  -- the kernel column is smooth on the lifted plane
  have hKs : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Fin 2 → ℝ => q s (torusProj y) (s + lag) (torusProj z)) :=
    hq.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs, hst, hT⟩)
  let g : Torus2 → E := fun z => q s (torusProj y) (s + lag) z v i
  have hg : DifferentiableAt ℝ (g ∘ torusProj) (y + δ) := by
    have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp
      (hKs.clm_apply (contDiff_const (c := v)))
    exact (h.differentiable (by simp)) (y + δ)
  -- zero order (CurvatureKernelBounds)
  have hq0 := Proofs.norm_isCovHeatKernelCurv_le_torusHeatKernel S act hSkew
    (hB.1.of_le (by simp)) hq hs hst hT (torusProj y) x
  rw [add_sub_cancel_left] at hq0
  have hcol : ‖g x‖ ≤ G₀ := calc
    ‖g x‖ ≤ ‖q s (torusProj y) (s + lag) x v‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖q s (torusProj y) (s + lag) x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ G₀ := mul_le_mul_of_nonneg_right hq0 (norm_nonneg _)
  -- first covariant derivative (CurvatureGradientLocalization)
  have hgrad := hGrad S act hact hSkew hB hq hs hst hT (by linarith) (torusProj y) x v
  rw [add_sub_cancel_left] at hgrad
  have hcov : ‖covD act (B (s + lag)) j g x‖ ≤ G₁ :=
    ((PiLp.norm_apply_le (covariantGradient act (B (s + lag)) g x) j).trans
      (PiLp.norm_apply_le (covariantGradientOneForm act (B (s + lag))
        (fun z => q s (torusProj y) (s + lag) z v) x) i)).trans hgrad
  have hℓ : 0 ≤ ℓ := mul_nonneg (norm_nonneg _)
    (add_nonneg (intervalIntegral.integral_nonneg hst.le ha0) (by positivity))
  obtain ⟨D, hDer, hDle⟩ := exists_hasDerivAt_adjoint_transportAlongRay_column_norm_le S act
    hSkew hBr hBs y (lag := lag) ⟨hlag, by linarith⟩ j hδ (g := g) hg ha0 hf0 ha hf hf₂
    hTime hCurv
  refine ⟨(norm_adjoint_transportAlongRay_apply act hSkew hBs.continuousOn y δ
    ⟨hlag.le, by linarith⟩ _).le.trans hcol, D, hDer, ?_⟩
  exact hDle.trans (add_le_add hcov (mul_le_mul_of_nonneg_left hcol hℓ))

/-- Scalar annular absorption for the first-derivative Gaussian profile: off a fixed
separation the profile `e^{-d²/(16τ)} / τ^{3/2}` gains any power of `τ ≤ 1`. -/
theorem exists_exp_div_lag_mul_sqrt_le_pow_mul_exp_of_separated (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 → ∀ {d : ℝ}, c ≤ d →
      Real.exp (-d ^ 2 / (16 * τ)) / (τ * Real.sqrt τ) ≤
        C * τ ^ k * Real.exp (-d ^ 2 / (32 * τ)) := by
  let a := c ^ 2 / 32
  have ha : 0 < a := by dsimp only [a]; positivity
  refine ⟨(Nat.factorial (k + 2) : ℝ) / a ^ (k + 2), by positivity, ?_⟩
  intro τ hτ hτ₁ d hcd
  have hsqrt₁ : Real.sqrt τ ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hτ₁
  have hτsqrt : τ ≤ Real.sqrt τ := calc
    τ = Real.sqrt τ * Real.sqrt τ := (Real.mul_self_sqrt hτ.le).symm
    _ ≤ Real.sqrt τ * 1 := mul_le_mul_of_nonneg_left hsqrt₁ (Real.sqrt_nonneg τ)
    _ = Real.sqrt τ := mul_one _
  have hav : a / τ ≤ d ^ 2 / (32 * τ) := by
    rw [show a / τ = c ^ 2 / (32 * τ) by dsimp only [a]; ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hc.le hcd 2) (by positivity)
  have hDecay : Real.exp (-d ^ 2 / (32 * τ)) ≤
      (Nat.factorial (k + 2) : ℝ) / a ^ (k + 2) * τ ^ (k + 2) := by
    have h := Real.pow_div_factorial_le_exp (a / τ) (by positivity) (k + 2)
    calc Real.exp (-d ^ 2 / (32 * τ)) ≤ Real.exp (-(a / τ)) := by
          rw [neg_div]; exact Real.exp_le_exp.2 (neg_le_neg hav)
      _ = (Real.exp (a / τ))⁻¹ := Real.exp_neg _
      _ ≤ ((a / τ) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ))⁻¹ := inv_anti₀ (by positivity) h
      _ = _ := by rw [inv_div, div_pow, div_div_eq_mul_div]; ring
  have hSplit : Real.exp (-d ^ 2 / (16 * τ)) =
      Real.exp (-d ^ 2 / (32 * τ)) * Real.exp (-d ^ 2 / (32 * τ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow : τ ^ (k + 2) ≤ τ ^ k * (τ * Real.sqrt τ) := by
    rw [pow_add, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτsqrt hτ.le) (by positivity)
  have hE : 0 ≤ Real.exp (-d ^ 2 / (32 * τ)) := Real.exp_nonneg _
  rw [div_le_iff₀ (by positivity)]
  calc Real.exp (-d ^ 2 / (16 * τ))
      = Real.exp (-d ^ 2 / (32 * τ)) * Real.exp (-d ^ 2 / (32 * τ)) := hSplit
    _ ≤ ((Nat.factorial (k + 2) : ℝ) / a ^ (k + 2) * τ ^ (k + 2)) *
        Real.exp (-d ^ 2 / (32 * τ)) := mul_le_mul_of_nonneg_right hDecay hE
    _ ≤ ((Nat.factorial (k + 2) : ℝ) / a ^ (k + 2) * (τ ^ k * (τ * Real.sqrt τ))) *
        Real.exp (-d ^ 2 / (32 * τ)) := by gcongr
    _ = _ := by ring

end YangMillsGlobal

end
