/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerActualAnnulus
public import YangMillsGlobal.Heat.StationaryMehlerClosedSource
public import YangMillsGlobal.YMFlow.Bracket
public import YangMillsGlobal.Heat.StationaryComparison
public import YangMillsGlobal.Heat.StationaryMehlerPhasedEquation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.LocalizedRayTransport
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel
import YangMillsGlobal.Heat.StationaryMehlerLocalized
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Inverse transport of the smooth time-zero kernel trace (L5942–5967, base `0`) -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

/-- The torus distance from the pole is the norm of a displacement inside its centred cell. -/
theorem dist_torusProj_add_eq_norm_of_abs_lt_pi (y δ : Fin 2 → ℝ)
    (hδ : ∀ i, |δ i| < Real.pi) : dist (torusProj (y + δ)) (torusProj y) = ‖δ‖ := by
  have hLift := (eventually_centredCellLift_torusProj (y := y) hδ).self_of_nhds
  rw [dist_eq_norm, ← norm_centredCellLift_sub, hLift, add_sub_cancel_left]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal. Component i of a length-one terminal kernel word equals the covariant
derivative of component i of the kernel column for an arbitrary linear fibre action. -/
theorem covariantDerivativeKernelWord_singleton_oneFormAct_apply_of_act [FiniteDimensional ℝ 𝔤]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤)
    {Q : Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hQ : ContDiff ℝ 1 (Q ∘ torusProj)) (j i : Fin 2) (x : Torus2)
    (v : OneFormVal E) :
    covariantDerivativeKernelWord (oneFormAct act) A Q [j] x v i =
      covD act A j (fun z => Q z v i) x := by
  let L := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).comp
    (ContinuousLinearMap.apply ℝ (OneFormVal E) v)
  have hconn : kernelConnection (oneFormAct act) A j x (Q x v) i =
      act (A x j) (Q x v i) := rfl
  have hpartial : torusPartial j (fun z => Q z v i) x = L (torusPartial j Q x) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hD := hQ.differentiable (by simp) ξ
    have h := L.hasFDerivAt.comp ξ hD.hasFDerivAt
    change HasFDerivAt ((fun z => Q z v i) ∘ torusProj) _ ξ at h
    rw [torusPartial_torusProj h.differentiableAt, h.fderiv, torusPartial_torusProj hD]
    rfl
  simp only [covariantDerivativeKernelWord]
  unfold covDTerminalKernel covD
  simp only [add_apply, ContinuousLinearMap.comp_apply, PiLp.add_apply]
  exact congrArg₂ (· + ·) hpartial.symm hconn

/-- Internal. Adjoint-action instance of the general component identity above. -/
theorem covariantDerivativeKernelWord_singleton_oneFormAct_apply (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) {Q : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ContDiff ℝ 1 (Q ∘ torusProj)) (j i : Fin 2) (x : Torus2) (v : OneFormVal 𝔤) :
    covariantDerivativeKernelWord (oneFormAct S.bracket) A Q [j] x v i =
      covD S.bracket A j (fun z => Q z v i) x := by
  exact covariantDerivativeKernelWord_singleton_oneFormAct_apply_of_act S.bracket A hQ j i x v

/-- Internal (L5942 at source time 0, kernel half of L5963–5973). For a finite-dimensional
skew Lie action, the inverse ray transport of the smooth closed-source column and its first
ordinary terminal derivative obey the length-zero and length-one Gaussian bounds. The
derivative bound also includes the ray-curvature majorant times the length-zero bound. -/
theorem eventually_exists_timeZeroTrace_conjugated_column_bounds_of_skewAction
    (S : YMHSetting n 𝔤 V) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
        ∀ b ∈ Ioc 0 T, b ≤ 1 →
        ∃ K : ℝ → Torus2 → Torus2 → OneFormVal E →L[ℝ] OneFormVal E,
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
              K p.1 (torusProj p.2.1) (torusProj p.2.2)) (Icc 0 (b / 2) ×ˢ univ) ∧
          (∀ r ∈ Ioc 0 (b / 2), ∀ y x, K r y x = q r y b x) ∧
          (∀ y x, Tendsto (fun r => q r y b x) (𝓝[>] 0) (𝓝 (K 0 y x))) ∧
          ∀ (y : Fin 2 → ℝ) {δ : Fin 2 → ℝ}, (∀ l, |δ l| < Real.pi) →
          ∀ (j i : Fin 2) (v : OneFormVal E) {a f : ℝ → ℝ},
          (∀ t ∈ Icc 0 b, 0 ≤ a t) → (∀ t ∈ Icc 0 b, 0 ≤ f t) →
          IntervalIntegrable a volume 0 b → IntervalIntegrable f volume 0 b →
          IntervalIntegrable (fun t => f t ^ 2) volume 0 b →
          (∀ t ∈ Ioo 0 b, ∀ x, ‖deriv (fun r => B r x) t j‖ ≤ a t) →
          (∀ t ∈ Ioo 0 b, ∀ x l, ‖curvature S (B t) x l j‖ ≤ f t) →
          let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
          let P (w : Fin 2 → ℝ) :=
            transportAlongRay act hskew hB.1.continuousOn y b w 1
          let x := torusProj (y + δ)
          let Λ := ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
            (1 + curvNorm S B (fun r => curvature S (B r)) 0 T 1)
          let gauss := Real.exp (-(c * dist x (torusProj y) ^ 2 / b))
          let ℓ := ‖act.toContinuousBilinearMap‖ *
            ((∫ t in (0 : ℝ)..b, a t) +
              ((∑ l : Fin 2, |δ l|) / Real.sqrt (3 * b)) *
                Real.sqrt (∫ t in (0 : ℝ)..b, f t ^ 2))
          ENNReal.ofReal ‖(P δ).adjoint (K 0 (torusProj y) x v i)‖ ≤
              Λ * ENNReal.ofReal (b ^ (-1 : ℝ) * gauss) * ENNReal.ofReal ‖v‖ ∧
          ∃ D : E, HasDerivAt (fun u : ℝ => (P (δ + u • Pi.single j 1)).adjoint
              (K 0 (torusProj y) (torusProj (y + δ + u • Pi.single j 1)) v i)) D 0 ∧
            ENNReal.ofReal ‖D‖ ≤
              Λ * (ENNReal.ofReal (b ^ (-(3 / 2) : ℝ) * gauss) +
                ENNReal.ofReal ℓ * ENNReal.ofReal (b ^ (-1 : ℝ) * gauss)) *
                ENNReal.ofReal ‖v‖ := by
  filter_upwards
      [eventually_exists_curvatureKernelTimeZeroTrace_terminalWord_gaussian S act hLie hskew,
        eventually_ge_atTop (0 : ℝ)] with C₀ hGauss hC₀0
  obtain ⟨c, hc, hbounds⟩ := hGauss
  obtain ⟨C0, hC0, hbound0⟩ := hbounds 0
  obtain ⟨C1, hC1, hbound1⟩ := hbounds 1
  let C := max C0 C1
  have hC : 0 < C := lt_max_of_lt_left hC0
  refine ⟨c, C, hc, hC, ?_⟩
  intro T B hB q hq b hb hb₁
  have ha : 0 < b / 2 := half_pos hb.1
  have hab : b / 2 < b := half_lt_self hb.1
  obtain ⟨K, hK, hKq⟩ := YangMillsGlobal.exists_curvatureKernel_closed_source_joint
    S act hskew ha hab hb.2
    (hB.1.mono (Set.prod_mono (Icc_subset_Icc_right hb.2) Subset.rfl)) hq
  have hKt : ∀ y x, Tendsto (fun r => q r y b x) (𝓝[>] 0) (𝓝 (K 0 y x)) := by
    intro y x
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hc' : ContinuousOn (fun r => K r (torusProj η) (torusProj ξ)) (Icc 0 (b / 2)) :=
      hK.continuousOn.comp (continuous_id.prodMk (continuous_const (y := (η, ξ)))).continuousOn
        (fun _ hr => ⟨hr, mem_univ _⟩)
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 (b / 2)] 0 := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT ha]
      exact nhdsWithin_mono _ Ioc_subset_Icc_self
    refine ((hc' 0 ⟨le_rfl, ha.le⟩).tendsto.mono_left hle).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT ha] with r hr
    exact hKq r hr _ _
  have hKtrace (y x) : curvatureKernelTimeZeroTrace q b y x = K 0 y x :=
    curvatureKernelTimeZeroTrace_eq_of_tendsto (hKt y x)
  have hKrow (y : Torus2) : curvatureKernelTimeZeroTrace q b y = K 0 y :=
    funext fun x => hKtrace y x
  refine ⟨K, hK, hKq, hKt, ?_⟩
  intro y δ hδ j i v a f ha0 hf0 ha hf hf₂ hTime hCurv _ P x Λ gauss ℓ
  have hBr : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X) := by
    intro X Y
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [LinearMap.toContinuousBilinearMap_apply, sub_apply,
      ContinuousLinearMap.comp_apply]
    exact hLie X Y w
  have hbI : b ∈ Icc 0 (T - 0) := ⟨hb.1.le, by rw [sub_zero]; exact hb.2⟩
  have hKs : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Fin 2 → ℝ =>
      K 0 (torusProj y) (torusProj ξ)) :=
    hK.comp_contDiff ((contDiff_const (c := (0 : ℝ))).prodMk
        ((contDiff_const (c := y)).prodMk contDiff_id))
      (fun _ => ⟨⟨le_rfl, (half_pos hb.1).le⟩, mem_univ _⟩)
  have hQ1 : ContDiff ℝ 1 (K 0 (torusProj y) ∘ torusProj) := hKs.of_le (by simp)
  let g : Torus2 → E := fun z => K 0 (torusProj y) z v i
  have hg : DifferentiableAt ℝ (g ∘ torusProj) (y + δ) := by
    have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp
      (hKs.clm_apply (contDiff_const (c := v)))
    exact (h.differentiable (by simp)) (y + δ)
  have hcomp := covariantDerivativeKernelWord_singleton_oneFormAct_apply_of_act
    act (B b) hQ1 j i x v
  have hcov : ‖covD act (B b) j g x‖ ≤
      ‖covariantDerivativeKernelWord (oneFormAct act) (B b) (K 0 (torusProj y)) [j] x‖ *
        ‖v‖ := by
    have he : covD act (B b) j g x =
        covariantDerivativeKernelWord (oneFormAct act) (B b) (K 0 (torusProj y)) [j]
          x v i := hcomp.symm
    rw [he]
    exact (PiLp.norm_apply_le _ i).trans (ContinuousLinearMap.le_opNorm _ _)
  have hcol : ‖g x‖ ≤ ‖K 0 (torusProj y) x‖ * ‖v‖ :=
    (PiLp.norm_apply_le _ i).trans (ContinuousLinearMap.le_opNorm _ _)
  have hGr : gronwallFactor C₀ (fun r => curvature S (B r)) 0 b ≤
      gronwallFactor C₀ (fun r => curvature S (B r)) 0 T :=
    gronwallFactor_mono_interval hC₀0 (fun r => curvature S (B r)) le_rfl hb.2
  have hCurvNorm : curvNorm S B (fun r => curvature S (B r)) 0 b 1 ≤
      curvNorm S B (fun r => curvature S (B r)) 0 T 1 :=
    curvNorm_mono_interval S B (fun r => curvature S (B r)) le_rfl hb.2 1
  have hPref0 :
      ENNReal.ofReal C0 * gronwallFactor C₀ (fun r => curvature S (B r)) 0 b *
        (1 + curvNorm S B (fun r => curvature S (B r)) 0 b 0) ^ 0 ≤ Λ := by
    rw [pow_zero, mul_one]
    calc
      ENNReal.ofReal C0 * gronwallFactor C₀ (fun r => curvature S (B r)) 0 b ≤
          ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 b :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C0 C1)) le_rfl
      _ ≤ ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T :=
        mul_le_mul' le_rfl hGr
      _ = (ENNReal.ofReal C * gronwallFactor C₀
          (fun r => curvature S (B r)) 0 T) * 1 := by simp
      _ ≤ (ENNReal.ofReal C * gronwallFactor C₀
          (fun r => curvature S (B r)) 0 T) *
          (1 + curvNorm S B (fun r => curvature S (B r)) 0 T 1) :=
        mul_le_mul_of_nonneg_left
          (show (1 : ℝ≥0∞) ≤ 1 + curvNorm S B (fun r => curvature S (B r)) 0 T 1
            from le_self_add) (by positivity)
      _ = Λ := rfl
  have hPref1 :
      ENNReal.ofReal C1 * gronwallFactor C₀ (fun r => curvature S (B r)) 0 b *
        (1 + curvNorm S B (fun r => curvature S (B r)) 0 b 1) ^ 1 ≤ Λ := by
    rw [pow_one]
    calc
      ENNReal.ofReal C1 * gronwallFactor C₀ (fun r => curvature S (B r)) 0 b *
          (1 + curvNorm S B (fun r => curvature S (B r)) 0 b 1) ≤
        ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 b *
          (1 + curvNorm S B (fun r => curvature S (B r)) 0 b 1) :=
        mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right C0 C1)) le_rfl)
          le_rfl
      _ ≤ ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
          (1 + curvNorm S B (fun r => curvature S (B r)) 0 b 1) :=
        mul_le_mul' (mul_le_mul' le_rfl hGr) le_rfl
      _ ≤ ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
          (1 + curvNorm S B (fun r => curvature S (B r)) 0 T 1) :=
        mul_le_mul' le_rfl (add_le_add le_rfl hCurvNorm)
      _ = Λ := rfl
  have h0 : ENNReal.ofReal ‖K 0 (torusProj y) x‖ ≤
      Λ * ENNReal.ofReal (b ^ (-1 : ℝ) * gauss) := by
    have h := hbound0 hB hq b hb hb₁ (torusProj y) x [] (by simp)
    rw [show (-((↑(0 : ℕ) : ℝ) + 2) / 2) = (-1 : ℝ) by norm_num] at h
    rw [hKrow (torusProj y)] at h
    exact h.trans (mul_le_mul' hPref0 le_rfl)
  have h1 : ENNReal.ofReal ‖covariantDerivativeKernelWord (oneFormAct act) (B b)
      (K 0 (torusProj y)) [j] x‖ ≤
      Λ * ENNReal.ofReal (b ^ (-(3 / 2) : ℝ) * gauss) := by
    have h := hbound1 hB hq b hb hb₁ (torusProj y) x [j] (by simp)
    rw [show (-((↑(1 : ℕ) : ℝ) + 2) / 2) = (-(3 / 2) : ℝ) by norm_num] at h
    rw [hKrow (torusProj y)] at h
    exact h.trans (mul_le_mul' hPref1 le_rfl)
  have hD := exists_hasDerivAt_adjoint_transportAlongRay_column_norm_le S act hskew hBr
    hB.1 y (lag := b) (by simpa only [sub_zero] using hb)
    j hδ (g := g) hg (a := a) (f := f)
    (by simpa only [zero_add] using ha0) (by simpa only [zero_add] using hf0)
    (by simpa only [zero_add] using ha) (by simpa only [zero_add] using hf)
    (by simpa only [zero_add] using hf₂) (by simpa only [zero_add] using hTime)
    (by simpa only [zero_add] using hCurv)
  obtain ⟨D, hD, hDle⟩ := hD
  simp only [zero_add] at hDle
  have hℓ : 0 ≤ ℓ := mul_nonneg (norm_nonneg _)
    (add_nonneg (intervalIntegral.integral_nonneg hb.1.le ha0) (by positivity))
  have hreal : ‖D‖ ≤
      ‖covariantDerivativeKernelWord (oneFormAct act) (B b) (K 0 (torusProj y)) [j] x‖ *
        ‖v‖ + ℓ * (‖K 0 (torusProj y) x‖ * ‖v‖) :=
    hDle.trans (add_le_add hcov (mul_le_mul_of_nonneg_left hcol hℓ))
  refine ⟨?_, D, hD, ?_⟩
  · calc ENNReal.ofReal ‖(P δ).adjoint (K 0 (torusProj y) x v i)‖
        = ENNReal.ofReal ‖K 0 (torusProj y) x v i‖ :=
          congrArg ENNReal.ofReal (norm_adjoint_transportAlongRay_apply act hskew
            hB.1.continuousOn y δ hbI _)
      _ ≤ ENNReal.ofReal (‖K 0 (torusProj y) x‖ * ‖v‖) := ENNReal.ofReal_le_ofReal hcol
      _ = ENNReal.ofReal ‖K 0 (torusProj y) x‖ * ENNReal.ofReal ‖v‖ :=
          ENNReal.ofReal_mul (norm_nonneg _)
      _ ≤ Λ * ENNReal.ofReal (b ^ (-1 : ℝ) * gauss) * ENNReal.ofReal ‖v‖ :=
          mul_le_mul' h0 le_rfl
  · calc ENNReal.ofReal ‖D‖
        ≤ ENNReal.ofReal (‖covariantDerivativeKernelWord (oneFormAct act) (B b)
            (K 0 (torusProj y)) [j] x‖ * ‖v‖ + ℓ * (‖K 0 (torusProj y) x‖ * ‖v‖)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal ‖covariantDerivativeKernelWord (oneFormAct act) (B b)
            (K 0 (torusProj y)) [j] x‖ * ENNReal.ofReal ‖v‖ +
          ENNReal.ofReal ℓ * (ENNReal.ofReal ‖K 0 (torusProj y) x‖ * ENNReal.ofReal ‖v‖) := by
          rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hℓ (by positivity)),
            ENNReal.ofReal_mul (q := ‖v‖) (norm_nonneg
              (covariantDerivativeKernelWord (oneFormAct act) (B b) (K 0 (torusProj y)) [j] x)),
            ENNReal.ofReal_mul (q := ‖K 0 (torusProj y) x‖ * ‖v‖) hℓ,
            ENNReal.ofReal_mul (q := ‖v‖) (norm_nonneg (K 0 (torusProj y) x))]
      _ ≤ Λ * ENNReal.ofReal (b ^ (-(3 / 2) : ℝ) * gauss) * ENNReal.ofReal ‖v‖ +
          ENNReal.ofReal ℓ * (Λ * ENNReal.ofReal (b ^ (-1 : ℝ) * gauss) *
            ENNReal.ofReal ‖v‖) :=
          add_le_add (mul_le_mul' h1 le_rfl) (mul_le_mul' le_rfl (mul_le_mul' h0 le_rfl))
      _ = _ := by ring

/-- Internal adjoint-action version, retaining the existing adjoint export. -/
theorem eventually_exists_timeZeroTrace_conjugated_column_bounds
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q →
        ∀ b ∈ Ioc 0 T, b ≤ 1 →
        ∃ K : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤,
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
              K p.1 (torusProj p.2.1) (torusProj p.2.2)) (Icc 0 (b / 2) ×ˢ univ) ∧
          (∀ r ∈ Ioc 0 (b / 2), ∀ y x, K r y x = q r y b x) ∧
          (∀ y x, Tendsto (fun r => q r y b x) (𝓝[>] 0) (𝓝 (K 0 y x))) ∧
          ∀ (y : Fin 2 → ℝ) {δ : Fin 2 → ℝ}, (∀ l, |δ l| < Real.pi) →
          ∀ (j i : Fin 2) (v : OneFormVal 𝔤) {a f : ℝ → ℝ},
          (∀ t ∈ Icc 0 b, 0 ≤ a t) → (∀ t ∈ Icc 0 b, 0 ≤ f t) →
          IntervalIntegrable a volume 0 b → IntervalIntegrable f volume 0 b →
          IntervalIntegrable (fun t => f t ^ 2) volume 0 b →
          (∀ t ∈ Ioo 0 b, ∀ x, ‖deriv (fun r => B r x) t j‖ ≤ a t) →
          (∀ t ∈ Ioo 0 b, ∀ x l, ‖curvature S (B t) x l j‖ ≤ f t) →
          let _ : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
          let P (w : Fin 2 → ℝ) :=
            transportAlongRay S.bracket S.inner_bracket_left hB.1.continuousOn y b w 1
          let x := torusProj (y + δ)
          let Λ := ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
            (1 + curvNorm S B (fun r => curvature S (B r)) 0 T 1)
          let gauss := Real.exp (-(c * dist x (torusProj y) ^ 2 / b))
          let ℓ := ‖S.bracket.toContinuousBilinearMap‖ *
            ((∫ t in (0 : ℝ)..b, a t) +
              ((∑ l : Fin 2, |δ l|) / Real.sqrt (3 * b)) *
                Real.sqrt (∫ t in (0 : ℝ)..b, f t ^ 2))
          ENNReal.ofReal ‖(P δ).adjoint (K 0 (torusProj y) x v i)‖ ≤
              Λ * ENNReal.ofReal (b ^ (-1 : ℝ) * gauss) * ENNReal.ofReal ‖v‖ ∧
          ∃ D : 𝔤, HasDerivAt (fun u : ℝ => (P (δ + u • Pi.single j 1)).adjoint
              (K 0 (torusProj y) (torusProj (y + δ + u • Pi.single j 1)) v i)) D 0 ∧
            ENNReal.ofReal ‖D‖ ≤
              Λ * (ENNReal.ofReal (b ^ (-(3 / 2) : ℝ) * gauss) +
                ENNReal.ofReal ℓ * ENNReal.ofReal (b ^ (-1 : ℝ) * gauss)) *
                ENNReal.ofReal ‖v‖ := by
  exact eventually_exists_timeZeroTrace_conjugated_column_bounds_of_skewAction
    S S.bracket S.bracket_act S.inner_bracket_left

section CutoffCommutator

/-- The sup norm of a plane displacement is at most its Euclidean length. -/
theorem norm_sq_le_planeSq (δ : Fin 2 → ℝ) : ‖δ‖ ^ 2 ≤ planeSq δ := by
  have hs : 0 ≤ planeSq δ := by unfold planeSq; positivity
  have h : ‖δ‖ ≤ Real.sqrt (planeSq δ) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (by unfold planeSq; nlinarith [sq_nonneg (δ 1)])
    · rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (by unfold planeSq; nlinarith [sq_nonneg (δ 0)])
  calc ‖δ‖ ^ 2 ≤ Real.sqrt (planeSq δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = planeSq δ := Real.sq_sqrt hs

/-- A one-form value is bounded by the sum of its two component norms. -/
theorem norm_oneFormVal_le_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : OneFormVal E) : ‖w‖ ≤ ‖w 0‖ + ‖w 1‖ := by
  have hsq : ‖w‖ ^ 2 ≤ (‖w 0‖ + ‖w 1‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    nlinarith [norm_nonneg (w 0), norm_nonneg (w 1)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) two_ne_zero).1 hsq

/-- The diagonal block of `X` has operator bound `K` whenever `X` does. -/
theorem norm_diagBlock_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : E →ₗ[ℝ] E} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ u : E, ‖X u‖ ≤ K * ‖u‖)
    (w : OneFormVal E) : ‖diagBlock X w‖ ≤ K * ‖w‖ := by
  have h (u : E) : ‖X u‖ ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hK u) 2
  have hsq : ‖diagBlock X w‖ ^ 2 ≤ (K * ‖w‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      Fin.sum_univ_two, diagBlock_apply, diagBlock_apply, mul_add]
    exact add_le_add (h (w 0)) (h (w 1))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg hK0 (norm_nonneg _)) two_ne_zero).1 hsq

/-- Internal (annular absorption, L5963–5967). On the annulus `ρ ≤ d`, every lag power
`b ^ p` with `-2 ≤ p` in front of the Gaussian `exp(-α d²/b)` is absorbed into `b ^ k` at
half the rate, uniformly in `0 < b ≤ 1`. The constant depends only on `k`, `α` and `ρ`.
Rescaling of `exists_exp_div_lag_mul_sqrt_le_pow_mul_exp_of_separated` (`d ↦ 4√α d`). -/
theorem exists_rpow_mul_exp_le_pow_mul_exp_of_separated (k : ℕ) {α ρ : ℝ} (hα : 0 < α)
    (hρ : 0 < ρ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {b : ℝ}, 0 < b → b ≤ 1 → ∀ {d : ℝ}, ρ ≤ d → ∀ {p : ℝ}, -2 ≤ p →
      b ^ p * Real.exp (-(α * d ^ 2 / b)) ≤ A * b ^ k * Real.exp (-(α / 2 * d ^ 2 / b)) := by
  have hsα0 : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  obtain ⟨A, hA, h⟩ := exists_exp_div_lag_mul_sqrt_le_pow_mul_exp_of_separated (k + 1)
    (c := 4 * Real.sqrt α * ρ) (mul_pos (mul_pos four_pos hsα0) hρ)
  refine ⟨A, hA, ?_⟩
  intro b hb hb₁ d hd p hp
  have hsα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hd' : 4 * Real.sqrt α * ρ ≤ 4 * Real.sqrt α * d :=
    mul_le_mul_of_nonneg_left hd (mul_nonneg zero_le_four hsα0.le)
  have h1 := @h b hb hb₁ (4 * Real.sqrt α * d) hd'
  have he1 : -(4 * Real.sqrt α * d) ^ 2 / (16 * b) = -(α * d ^ 2 / b) := by
    rw [mul_pow, mul_pow, hsα]; ring
  have he2 : -(4 * Real.sqrt α * d) ^ 2 / (32 * b) = -(α / 2 * d ^ 2 / b) := by
    rw [mul_pow, mul_pow, hsα]; ring
  have hsb0 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  rw [he1, he2, div_le_iff₀ (mul_pos hb hsb0)] at h1
  have hsb1 : Real.sqrt b ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb₁
  have hE : Real.exp (-(α * d ^ 2 / b)) ≤
      A * b ^ (k + 2) * Real.exp (-(α / 2 * d ^ 2 / b)) := calc
    _ ≤ A * b ^ (k + 1) * Real.exp (-(α / 2 * d ^ 2 / b)) * (b * Real.sqrt b) := h1
    _ ≤ A * b ^ (k + 1) * Real.exp (-(α / 2 * d ^ 2 / b)) * (b * 1) := by gcongr
    _ = _ := by ring
  have hp' : b ^ p ≤ b ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hb hb₁ hp
  have h2 : b ^ (-2 : ℝ) = (b ^ 2)⁻¹ := by rw [Real.rpow_neg hb.le, Real.rpow_two]
  calc b ^ p * Real.exp (-(α * d ^ 2 / b))
      ≤ b ^ (-2 : ℝ) * (A * b ^ (k + 2) * Real.exp (-(α / 2 * d ^ 2 / b))) :=
        mul_le_mul hp' hE (Real.exp_pos _).le (Real.rpow_nonneg hb.le _)
    _ = A * b ^ k * Real.exp (-(α / 2 * d ^ 2 / b)) * ((b ^ 2)⁻¹ * b ^ 2) := by
        rw [h2, pow_add]; ring
    _ = A * b ^ k * Real.exp (-(α / 2 * d ^ 2 / b)) := by
        rw [inv_mul_cancel₀ (pow_ne_zero 2 hb.ne'), mul_one]

/-- Internal (L5955). Pointwise bound for the cutoff commutator
`R₄ = −Σⱼ 2∂ⱼχ ∂ⱼw − (Δχ) w − (∂_θχ) diag(X) w` at `δ`, in terms of the cutoff data `M` at
`δ`, an operator bound `K` of `X`, and ENNReal bounds on `w δ` and its two plane partials.
No differentiability of `w` is assumed. -/
theorem ofReal_norm_cutoffCommutator_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : E →ₗ[ℝ] E} {K M : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ u : E, ‖X u‖ ≤ K * ‖u‖) (hM : 0 ≤ M) {χ : (Fin 2 → ℝ) → ℝ}
    {w : (Fin 2 → ℝ) → OneFormVal E} {δ : Fin 2 → ℝ}
    (hχ₁ : ∀ j, |planePartial j χ δ| ≤ M) (hχ₂ : |planeLap χ δ| ≤ M)
    (hχ₃ : |planeAngularV χ δ| ≤ M) {Y : ℝ≥0∞} {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (h₀ : ENNReal.ofReal ‖w δ‖ ≤ ENNReal.ofReal p₀ * Y)
    (h₁ : ∀ j, ENNReal.ofReal ‖planePartialV j w δ‖ ≤ ENNReal.ofReal p₁ * Y) :
    ENNReal.ofReal ‖-(∑ j : Fin 2, (2 * planePartial j χ δ) • planePartialV j w δ)
        - planeLap χ δ • w δ - planeAngularV χ δ • diagBlock X (w δ)‖ ≤
      ENNReal.ofReal (4 * M * p₁ + M * (1 + K) * p₀) * Y := by
  have hterm (j : Fin 2) : ‖(2 * planePartial j χ δ) • planePartialV j w δ‖ ≤
      2 * M * ‖planePartialV j w δ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_right (by linarith [hχ₁ j]) (norm_nonneg _)
  have hreal : ‖-(∑ j : Fin 2, (2 * planePartial j χ δ) • planePartialV j w δ)
        - planeLap χ δ • w δ - planeAngularV χ δ • diagBlock X (w δ)‖ ≤
      2 * M * ‖planePartialV 0 w δ‖ + 2 * M * ‖planePartialV 1 w δ‖ +
        M * (1 + K) * ‖w δ‖ := by
    calc _ ≤ ‖∑ j : Fin 2, (2 * planePartial j χ δ) • planePartialV j w δ‖ +
          ‖planeLap χ δ • w δ‖ + ‖planeAngularV χ δ • diagBlock X (w δ)‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
          exact (norm_sub_le _ _).trans_eq (by rw [norm_neg])
      _ ≤ (2 * M * ‖planePartialV 0 w δ‖ + 2 * M * ‖planePartialV 1 w δ‖) +
          M * ‖w δ‖ + M * (K * ‖w δ‖) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · rw [Fin.sum_univ_two]
            exact (norm_add_le _ _).trans (add_le_add (hterm 0) (hterm 1))
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right hχ₂ (norm_nonneg _)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul hχ₃ (norm_diagBlock_le hK0 hK _) (norm_nonneg _) hM
      _ = _ := by ring
  have h2M : 0 ≤ 2 * M := mul_nonneg zero_le_two hM
  have hMK : 0 ≤ M * (1 + K) := mul_nonneg hM (by linarith)
  have hx0 := norm_nonneg (planePartialV 0 w δ)
  have hx1 := norm_nonneg (planePartialV 1 w δ)
  have hxw := norm_nonneg (w δ)
  calc _ ≤ ENNReal.ofReal (2 * M * ‖planePartialV 0 w δ‖ + 2 * M * ‖planePartialV 1 w δ‖ +
        M * (1 + K) * ‖w δ‖) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (2 * M) * ENNReal.ofReal ‖planePartialV 0 w δ‖ +
        ENNReal.ofReal (2 * M) * ENNReal.ofReal ‖planePartialV 1 w δ‖ +
        ENNReal.ofReal (M * (1 + K)) * ENNReal.ofReal ‖w δ‖ := by
        rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg h2M hx0) (mul_nonneg h2M hx1))
            (mul_nonneg hMK hxw),
          ENNReal.ofReal_add (mul_nonneg h2M hx0) (mul_nonneg h2M hx1),
          ENNReal.ofReal_mul h2M, ENNReal.ofReal_mul h2M, ENNReal.ofReal_mul hMK]
    _ ≤ ENNReal.ofReal (2 * M) * (ENNReal.ofReal p₁ * Y) +
        ENNReal.ofReal (2 * M) * (ENNReal.ofReal p₁ * Y) +
        ENNReal.ofReal (M * (1 + K)) * (ENNReal.ofReal p₀ * Y) := by
        gcongr
        · exact h₁ 0
        · exact h₁ 1
    _ = ENNReal.ofReal (2 * M * p₁ + 2 * M * p₁ + M * (1 + K) * p₀) * Y := by
        rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg h2M hp₁) (mul_nonneg h2M hp₁))
            (mul_nonneg hMK hp₀),
          ENNReal.ofReal_add (mul_nonneg h2M hp₁) (mul_nonneg h2M hp₁),
          ENNReal.ofReal_mul h2M, ENNReal.ofReal_mul hMK]
        ring
    _ = ENNReal.ofReal (4 * M * p₁ + M * (1 + K) * p₀) * Y := by
        rw [show 2 * M * p₁ + 2 * M * p₁ + M * (1 + K) * p₀ =
          4 * M * p₁ + M * (1 + K) * p₀ by ring]

private theorem pi_single_eq_smul_one (j : Fin 2) (s : ℝ) :
    (Pi.single j s : Fin 2 → ℝ) = s • Pi.single j 1 := by
  ext l; by_cases h : l = j <;> simp [h]

private theorem deriv_line_eq_zero_of_eventuallyEq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : (Fin 2 → ℝ) → F} {δ : Fin 2 → ℝ} (h : φ =ᶠ[𝓝 δ] 0)
    (u : Fin 2 → ℝ) : deriv (fun s : ℝ => φ (δ + s • u)) 0 = 0 := by
  have hc : Tendsto (fun s : ℝ => δ + s • u) (𝓝 0) (𝓝 δ) := by
    have hcont : Continuous (fun s : ℝ => δ + s • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hcont.tendsto 0
  have hz : (fun s : ℝ => φ (δ + s • u)) =ᶠ[𝓝 0] fun _ => 0 := hc.eventually h
  rw [hz.deriv_eq]
  exact deriv_const 0 0

private theorem planePartial_eq_zero_of_eventuallyEq_zero {φ : (Fin 2 → ℝ) → ℝ}
    {δ : Fin 2 → ℝ} (h : φ =ᶠ[𝓝 δ] 0) (j : Fin 2) : planePartial j φ δ = 0 := by
  unfold planePartial
  rw [show (fun s : ℝ => φ (δ + Pi.single j s)) = fun s : ℝ => φ (δ + s • Pi.single j 1) from
    funext fun s => by rw [pi_single_eq_smul_one j s]]
  exact deriv_line_eq_zero_of_eventuallyEq_zero h _

/-- Internal (L5955, off the cutoff transition region). If the cutoff vanishes near `δ`,
then its first, second and angular data vanish at `δ`, so the cutoff commutator `R₄`
vanishes there. -/
theorem cutoffCommutator_eq_zero_of_eventuallyEq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : E →ₗ[ℝ] E} {χ : (Fin 2 → ℝ) → ℝ}
    {w : (Fin 2 → ℝ) → OneFormVal E} {δ : Fin 2 → ℝ} (hχ : χ =ᶠ[𝓝 δ] 0) :
    -(∑ j : Fin 2, (2 * planePartial j χ δ) • planePartialV j w δ)
        - planeLap χ δ • w δ - planeAngularV χ δ • diagBlock X (w δ) = 0 := by
  have h₁ (j : Fin 2) : planePartial j χ δ = 0 :=
    planePartial_eq_zero_of_eventuallyEq_zero hχ j
  have h₂ : planeLap χ δ = 0 := by
    unfold planeLap
    refine Finset.sum_eq_zero fun j _ => planePartial_eq_zero_of_eventuallyEq_zero ?_ j
    exact (Filter.Eventually.eventually_nhds hχ).mono fun z hz =>
      planePartial_eq_zero_of_eventuallyEq_zero hz j
  have h₃ : planeAngularV χ δ = 0 :=
    deriv_line_eq_zero_of_eventuallyEq_zero hχ (planeRot δ)
  simp only [h₁, h₂, h₃, mul_zero, zero_smul, Finset.sum_const_zero, neg_zero, sub_zero]

private theorem hasDerivAt_oneFormVal_of_components {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → OneFormVal E} {f' : OneFormVal E} {r : ℝ}
    (hf : ∀ i : Fin 2, HasDerivAt (fun t => f t i) (f' i) r) : HasDerivAt f f' r := by
  have h : HasDerivAt (fun t i => f t i) (fun i => f' i) r := hasDerivAt_pi.mpr hf
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt r h

private theorem ofReal_add_add_le {x y z a m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hm : 0 ≤ m) {Y : ℝ≥0∞} (h₁ : ENNReal.ofReal x ≤ ENNReal.ofReal a * Y)
    (h₂ : ENNReal.ofReal y ≤ ENNReal.ofReal a * Y) (h₃ : ENNReal.ofReal z ≤ ENNReal.ofReal m * Y) :
    ENNReal.ofReal (x + y + z) ≤ ENNReal.ofReal (2 * a + m) * Y := by
  rw [ENNReal.ofReal_add (add_nonneg hx hy) hz, ENNReal.ofReal_add hx hy,
    ENNReal.ofReal_add (mul_nonneg zero_le_two ha) hm, two_mul, ENNReal.ofReal_add ha ha,
    add_mul, add_mul]
  exact add_le_add (add_le_add h₁ h₂) h₃

/-- Reparametrise the closed-theorem line `u ↦ δ + u • eⱼ` as the plane-partial line. -/
private theorem hasDerivAt_line_reparam {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {P : (Fin 2 → ℝ) → F →L[ℝ] G}
    {Q : (Fin 2 → ℝ) → F} (y δ : Fin 2 → ℝ) (j : Fin 2) {D : G}
    (h : HasDerivAt (fun u : ℝ => P (δ + u • Pi.single j 1) (Q (y + δ + u • Pi.single j 1))) D 0) :
    HasDerivAt (fun s : ℝ => P (δ + Pi.single j s) (Q (y + (δ + Pi.single j s)))) D 0 := by
  have hfun : (fun s : ℝ => P (δ + Pi.single j s) (Q (y + (δ + Pi.single j s)))) =
      fun u : ℝ => P (δ + u • Pi.single j 1) (Q (y + δ + u • Pi.single j 1)) := by
    funext s
    rw [pi_single_eq_smul_one j s, add_assoc]
  rw [hfun]
  exact h

/-- Internal. The annular absorption with the closed rate `c ≥ α` and a nonnegative factor. -/
private theorem profile_le_of_absorb {α c A b d en : ℝ} {k : ℕ} (hb0 : 0 < b) (hαc : α ≤ c)
    (hen : 0 ≤ en)
    (habs : ∀ p : ℝ, -2 ≤ p → b ^ p * Real.exp (-(α * d ^ 2 / b)) ≤
      A * b ^ k * Real.exp (-(α / 2 * d ^ 2 / b))) (p : ℝ) (hp : -2 ≤ p) :
    b ^ p * Real.exp (-(c * d ^ 2 / b)) * en ≤
      A * (b ^ k * Real.exp (-(α / 2 * d ^ 2 / b)) * en) := by
  have hcα : Real.exp (-(c * d ^ 2 / b)) ≤ Real.exp (-(α * d ^ 2 / b)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hαc (sq_nonneg _)) hb0.le))
  calc b ^ p * Real.exp (-(c * d ^ 2 / b)) * en
      ≤ b ^ p * Real.exp (-(α * d ^ 2 / b)) * en :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcα (Real.rpow_nonneg hb0.le p))
          hen
    _ ≤ A * b ^ k * Real.exp (-(α / 2 * d ^ 2 / b)) * en :=
        mul_le_mul_of_nonneg_right (habs p hp) hen
    _ = A * (b ^ k * Real.exp (-(α / 2 * d ^ 2 / b)) * en) := by ring

/-- Internal. The ray-curvature majorant of the closed bounds inside the centred cell is at
most `8 b^{-1/2}` times its displacement-free part, for `0 < b ≤ 1`. -/
private theorem rayMajorant_le {nb Ia R b : ℝ} {δ : Fin 2 → ℝ} (hδ : ∀ l, |δ l| < Real.pi)
    (hb0 : 0 < b) (hb₁ : b ≤ 1) (hnb : 0 ≤ nb) (hIa : 0 ≤ Ia) (hR : 0 ≤ R) :
    nb * (Ia + ((∑ l : Fin 2, |δ l|) / Real.sqrt (3 * b)) * R) ≤
      8 * (Real.sqrt b)⁻¹ * (nb * (Ia + R)) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
  have hsb1 : Real.sqrt b ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb₁
  have hinvs : 1 ≤ (Real.sqrt b)⁻¹ := by simpa only [inv_one] using inv_anti₀ hsb hsb1
  have hsum : ∑ l : Fin 2, |δ l| ≤ 2 * Real.pi := by
    rw [Fin.sum_univ_two]; linarith [hδ 0, hδ 1]
  have hXs : (∑ l : Fin 2, |δ l|) / Real.sqrt (3 * b) ≤ 8 * (Real.sqrt b)⁻¹ := by
    have h3b : 0 < Real.sqrt (3 * b) := Real.sqrt_pos.2 (mul_pos three_pos hb0)
    rw [div_le_iff₀ h3b]
    have h1 : 1 ≤ (Real.sqrt b)⁻¹ * Real.sqrt (3 * b) := by
      calc (1 : ℝ) = (Real.sqrt b)⁻¹ * Real.sqrt b := (inv_mul_cancel₀ hsb.ne').symm
        _ ≤ (Real.sqrt b)⁻¹ * Real.sqrt (3 * b) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (inv_nonneg.2 hsb.le)
    nlinarith [h1, Real.pi_le_four, hsum]
  calc nb * (Ia + ((∑ l : Fin 2, |δ l|) / Real.sqrt (3 * b)) * R)
      ≤ nb * (8 * (Real.sqrt b)⁻¹ * Ia + 8 * (Real.sqrt b)⁻¹ * R) :=
        mul_le_mul_of_nonneg_left (add_le_add (by nlinarith [hinvs, hIa])
          (mul_le_mul_of_nonneg_right hXs hR)) hnb
    _ = 8 * (Real.sqrt b)⁻¹ * (nb * (Ia + R)) := by ring

/-- Internal. The ray-curvature term costs one additional half power of the lag in the
first-order profile of the closed column bound. -/
private theorem deriv_profile_le {b ℓ L E en AG : ℝ} (hb0 : 0 < b)
    (hℓ : ℓ ≤ 8 * (Real.sqrt b)⁻¹ * L) (hE : 0 ≤ E) (hen : 0 ≤ en) (hL : 0 ≤ L)
    (hprof : b ^ (-(3 / 2) : ℝ) * E * en ≤ AG) :
    (b ^ (-(3 / 2) : ℝ) * E + ℓ * (b ^ (-1 : ℝ) * E)) * en ≤ (1 + 8 * L) * AG := by
  have hrp : b ^ (-1 : ℝ) * (Real.sqrt b)⁻¹ = b ^ (-(3 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hb0.le, ← Real.rpow_add hb0]
    congr 1; norm_num
  have hr1 : 0 ≤ b ^ (-1 : ℝ) * E := mul_nonneg (Real.rpow_nonneg hb0.le _) hE
  have hlr : ℓ * (b ^ (-1 : ℝ) * E) ≤ 8 * L * (b ^ (-(3 / 2) : ℝ) * E) := by
    calc ℓ * (b ^ (-1 : ℝ) * E) ≤ 8 * (Real.sqrt b)⁻¹ * L * (b ^ (-1 : ℝ) * E) :=
          mul_le_mul_of_nonneg_right hℓ hr1
      _ = 8 * L * ((b ^ (-1 : ℝ) * (Real.sqrt b)⁻¹) * E) := by ring
      _ = 8 * L * (b ^ (-(3 / 2) : ℝ) * E) := by rw [hrp]
  calc (b ^ (-(3 / 2) : ℝ) * E + ℓ * (b ^ (-1 : ℝ) * E)) * en
      ≤ (b ^ (-(3 / 2) : ℝ) * E + 8 * L * (b ^ (-(3 / 2) : ℝ) * E)) * en :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl hlr) hen
    _ = (1 + 8 * L) * (b ^ (-(3 / 2) : ℝ) * E * en) := by ring
    _ ≤ (1 + 8 * L) * AG := mul_le_mul_of_nonneg_left hprof (by linarith)

/-- Internal ENNReal arithmetic for the order-zero closed column bound. -/
private theorem ofReal_le_of_column_bound {x C r en A g : ℝ} {Λ Y : ℝ≥0∞} (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hr : 0 ≤ r)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal C * Λ * ENNReal.ofReal r * ENNReal.ofReal en)
    (hre : r * en ≤ A * g) (hΛY : Λ * ENNReal.ofReal g ≤ Y) :
    ENNReal.ofReal x ≤ ENNReal.ofReal (C * A) * Y := by
  calc ENNReal.ofReal x
      ≤ ENNReal.ofReal C * Λ * ENNReal.ofReal r * ENNReal.ofReal en := h
    _ = ENNReal.ofReal C * Λ * ENNReal.ofReal (r * en) := by
        rw [mul_assoc (ENNReal.ofReal C * Λ), ← ENNReal.ofReal_mul hr]
    _ ≤ ENNReal.ofReal C * Λ * ENNReal.ofReal (A * g) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hre)
    _ = ENNReal.ofReal (C * A) * (Λ * ENNReal.ofReal g) := by
        rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hC]; ring
    _ ≤ ENNReal.ofReal (C * A) * Y := mul_le_mul' le_rfl hΛY

/-- Internal ENNReal arithmetic for the order-one closed column bound. -/
private theorem ofReal_le_of_column_deriv_bound {x C r₁ r₂ ℓ en A g L : ℝ} {Λ Y : ℝ≥0∞}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hℓ : 0 ≤ ℓ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hL : 0 ≤ L)
    (hAg : 0 ≤ A * g)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal C * Λ *
      (ENNReal.ofReal r₂ + ENNReal.ofReal ℓ * ENNReal.ofReal r₁) * ENNReal.ofReal en)
    (hre : (r₂ + ℓ * r₁) * en ≤ (1 + 8 * L) * (A * g))
    (hΛLY : Λ * (1 + ENNReal.ofReal L) * ENNReal.ofReal g ≤ Y) :
    ENNReal.ofReal x ≤ ENNReal.ofReal (8 * (C * A)) * Y := by
  have hsum0 : 0 ≤ r₂ + ℓ * r₁ := add_nonneg hr₂ (mul_nonneg hℓ hr₁)
  have h1L : (0 : ℝ) ≤ 1 + L := by linarith
  have h8 : (0 : ℝ) ≤ 8 := by norm_num
  calc ENNReal.ofReal x
      ≤ ENNReal.ofReal C * Λ *
        (ENNReal.ofReal r₂ + ENNReal.ofReal ℓ * ENNReal.ofReal r₁) * ENNReal.ofReal en := h
    _ = ENNReal.ofReal C * Λ * ENNReal.ofReal ((r₂ + ℓ * r₁) * en) := by
        rw [mul_assoc (ENNReal.ofReal C * Λ), ← ENNReal.ofReal_mul hℓ,
          ← ENNReal.ofReal_add hr₂ (mul_nonneg hℓ hr₁), ← ENNReal.ofReal_mul hsum0]
    _ ≤ ENNReal.ofReal C * Λ * ENNReal.ofReal ((1 + 8 * L) * (A * g)) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hre)
    _ ≤ ENNReal.ofReal C * Λ * ENNReal.ofReal (8 * (1 + L) * (A * g)) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by linarith) hAg))
    _ = ENNReal.ofReal C * Λ * (ENNReal.ofReal 8 * (1 + ENNReal.ofReal L) *
        (ENNReal.ofReal A * ENNReal.ofReal g)) := by
        rw [ENNReal.ofReal_mul (mul_nonneg h8 h1L), ENNReal.ofReal_mul h8,
          ENNReal.ofReal_add zero_le_one hL, ENNReal.ofReal_one, ENNReal.ofReal_mul hA]
    _ = ENNReal.ofReal (8 * (C * A)) * (Λ * (1 + ENNReal.ofReal L) * ENNReal.ofReal g) := by
        rw [ENNReal.ofReal_mul h8, ENNReal.ofReal_mul hC]; ring
    _ ≤ ENNReal.ofReal (8 * (C * A)) * Y := mul_le_mul' le_rfl hΛLY

private theorem ofReal_le_mul_of_le {x m g : ℝ} {Y : ℝ≥0∞} (hm : 0 ≤ m) (h : x ≤ m * g)
    (hGY : ENNReal.ofReal g ≤ Y) : ENNReal.ofReal x ≤ ENNReal.ofReal m * Y := by
  calc ENNReal.ofReal x ≤ ENNReal.ofReal (m * g) := ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal m * ENNReal.ofReal g := ENNReal.ofReal_mul hm
    _ ≤ ENNReal.ofReal m * Y := mul_le_mul' le_rfl hGY

/-- Internal. The time-zero heat kernel times the curvature growth factor is dominated by
`e^{2K} b⁻¹ exp(-α‖δ‖²/b)` when `α ≤ 1/4` and `0 < b ≤ 1`. -/
private theorem exp_mul_mehlerKernel_zero_le {K b α : ℝ} (hK : 0 ≤ K) (hb0 : 0 < b)
    (hb₁ : b ≤ 1) (hα4 : α ≤ 1 / 4) (δ : Fin 2 → ℝ) :
    Real.exp (2 * K * b) * mehlerKernel 0 b δ ≤
      Real.exp (2 * K) * (b⁻¹ * Real.exp (-(α * ‖δ‖ ^ 2 / b))) := by
  have hEexp : α * ‖δ‖ ^ 2 / b ≤ 1 / (4 * b) * planeSq δ := by
    calc α * ‖δ‖ ^ 2 / b ≤ 1 / 4 * planeSq δ / b :=
          div_le_div_of_nonneg_right
            (mul_le_mul hα4 (norm_sq_le_planeSq δ) (sq_nonneg _) (by norm_num)) hb0.le
      _ = 1 / (4 * b) * planeSq δ := by ring
  have hexp : Real.exp (2 * K * b) ≤ Real.exp (2 * K) :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hb₁ hK])
  have h4πb : 0 < 4 * Real.pi * b := mul_pos (mul_pos four_pos Real.pi_pos) hb0
  have hinv : 1 / (4 * Real.pi * b) ≤ b⁻¹ := by
    rw [one_div]; exact inv_anti₀ hb0 (by nlinarith [Real.pi_gt_three])
  have hEm : Real.exp (-(1 / (4 * b) * planeSq δ)) ≤ Real.exp (-(α * ‖δ‖ ^ 2 / b)) :=
    Real.exp_le_exp.2 (neg_le_neg hEexp)
  rw [mehlerKernel_zero]
  exact mul_le_mul hexp (mul_le_mul hinv hEm (Real.exp_pos _).le (inv_nonneg.2 hb0.le))
    (mul_nonneg (div_nonneg zero_le_one h4πb.le) (Real.exp_pos _).le) (Real.exp_pos _).le

/-- Internal (model half of L5963–5967). On the annulus, the stationary Mehler column and its
plane partials are bounded by the absorbed profile `G`. -/
private theorem stationaryMehler_annulus_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : E →ₗ[ℝ] E}
    (hX : ∀ u w : E, inner ℝ (X u) w = -inner ℝ u (X w)) {K b α G : ℝ} (hK : 0 ≤ K)
    (hXK : ∀ u, ‖X u‖ ≤ K * ‖u‖) (hb0 : 0 < b) (hb₁ : b ≤ 1) {δ : Fin 2 → ℝ}
    (hδ : ∀ l, |δ l| < Real.pi) (hα4 : α ≤ 1 / 4) (e : OneFormVal E)
    (hprof : ∀ p : ℝ, -2 ≤ p → b ^ p * Real.exp (-(α * ‖δ‖ ^ 2 / b)) * ‖e‖ ≤ G) :
    ‖stationaryMehlerF X hX b δ e‖ ≤ Real.exp (2 * K) * G ∧
      ∀ j : Fin 2, ‖planePartialV j (fun z => stationaryMehlerF X hX b z e) δ‖ ≤
        Real.pi * (1 + K) * Real.exp (2 * K) * G := by
  have hK1 : 0 ≤ 1 + K := by linarith
  have hF3 := exp_mul_mehlerKernel_zero_le (α := α) hK hb0 hb₁ hα4 δ
  refine ⟨?_, fun j => ?_⟩
  · calc ‖stationaryMehlerF X hX b δ e‖
        ≤ Real.exp (2 * K * b) * mehlerKernel 0 b δ * ‖e‖ :=
          norm_stationaryMehlerF_apply_le hX hb0 δ e hK hXK
      _ ≤ Real.exp (2 * K) * (b⁻¹ * Real.exp (-(α * ‖δ‖ ^ 2 / b))) * ‖e‖ :=
          mul_le_mul_of_nonneg_right hF3 (norm_nonneg e)
      _ = Real.exp (2 * K) * (b ^ (-1 : ℝ) * Real.exp (-(α * ‖δ‖ ^ 2 / b)) * ‖e‖) := by
          rw [Real.rpow_neg_one]; ring
      _ ≤ Real.exp (2 * K) * G :=
          mul_le_mul_of_nonneg_left (hprof (-1) (by norm_num)) (Real.exp_pos _).le
  · have h1Kb : 0 ≤ (1 + K) * b⁻¹ := mul_nonneg hK1 (inv_nonneg.2 hb0.le)
    have hF1 : (1 + K * b) / (2 * b) ≤ (1 + K) * b⁻¹ := by
      rw [div_le_iff₀ (mul_pos two_pos hb0)]
      have hbb : b⁻¹ * b = 1 := inv_mul_cancel₀ hb0.ne'
      calc 1 + K * b ≤ 2 * (1 + K) := by nlinarith [mul_le_mul_of_nonneg_left hb₁ hK]
        _ = (1 + K) * 2 * (b⁻¹ * b) := by rw [hbb]; ring
        _ = (1 + K) * b⁻¹ * (2 * b) := by ring
    calc ‖planePartialV j (fun z => stationaryMehlerF X hX b z e) δ‖
        ≤ (1 + K * b) / (2 * b) * |δ j| *
          (Real.exp (2 * K * b) * mehlerKernel 0 b δ) * ‖e‖ :=
          norm_planePartialV_stationaryMehlerF_le hX hb0 δ j e hK hXK
      _ ≤ (1 + K) * b⁻¹ * Real.pi *
          (Real.exp (2 * K) * (b⁻¹ * Real.exp (-(α * ‖δ‖ ^ 2 / b)))) * ‖e‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hF1 (hδ j).le (abs_nonneg _) h1Kb) hF3
              (mul_nonneg (Real.exp_pos _).le (mehlerKernel_pos 0 hb0 δ).le)
              (mul_nonneg h1Kb Real.pi_pos.le)) (norm_nonneg e)
      _ = Real.pi * (1 + K) * Real.exp (2 * K) *
          (b ^ (-2 : ℝ) * Real.exp (-(α * ‖δ‖ ^ 2 / b)) * ‖e‖) := by
          rw [Real.rpow_neg hb0.le, Real.rpow_two]; ring
      _ ≤ Real.pi * (1 + K) * Real.exp (2 * K) * G :=
          mul_le_mul_of_nonneg_left (hprof (-2) le_rfl)
            (mul_nonneg (mul_nonneg Real.pi_pos.le hK1) (Real.exp_pos _).le)

/-- Internal. Assembly of `R₄` for `w = v − 𝔰` from component bounds of `v` and its line
derivatives and from bounds of the stationary model and its plane partials. -/
private theorem cutoffCommutator_assembly {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : E →ₗ[ℝ] E}
    (hX : ∀ u w : E, inner ℝ (X u) w = -inner ℝ u (X w)) {K M : ℝ} (hK : 0 ≤ K)
    (hXK : ∀ u, ‖X u‖ ≤ K * ‖u‖) (hM : 0 ≤ M) {χ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hχ₁ : ∀ j, |planePartial j χ δ| ≤ M) (hχ₂ : |planeLap χ δ| ≤ M)
    (hχ₃ : |planeAngularV χ δ| ≤ M) {b : ℝ} {e : OneFormVal E}
    {v w : (Fin 2 → ℝ) → OneFormVal E} (hw : ∀ z, w z = v z - stationaryMehlerF X hX b z e)
    {D : Fin 2 → Fin 2 → E}
    (hD : ∀ j i, HasDerivAt (fun s : ℝ => v (δ + Pi.single j s) i) (D j i) 0)
    {Y : ℝ≥0∞} {a₀ a₁ m₀ m₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (hv0 : ∀ i, ENNReal.ofReal ‖v δ i‖ ≤ ENNReal.ofReal a₀ * Y)
    (hD1 : ∀ j i, ENNReal.ofReal ‖D j i‖ ≤ ENNReal.ofReal a₁ * Y)
    (hs0 : ENNReal.ofReal ‖stationaryMehlerF X hX b δ e‖ ≤ ENNReal.ofReal m₀ * Y)
    (hs1 : ∀ j, ENNReal.ofReal ‖planePartialV j (fun z => stationaryMehlerF X hX b z e) δ‖ ≤
      ENNReal.ofReal m₁ * Y) :
    ENNReal.ofReal ‖-(∑ j : Fin 2, (2 * planePartial j χ δ) • planePartialV j w δ)
        - planeLap χ δ • w δ - planeAngularV χ δ • diagBlock X (w δ)‖ ≤
      ENNReal.ofReal (4 * M * (2 * a₁ + m₁) + M * (1 + K) * (2 * a₀ + m₀)) * Y := by
  have hw0 : ENNReal.ofReal ‖w δ‖ ≤ ENNReal.ofReal (2 * a₀ + m₀) * Y := by
    have hr : ‖w δ‖ ≤ ‖v δ 0‖ + ‖v δ 1‖ + ‖stationaryMehlerF X hX b δ e‖ := by
      rw [hw δ]
      exact (norm_sub_le _ _).trans (add_le_add (norm_oneFormVal_le_add _) le_rfl)
    exact (ENNReal.ofReal_le_ofReal hr).trans (ofReal_add_add_le (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) ha₀ hm₀ (hv0 0) (hv0 1) hs0)
  have hw1 (j : Fin 2) :
      ENNReal.ofReal ‖planePartialV j w δ‖ ≤ ENNReal.ofReal (2 * a₁ + m₁) * Y := by
    have hV : HasDerivAt (fun s : ℝ => v (δ + Pi.single j s)) (WithLp.toLp 2 (D j)) 0 :=
      hasDerivAt_oneFormVal_of_components (f := fun s : ℝ => v (δ + Pi.single j s))
        (f' := WithLp.toLp 2 (D j)) (fun i => hD j i)
    have hline : DifferentiableAt ℝ (fun s : ℝ => δ + Pi.single j s) 0 := by
      have hl : (fun s : ℝ => δ + Pi.single j s) = fun s : ℝ => δ + s • Pi.single j (1 : ℝ) :=
        funext fun s => by rw [pi_single_eq_smul_one j s]
      rw [hl]
      exact (differentiableAt_id.smul_const _).const_add δ
    have hS : HasDerivAt (fun s : ℝ => stationaryMehlerF X hX b (δ + Pi.single j s) e)
        (planePartialV j (fun z => stationaryMehlerF X hX b z e) δ) 0 := by
      have h := ((((contDiff_stationaryMehlerF_column hX b e).differentiable (by simp))
        _).comp (0 : ℝ) hline).hasDerivAt
      simp only [Function.comp_def] at h
      exact h
    have hwfun : (fun s : ℝ => w (δ + Pi.single j s)) = fun s : ℝ =>
        v (δ + Pi.single j s) - stationaryMehlerF X hX b (δ + Pi.single j s) e :=
      funext fun s => hw _
    have hW : HasDerivAt (fun s : ℝ => w (δ + Pi.single j s))
        (WithLp.toLp 2 (D j) - planePartialV j (fun z => stationaryMehlerF X hX b z e) δ) 0 := by
      rw [hwfun]
      exact hV.sub hS
    have hpw : planePartialV j w δ =
        WithLp.toLp 2 (D j) - planePartialV j (fun z => stationaryMehlerF X hX b z e) δ :=
      hW.deriv
    have hr : ‖planePartialV j w δ‖ ≤ ‖D j 0‖ + ‖D j 1‖ +
        ‖planePartialV j (fun z => stationaryMehlerF X hX b z e) δ‖ := by
      rw [hpw]
      exact (norm_sub_le _ _).trans (add_le_add (norm_oneFormVal_le_add _) le_rfl)
    exact (ENNReal.ofReal_le_ofReal hr).trans (ofReal_add_add_le (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) ha₁ hm₁ (hD1 j 0) (hD1 j 1) (hs1 j))
  exact ofReal_norm_cutoffCommutator_le (w := w) hK hXK hM hχ₁ hχ₂ hχ₃
    (add_nonneg (mul_nonneg zero_le_two ha₀) hm₀) (add_nonneg (mul_nonneg zero_le_two ha₁) hm₁)
    hw0 hw1

/-- The order-zero and order-one bounds from
`eventually_exists_timeZeroTrace_conjugated_column_bounds` supply the annular gain `b ^ k`
for the cutoff commutator of `w = v − 𝔰_X^F(b, ·) e` (L5955 and L5963–5967). -/
private theorem timeZero_cutoffCommutator_core {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : E →ₗ[ℝ] E}
    (hX : ∀ u w : E, inner ℝ (X u) w = -inner ℝ u (X w)) {K M : ℝ} (hK : 0 ≤ K)
    (hXK : ∀ u, ‖X u‖ ≤ K * ‖u‖) (hM : 0 ≤ M) {χ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hδ : ∀ l, |δ l| < Real.pi) (hχ₁ : ∀ j, |planePartial j χ δ| ≤ M)
    (hχ₂ : |planeLap χ δ| ≤ M) (hχ₃ : |planeAngularV χ δ| ≤ M)
    {b c α A C L ℓ : ℝ} {k : ℕ} (hb0 : 0 < b) (hb₁ : b ≤ 1) (hαc : α ≤ c)
    (hα4 : α ≤ 1 / 4) (hA : 0 ≤ A) (hC : 0 ≤ C) (hL : 0 ≤ L) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ 8 * (Real.sqrt b)⁻¹ * L)
    (hAbs : ∀ p : ℝ, -2 ≤ p → b ^ p * Real.exp (-(α * ‖δ‖ ^ 2 / b)) ≤
      A * b ^ k * Real.exp (-(α / 2 * ‖δ‖ ^ 2 / b)))
    {e : OneFormVal E} {v w : (Fin 2 → ℝ) → OneFormVal E}
    (hw : ∀ z, w z = v z - stationaryMehlerF X hX b z e) {Λ : ℝ≥0∞}
    (hsz : ∀ i, ENNReal.ofReal ‖v δ i‖ ≤ ENNReal.ofReal C * Λ *
      ENNReal.ofReal (b ^ (-1 : ℝ) * Real.exp (-(c * ‖δ‖ ^ 2 / b))) * ENNReal.ofReal ‖e‖)
    (hder : ∀ j i, ∃ D : E, HasDerivAt (fun s : ℝ => v (δ + Pi.single j s) i) D 0 ∧
      ENNReal.ofReal ‖D‖ ≤ ENNReal.ofReal C * Λ *
        (ENNReal.ofReal (b ^ (-(3 / 2) : ℝ) * Real.exp (-(c * ‖δ‖ ^ 2 / b))) +
          ENNReal.ofReal ℓ * ENNReal.ofReal (b ^ (-1 : ℝ) * Real.exp (-(c * ‖δ‖ ^ 2 / b)))) *
        ENNReal.ofReal ‖e‖) :
    ENNReal.ofReal ‖-(∑ j : Fin 2, (2 * planePartial j χ δ) • planePartialV j w δ)
        - planeLap χ δ • w δ - planeAngularV χ δ • diagBlock X (w δ)‖ ≤
      ENNReal.ofReal (4 * M * (2 * (8 * (C * A)) + Real.pi * (1 + K) * Real.exp (2 * K) * A) +
          M * (1 + K) * (2 * (C * A) + Real.exp (2 * K) * A) + 1) *
        (Λ * (1 + ENNReal.ofReal L) + 1) *
        ENNReal.ofReal (b ^ k * Real.exp (-(α / 2 * ‖δ‖ ^ 2 / b)) * ‖e‖) := by
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = b ^ k * Real.exp (-(α / 2 * ‖δ‖ ^ 2 / b)) * ‖e‖ :=
    ⟨_, rfl⟩
  rw [← hgdef]
  have hg0 : 0 ≤ g := by
    rw [hgdef]
    exact mul_nonneg (mul_nonneg (pow_nonneg hb0.le _) (Real.exp_pos _).le) (norm_nonneg _)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ≥0∞, Y = (Λ * (1 + ENNReal.ofReal L) + 1) * ENNReal.ofReal g :=
    ⟨_, rfl⟩
  have hΛY : Λ * ENNReal.ofReal g ≤ Y := by
    rw [hY]
    refine mul_le_mul' ?_ le_rfl
    calc Λ = Λ * 1 := (mul_one Λ).symm
      _ ≤ Λ * (1 + ENNReal.ofReal L) := mul_le_mul' le_rfl le_self_add
      _ ≤ Λ * (1 + ENNReal.ofReal L) + 1 := le_self_add
  have hΛLY : Λ * (1 + ENNReal.ofReal L) * ENNReal.ofReal g ≤ Y := by
    rw [hY]; exact mul_le_mul' le_self_add le_rfl
  have hGY : ENNReal.ofReal g ≤ Y := by
    rw [hY]
    calc ENNReal.ofReal g = 1 * ENNReal.ofReal g := (one_mul _).symm
      _ ≤ (Λ * (1 + ENNReal.ofReal L) + 1) * ENNReal.ofReal g := mul_le_mul' le_add_self le_rfl
  have hprofα : ∀ p : ℝ, -2 ≤ p → b ^ p * Real.exp (-(α * ‖δ‖ ^ 2 / b)) * ‖e‖ ≤ A * g := by
    intro p hp
    rw [hgdef]
    exact profile_le_of_absorb hb0 le_rfl (norm_nonneg e) hAbs p hp
  have hprofc : ∀ p : ℝ, -2 ≤ p → b ^ p * Real.exp (-(c * ‖δ‖ ^ 2 / b)) * ‖e‖ ≤ A * g := by
    intro p hp
    rw [hgdef]
    exact profile_le_of_absorb hb0 hαc (norm_nonneg e) hAbs p hp
  have hK1 : 0 ≤ 1 + K := by linarith
  have hCA : 0 ≤ C * A := mul_nonneg hC hA
  have h8CA : 0 ≤ 8 * (C * A) := mul_nonneg (by norm_num) hCA
  have hm₀ : 0 ≤ Real.exp (2 * K) * A := mul_nonneg (Real.exp_pos _).le hA
  have hm₁ : 0 ≤ Real.pi * (1 + K) * Real.exp (2 * K) * A :=
    mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hK1) (Real.exp_pos _).le) hA
  have hr1 : 0 ≤ b ^ (-1 : ℝ) * Real.exp (-(c * ‖δ‖ ^ 2 / b)) :=
    mul_nonneg (Real.rpow_nonneg hb0.le _) (Real.exp_pos _).le
  have hr2 : 0 ≤ b ^ (-(3 / 2) : ℝ) * Real.exp (-(c * ‖δ‖ ^ 2 / b)) :=
    mul_nonneg (Real.rpow_nonneg hb0.le _) (Real.exp_pos _).le
  have hv0 : ∀ i, ENNReal.ofReal ‖v δ i‖ ≤ ENNReal.ofReal (C * A) * Y := fun i =>
    ofReal_le_of_column_bound hC hA hr1 (hsz i) (hprofc (-1) (by norm_num)) hΛY
  have hreal : (b ^ (-(3 / 2) : ℝ) * Real.exp (-(c * ‖δ‖ ^ 2 / b)) +
      ℓ * (b ^ (-1 : ℝ) * Real.exp (-(c * ‖δ‖ ^ 2 / b)))) * ‖e‖ ≤ (1 + 8 * L) * (A * g) :=
    deriv_profile_le hb0 hℓ (Real.exp_pos _).le (norm_nonneg e) hL
      (hprofc (-(3 / 2)) (by norm_num))
  have hder' : ∀ j i, ∃ D : E, HasDerivAt (fun s : ℝ => v (δ + Pi.single j s) i) D 0 ∧
      ENNReal.ofReal ‖D‖ ≤ ENNReal.ofReal (8 * (C * A)) * Y := by
    intro j i
    obtain ⟨D, hD, hDle⟩ := hder j i
    exact ⟨D, hD, ofReal_le_of_column_deriv_bound hC hA hℓ0 hr1 hr2 hL (mul_nonneg hA hg0)
      hDle hreal hΛLY⟩
  choose D hD hDle using hder'
  obtain ⟨hs0r, hs1r⟩ := stationaryMehler_annulus_bounds hX hK hXK hb0 hb₁ hδ hα4 e hprofα
  have hs0 := ofReal_le_mul_of_le (Y := Y) hm₀ (hs0r.trans_eq (mul_assoc _ _ _).symm) hGY
  have hs1 : ∀ j, ENNReal.ofReal ‖planePartialV j (fun z => stationaryMehlerF X hX b z e) δ‖ ≤
      ENNReal.ofReal (Real.pi * (1 + K) * Real.exp (2 * K) * A) * Y := fun j =>
    ofReal_le_mul_of_le hm₁ ((hs1r j).trans_eq (mul_assoc _ _ _).symm) hGY
  have key := cutoffCommutator_assembly hX hK hXK hM hχ₁ hχ₂ hχ₃ hw hD hCA h8CA hm₀ hm₁
    hv0 hDle hs0 hs1
  calc _ ≤ _ := key
    _ ≤ ENNReal.ofReal (4 * M * (2 * (8 * (C * A)) + Real.pi * (1 + K) * Real.exp (2 * K) * A) +
          M * (1 + K) * (2 * (C * A) + Real.exp (2 * K) * A) + 1) * Y :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
    _ = _ := by rw [hY]; exact (mul_assoc _ _ _).symm

/-- Internal cutoff commutator estimate for a finite-dimensional skew Lie action and a
general skew stationary operator on the fibre. -/
theorem eventually_exists_timeZeroTrace_cutoffCommutator_le_of_skewAction
    (S : YMHSetting n 𝔤 V) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c : ℝ, 0 < c ∧
      ∀ {M K : ℝ}, 0 ≤ M → 0 ≤ K → ∃ Ck : ℝ, 0 < Ck ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
        ∀ b ∈ Ioc 0 T, b ≤ 1 →
        ∃ K₀ : Torus2 → Torus2 → OneFormVal E →L[ℝ] OneFormVal E,
          (∀ y x, Tendsto (fun r => q r y b x) (𝓝[>] 0) (𝓝 (K₀ y x))) ∧
          ∀ (y : Fin 2 → ℝ) {δ : Fin 2 → ℝ}, (∀ l, |δ l| < Real.pi) → ρ ≤ ‖δ‖ →
          ∀ (e : OneFormVal E) {X : E →ₗ[ℝ] E}
            (hX : ∀ u w : E, inner ℝ (X u) w = -inner ℝ u (X w)),
          (∀ u, ‖X u‖ ≤ K * ‖u‖) →
          ∀ {χ : (Fin 2 → ℝ) → ℝ},
          (∀ j, |planePartial j χ δ| ≤ M) → |planeLap χ δ| ≤ M →
          |planeAngularV χ δ| ≤ M →
          ∀ {a f : ℝ → ℝ}, (∀ t ∈ Icc 0 b, 0 ≤ a t) →
          (∀ t ∈ Icc 0 b, 0 ≤ f t) →
          IntervalIntegrable a volume 0 b → IntervalIntegrable f volume 0 b →
          IntervalIntegrable (fun t => f t ^ 2) volume 0 b →
          (∀ t ∈ Ioo 0 b, ∀ x j, ‖deriv (fun r => B r x) t j‖ ≤ a t) →
          (∀ t ∈ Ioo 0 b, ∀ x l j, ‖curvature S (B t) x l j‖ ≤ f t) →
          let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
          let P (z : Fin 2 → ℝ) := transportAlongRay act hskew
            hB.1.continuousOn y b z 1
          let v (z : Fin 2 → ℝ) : OneFormVal E := WithLp.toLp 2 fun i =>
            (P z).adjoint (K₀ (torusProj y) (torusProj (y + z)) e i)
          let w (z : Fin 2 → ℝ) := v z - stationaryMehlerF X hX b z e
          let Λ := gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
            (1 + curvNorm S B (fun r => curvature S (B r)) 0 T 1)
          let L := ‖act.toContinuousBilinearMap‖ *
            ((∫ t in (0 : ℝ)..b, a t) + Real.sqrt (∫ t in (0 : ℝ)..b, f t ^ 2))
          ENNReal.ofReal ‖-(∑ j : Fin 2, (2 * planePartial j χ δ) • planePartialV j w δ)
              - planeLap χ δ • w δ - planeAngularV χ δ • diagBlock X (w δ)‖ ≤
            ENNReal.ofReal Ck * (Λ * (1 + ENNReal.ofReal L) + 1) *
              ENNReal.ofReal (b ^ k * Real.exp (-(c * ‖δ‖ ^ 2 / b)) * ‖e‖) := by
  filter_upwards
      [eventually_exists_timeZeroTrace_conjugated_column_bounds_of_skewAction
        S act hLie hskew] with C₀ hC₀
  obtain ⟨c, C, hc, hC, hk⟩ := hC₀
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = min c (1 / 4) := ⟨_, rfl⟩
  have hα : 0 < α := by rw [hαdef]; exact lt_min hc (by norm_num)
  have hαc : α ≤ c := by rw [hαdef]; exact min_le_left _ _
  have hα4 : α ≤ 1 / 4 := by rw [hαdef]; exact min_le_right _ _
  obtain ⟨A, hA, hAbs⟩ := exists_rpow_mul_exp_le_pow_mul_exp_of_separated k hα hρ
  refine ⟨α / 2, half_pos hα, ?_⟩
  intro M K hM hK
  have hK1 : 0 ≤ 1 + K := by linarith
  have hCA : 0 ≤ C * A := mul_nonneg hC.le hA.le
  have hQ : 0 ≤ 4 * M * (2 * (8 * (C * A)) + Real.pi * (1 + K) * Real.exp (2 * K) * A) +
      M * (1 + K) * (2 * (C * A) + Real.exp (2 * K) * A) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM)
      (add_nonneg (mul_nonneg zero_le_two (mul_nonneg (by norm_num) hCA))
        (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hK1) (Real.exp_pos _).le) hA.le)))
      (mul_nonneg (mul_nonneg hM hK1)
        (add_nonneg (mul_nonneg zero_le_two hCA) (mul_nonneg (Real.exp_pos _).le hA.le)))
  refine ⟨4 * M * (2 * (8 * (C * A)) + Real.pi * (1 + K) * Real.exp (2 * K) * A) +
      M * (1 + K) * (2 * (C * A) + Real.exp (2 * K) * A) + 1, by linarith, ?_⟩
  intro T B hB q hq b hb hb₁
  obtain ⟨K', -, -, hK't, hbd⟩ := hk hB hq b hb hb₁
  refine ⟨K' 0, hK't, ?_⟩
  intro y δ hδ hρδ e X hX hXK χ hχ₁ hχ₂ hχ₃ a f ha0 hf0 ha hf hf₂ hTime hCurv _ P v w Λ L
  have hb0 : 0 < b := hb.1
  have hIa : 0 ≤ ∫ t in (0 : ℝ)..b, a t := intervalIntegral.integral_nonneg hb0.le ha0
  have hR := Real.sqrt_nonneg (∫ t in (0 : ℝ)..b, f t ^ 2)
  have hL0 : 0 ≤ L := mul_nonneg (norm_nonneg _) (add_nonneg hIa hR)
  have hdist : dist (torusProj (y + δ)) (torusProj y) = ‖δ‖ :=
    dist_torusProj_add_eq_norm_of_abs_lt_pi y δ hδ
  have hsz : ∀ i : Fin 2, ENNReal.ofReal ‖v δ i‖ ≤ ENNReal.ofReal C * Λ *
      ENNReal.ofReal (b ^ (-1 : ℝ) * Real.exp (-(c * ‖δ‖ ^ 2 / b))) * ENNReal.ofReal ‖e‖ := by
    intro i
    obtain ⟨h, -⟩ := hbd y hδ 0 i e ha0 hf0 ha hf hf₂
      (fun t ht x => hTime t ht x 0) (fun t ht x l => hCurv t ht x l 0)
    rw [hdist, mul_assoc (ENNReal.ofReal C)] at h
    exact h
  have hder : ∀ j i : Fin 2, ∃ D : E, HasDerivAt
      (fun s : ℝ => v (δ + Pi.single j s) i) D 0 ∧
      ENNReal.ofReal ‖D‖ ≤ ENNReal.ofReal C * Λ *
        (ENNReal.ofReal (b ^ (-(3 / 2) : ℝ) * Real.exp (-(c * ‖δ‖ ^ 2 / b))) +
          ENNReal.ofReal (‖act.toContinuousBilinearMap‖ *
            ((∫ t in (0 : ℝ)..b, a t) + ((∑ l : Fin 2, |δ l|) / Real.sqrt (3 * b)) *
              Real.sqrt (∫ t in (0 : ℝ)..b, f t ^ 2))) *
            ENNReal.ofReal (b ^ (-1 : ℝ) * Real.exp (-(c * ‖δ‖ ^ 2 / b)))) *
        ENNReal.ofReal ‖e‖ := by
    intro j i
    obtain ⟨-, D, hD, hDle⟩ := hbd y hδ j i e ha0 hf0 ha hf hf₂
      (fun t ht x => hTime t ht x j) (fun t ht x l => hCurv t ht x l j)
    rw [hdist, mul_assoc (ENNReal.ofReal C)] at hDle
    exact ⟨D, hasDerivAt_line_reparam
      (P := fun z => (transportAlongRay act hskew hB.1.continuousOn y b z 1).adjoint)
      (Q := fun ξ => K' 0 (torusProj y) (torusProj ξ) e i) y δ j hD, hDle⟩
  have hℓ0 : 0 ≤ ‖act.toContinuousBilinearMap‖ *
      ((∫ t in (0 : ℝ)..b, a t) + ((∑ l : Fin 2, |δ l|) / Real.sqrt (3 * b)) *
        Real.sqrt (∫ t in (0 : ℝ)..b, f t ^ 2)) :=
    mul_nonneg (norm_nonneg _) (add_nonneg hIa (mul_nonneg (div_nonneg
      (Finset.sum_nonneg fun l _ => abs_nonneg (δ l)) (Real.sqrt_nonneg _)) hR))
  have hℓ : ‖act.toContinuousBilinearMap‖ *
      ((∫ t in (0 : ℝ)..b, a t) + ((∑ l : Fin 2, |δ l|) / Real.sqrt (3 * b)) *
        Real.sqrt (∫ t in (0 : ℝ)..b, f t ^ 2)) ≤ 8 * (Real.sqrt b)⁻¹ * L :=
    rayMajorant_le hδ hb0 hb₁ (norm_nonneg _) hIa hR
  exact timeZero_cutoffCommutator_core (v := v) (w := w) hX hK hXK hM hδ hχ₁ hχ₂ hχ₃ hb0 hb₁
    hαc hα4 hA.le hC.le hL0 hℓ0 hℓ (fun p hp => hAbs hb0 hb₁ hρδ hp) (fun _ => rfl) hsz hder

/-- Internal (L5955, L5963–5967, source time `0`). On the cutoff annulus `ρ ≤ ‖δ‖` inside
the centred cell, the cutoff commutator `R₄` of `w = v − 𝔰_X^F(b, ·) e` gains any power
`b ^ k` of the lag `b ≤ 1` against the halved Gaussian. Here `v` is the inverse ray
transport, based at `(0, y)`, of the closed-source column `K₀`, the limit of `q r y b x`
as `r ↓ 0`. The bounds of orders zero and one use this same
trace. `X` is any skew map with operator bound `K` (the source's `X = F_B^{12}(0, y)` acting by
the bracket is a special case). The cutoff enters only through its first, second and angular
data `M` at `δ`. The rate `c` depends only on `C₀`. The constant `Ck` depends only on `C₀`,
`k`, `ρ`, `M` and `K`. -/
theorem eventually_exists_timeZeroTrace_cutoffCommutator_le
    (S : YMHSetting n 𝔤 V) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c : ℝ, 0 < c ∧ ∀ {M K : ℝ}, 0 ≤ M → 0 ≤ K → ∃ Ck : ℝ, 0 < Ck ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q →
        ∀ b ∈ Ioc 0 T, b ≤ 1 →
        ∃ K₀ : Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤,
          (∀ y x, Tendsto (fun r => q r y b x) (𝓝[>] 0) (𝓝 (K₀ y x))) ∧
          ∀ (y : Fin 2 → ℝ) {δ : Fin 2 → ℝ}, (∀ l, |δ l| < Real.pi) → ρ ≤ ‖δ‖ →
          ∀ (e : OneFormVal 𝔤) {X : 𝔤 →ₗ[ℝ] 𝔤}
            (hX : ∀ u w : 𝔤, inner ℝ (X u) w = -inner ℝ u (X w)),
          (∀ u, ‖X u‖ ≤ K * ‖u‖) →
          ∀ {χ : (Fin 2 → ℝ) → ℝ},
          (∀ j, |planePartial j χ δ| ≤ M) → |planeLap χ δ| ≤ M → |planeAngularV χ δ| ≤ M →
          ∀ {a f : ℝ → ℝ}, (∀ t ∈ Icc 0 b, 0 ≤ a t) → (∀ t ∈ Icc 0 b, 0 ≤ f t) →
          IntervalIntegrable a volume 0 b → IntervalIntegrable f volume 0 b →
          IntervalIntegrable (fun t => f t ^ 2) volume 0 b →
          (∀ t ∈ Ioo 0 b, ∀ x j, ‖deriv (fun r => B r x) t j‖ ≤ a t) →
          (∀ t ∈ Ioo 0 b, ∀ x l j, ‖curvature S (B t) x l j‖ ≤ f t) →
          let _ : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
          let P (z : Fin 2 → ℝ) :=
            transportAlongRay S.bracket S.inner_bracket_left hB.1.continuousOn y b z 1
          let v (z : Fin 2 → ℝ) : OneFormVal 𝔤 := WithLp.toLp 2 fun i =>
            (P z).adjoint (K₀ (torusProj y) (torusProj (y + z)) e i)
          let w (z : Fin 2 → ℝ) := v z - stationaryMehlerF X hX b z e
          let Λ := gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
            (1 + curvNorm S B (fun r => curvature S (B r)) 0 T 1)
          let L := ‖S.bracket.toContinuousBilinearMap‖ *
            ((∫ t in (0 : ℝ)..b, a t) + Real.sqrt (∫ t in (0 : ℝ)..b, f t ^ 2))
          ENNReal.ofReal ‖-(∑ j : Fin 2, (2 * planePartial j χ δ) • planePartialV j w δ)
              - planeLap χ δ • w δ - planeAngularV χ δ • diagBlock X (w δ)‖ ≤
            ENNReal.ofReal Ck * (Λ * (1 + ENNReal.ofReal L) + 1) *
              ENNReal.ofReal (b ^ k * Real.exp (-(c * ‖δ‖ ^ 2 / b)) * ‖e‖) := by
  exact eventually_exists_timeZeroTrace_cutoffCommutator_le_of_skewAction
    S S.bracket S.bracket_act S.inner_bracket_left k hρ

end CutoffCommutator

end YangMillsGlobal.Proofs

end
