module

public import YangMillsGlobal.Heat.StationaryMehlerActualAnnulus
public import YangMillsGlobal.Heat.StationaryMehlerClosedSource
public import YangMillsGlobal.YMFlow.Bracket
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.LocalizedRayTransport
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

/-- Internal. Component `i` of the length-one terminal kernel word equals the covariant
derivative of component `i` of the kernel column. -/
theorem covariantDerivativeKernelWord_singleton_oneFormAct_apply (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) {Q : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ContDiff ℝ 1 (Q ∘ torusProj)) (j i : Fin 2) (x : Torus2) (v : OneFormVal 𝔤) :
    covariantDerivativeKernelWord (oneFormAct S.bracket) A Q [j] x v i =
      covD S.bracket A j (fun z => Q z v i) x := by
  let L := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).comp
    (ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) v)
  have hconn : kernelConnection (oneFormAct S.bracket) A j x (Q x v) i =
      S.bracket (A x j) (Q x v i) := rfl
  have hpartial : torusPartial j (fun z => Q z v i) x = L (torusPartial j Q x) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hD := hQ.differentiable (by simp) ξ
    have h := L.hasFDerivAt.comp ξ hD.hasFDerivAt
    change HasFDerivAt ((fun z => Q z v i) ∘ torusProj) _ ξ at h
    rw [torusPartial_torusProj h.differentiableAt, h.fderiv, torusPartial_torusProj hD]
    rfl
  simp only [covariantDerivativeKernelWord]
  unfold covDTerminalKernel covD
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, PiLp.add_apply]
  exact congrArg₂ (· + ·) hpartial.symm hconn

/-- Internal (L5942 at source time `0`, kernel half of L5963–5973). For the smooth
time-zero trace `K` of the closed-source kernel, the inverse ray transport based at
`(0, y)` of the kernel column component and its first ordinary terminal derivative
obey the length-zero and length-one Gaussian bounds (the latter plus the ray-curvature
majorant `ℓ` times the length-zero bound). -/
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
  filter_upwards [eventually_exists_timeZeroTrace_curvatureKernel_gaussian S] with C₀ hC₀
  obtain ⟨c, C, hc, hC, hk⟩ := hC₀
  refine ⟨c, C, hc, hC, ?_⟩
  intro T B hB q hq b hb hb₁
  obtain ⟨K, hK, hKq, hKt, hGauss⟩ := hk hB hq b hb hb₁
  refine ⟨K, hK, hKq, hKt, ?_⟩
  intro y δ hδ j i v a f ha0 hf0 ha hf hf₂ hTime hCurv
  intro _ P x Λ gauss ℓ
  have hBr : ∀ X Y, S.bracket.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (S.bracket.toContinuousBilinearMap X).comp (S.bracket.toContinuousBilinearMap Y) -
        (S.bracket.toContinuousBilinearMap Y).comp (S.bracket.toContinuousBilinearMap X) := by
    intro X Y
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [LinearMap.toContinuousBilinearMap_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply]
    exact S.bracket_act X Y w
  have hbI : b ∈ Icc 0 (T - 0) := ⟨hb.1.le, by rw [sub_zero]; exact hb.2⟩
  -- the time-zero column is smooth on the lifted plane
  have hKs : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Fin 2 → ℝ => K 0 (torusProj y) (torusProj ξ)) :=
    hK.comp_contDiff ((contDiff_const (c := (0 : ℝ))).prodMk
        ((contDiff_const (c := y)).prodMk contDiff_id))
      (fun _ => ⟨⟨le_rfl, (half_pos hb.1).le⟩, mem_univ _⟩)
  have hQ1 : ContDiff ℝ 1 (K 0 (torusProj y) ∘ torusProj) := hKs.of_le (by simp)
  let g : Torus2 → 𝔤 := fun z => K 0 (torusProj y) z v i
  have hg : DifferentiableAt ℝ (g ∘ torusProj) (y + δ) := by
    have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp
      (hKs.clm_apply (contDiff_const (c := v)))
    exact (h.differentiable (by simp)) (y + δ)
  -- component identity, then the two norm transfers
  have hcomp := covariantDerivativeKernelWord_singleton_oneFormAct_apply S (B b) hQ1 j i x v
  have hcov : ‖covD S.bracket (B b) j g x‖ ≤
      ‖covariantDerivativeKernelWord (oneFormAct S.bracket) (B b) (K 0 (torusProj y)) [j] x‖ *
        ‖v‖ := by
    have he : covD S.bracket (B b) j g x =
        covariantDerivativeKernelWord (oneFormAct S.bracket) (B b) (K 0 (torusProj y)) [j]
          x v i := hcomp.symm
    rw [he]
    exact (PiLp.norm_apply_le _ i).trans (ContinuousLinearMap.le_opNorm _ _)
  have hcol : ‖g x‖ ≤ ‖K 0 (torusProj y) x‖ * ‖v‖ :=
    (PiLp.norm_apply_le _ i).trans (ContinuousLinearMap.le_opNorm _ _)
  -- the length-zero and length-one Gaussian bounds
  have h0 : ENNReal.ofReal ‖K 0 (torusProj y) x‖ ≤
      Λ * ENNReal.ofReal (b ^ (-1 : ℝ) * gauss) := by
    have h := hGauss (torusProj y) x [] (by simp)
    rw [show (-((([] : List (Fin 2)).length : ℝ) + 2) / 2) = (-1 : ℝ) by norm_num] at h
    exact h
  have h1 : ENNReal.ofReal ‖covariantDerivativeKernelWord (oneFormAct S.bracket) (B b)
      (K 0 (torusProj y)) [j] x‖ ≤ Λ * ENNReal.ofReal (b ^ (-(3 / 2) : ℝ) * gauss) := by
    have h := hGauss (torusProj y) x [j] (by simp)
    rw [show (-((([j] : List (Fin 2)).length : ℝ) + 2) / 2) = (-(3 / 2) : ℝ) by norm_num] at h
    exact h
  -- the ordinary derivative under inverse transport at base `0`
  obtain ⟨D, hD, hDle⟩ := exists_hasDerivAt_adjoint_transportAlongRay_column_norm_le S
    S.bracket S.inner_bracket_left hBr hB.1 y (lag := b) (by simpa only [sub_zero] using hb)
    j hδ (g := g) hg (a := a) (f := f)
    (by simpa only [zero_add] using ha0) (by simpa only [zero_add] using hf0)
    (by simpa only [zero_add] using ha) (by simpa only [zero_add] using hf)
    (by simpa only [zero_add] using hf₂) (by simpa only [zero_add] using hTime)
    (by simpa only [zero_add] using hCurv)
  simp only [zero_add] at hDle
  have hℓ : 0 ≤ ℓ := mul_nonneg (norm_nonneg _)
    (add_nonneg (intervalIntegral.integral_nonneg hb.1.le ha0) (by positivity))
  have hreal : ‖D‖ ≤
      ‖covariantDerivativeKernelWord (oneFormAct S.bracket) (B b) (K 0 (torusProj y)) [j] x‖ *
        ‖v‖ + ℓ * (‖K 0 (torusProj y) x‖ * ‖v‖) :=
    hDle.trans (add_le_add hcov (mul_le_mul_of_nonneg_left hcol hℓ))
  refine ⟨?_, D, hD, ?_⟩
  · calc ENNReal.ofReal ‖(P δ).adjoint (K 0 (torusProj y) x v i)‖
        = ENNReal.ofReal ‖K 0 (torusProj y) x v i‖ :=
          congrArg ENNReal.ofReal (norm_adjoint_transportAlongRay_apply S.bracket
            S.inner_bracket_left hB.1.continuousOn y δ hbI _)
      _ ≤ ENNReal.ofReal (‖K 0 (torusProj y) x‖ * ‖v‖) := ENNReal.ofReal_le_ofReal hcol
      _ = ENNReal.ofReal ‖K 0 (torusProj y) x‖ * ENNReal.ofReal ‖v‖ :=
          ENNReal.ofReal_mul (norm_nonneg _)
      _ ≤ Λ * ENNReal.ofReal (b ^ (-1 : ℝ) * gauss) * ENNReal.ofReal ‖v‖ :=
          mul_le_mul' h0 le_rfl
  · calc ENNReal.ofReal ‖D‖
        ≤ ENNReal.ofReal (‖covariantDerivativeKernelWord (oneFormAct S.bracket) (B b)
            (K 0 (torusProj y)) [j] x‖ * ‖v‖ + ℓ * (‖K 0 (torusProj y) x‖ * ‖v‖)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal ‖covariantDerivativeKernelWord (oneFormAct S.bracket) (B b)
            (K 0 (torusProj y)) [j] x‖ * ENNReal.ofReal ‖v‖ +
          ENNReal.ofReal ℓ * (ENNReal.ofReal ‖K 0 (torusProj y) x‖ * ENNReal.ofReal ‖v‖) := by
          rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hℓ (by positivity)),
            ENNReal.ofReal_mul (q := ‖v‖) (norm_nonneg
              (covariantDerivativeKernelWord (oneFormAct S.bracket) (B b) (K 0 (torusProj y)) [j] x)),
            ENNReal.ofReal_mul (q := ‖K 0 (torusProj y) x‖ * ‖v‖) hℓ,
            ENNReal.ofReal_mul (q := ‖v‖) (norm_nonneg (K 0 (torusProj y) x))]
      _ ≤ Λ * ENNReal.ofReal (b ^ (-(3 / 2) : ℝ) * gauss) * ENNReal.ofReal ‖v‖ +
          ENNReal.ofReal ℓ * (Λ * ENNReal.ofReal (b ^ (-1 : ℝ) * gauss) *
            ENNReal.ofReal ‖v‖) :=
          add_le_add (mul_le_mul' h1 le_rfl) (mul_le_mul' le_rfl (mul_le_mul' h0 le_rfl))
      _ = _ := by ring

end YangMillsGlobal.Proofs

end
