/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerSourceNorm
public import YangMillsGlobal.Stochastic.ShiftedLinearField

import Mathlib.Algebra.Order.Interval.Set.Monoid
import Mathlib.Analysis.Calculus.Deriv.Shift
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # The near–Yang–Mills comparison on a positive-time window -/

public section

open Filter Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

universe u

variable {n : ℕ} {𝔤 : Type u} {V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem slabUniformNorm_comp_const_add {E : Type*} [NormedAddCommGroup E]
    (a : ℝ) (I : Set ℝ) (f : ℝ → Torus2 → E) :
    slabUniformNorm I (fun r x => f (a + r) x) =
      slabUniformNorm ((fun r => a + r) '' I) f := by
  unfold slabUniformNorm
  refine le_antisymm (iSup_le fun p => ?_) (iSup_le fun p => ?_)
  · exact le_iSup (fun z : ((fun r => a + r) '' I) × Torus2 => ‖f z.1 z.2‖ₑ)
      (⟨a + p.1, mem_image_of_mem _ p.1.property⟩, p.2)
  · obtain ⟨r, hr, heq⟩ := p.1.property
    rw [← heq]
    exact le_iSup (fun z : I × Torus2 => ‖f (a + z.1) z.2‖ₑ) (⟨r, hr⟩, p.2)

/-- The size of the curvature for the translated flow is its size on the
original closed time window. -/
theorem nearYangMillsCurvatureSize_comp_const_add
    (S : YMHSetting n 𝔤 V) (a : ℝ) (T : ℝ≥0) (B : ℝ → Torus2 → OneFormVal 𝔤) :
    nearYangMillsCurvatureSize S T (fun r => B (a + r)) =
      slabUniformNorm (Icc a (a + T)) (fun r x => curvature S (B r) x 0 1) := by
  unfold nearYangMillsCurvatureSize
  rw [slabUniformNorm_comp_const_add a _ (fun r x => curvature S (B r) x 0 1),
    image_const_add_Icc, add_zero]

/-- Time translation preserves the five profiles with their duration weights
on the translated window in TeX lines 5495–5502. -/
theorem nearYangMillsFlowNorm_comp_const_add
    (S : YMHSetting n 𝔤 V) (a : ℝ) (T : ℝ≥0) (B : ℝ → Torus2 → OneFormVal 𝔤) :
    nearYangMillsFlowNorm S T (fun r => B (a + r)) =
      let I := Ioo a (a + T)
      let dB (r : ℝ) (x : Torus2) := deriv (fun s => B s x) r
      let F (r : ℝ) (x : Torus2) := curvature S (B r) x 0 1
      ENNReal.ofReal ((T : ℝ) ^ (3 / 2 : ℝ)) *
        slabUniformNorm I (fun r x => deriv (fun s => dB s x) r) +
        (T : ℝ≥0∞) * (slabUniformNorm I (fun r x => deriv (fun s => F s x) r) +
          slabUniformNorm I (fun r x => covariantGradientOneForm S.bracket (B r) (dB r) x)) +
        ENNReal.ofReal (Real.sqrt T) *
          (slabUniformNorm I (fun r x => covariantGradient S.bracket (B r) (F r) x) +
            slabUniformNorm I dB) := by
  let dB (r : ℝ) (x : Torus2) := deriv (fun s => B s x) r
  let F (r : ℝ) (x : Torus2) := curvature S (B r) x 0 1
  have hdB (r : ℝ) (x : Torus2) : deriv (fun s => B (a + s) x) r = dB (a + r) x :=
    deriv_comp_const_add (fun s => B s x) a r
  have hddB (r : ℝ) (x : Torus2) :
      deriv (fun s => dB (a + s) x) r = deriv (fun s => dB s x) (a + r) :=
    deriv_comp_const_add (fun s => dB s x) a r
  have hdF (r : ℝ) (x : Torus2) :
      deriv (fun s => curvature S (B (a + s)) x 0 1) r = deriv (fun s => F s x) (a + r) :=
    deriv_comp_const_add (fun s => F s x) a r
  have hNorm {E : Type u} [NormedAddCommGroup E] (f : ℝ → Torus2 → E) :
      slabUniformNorm (Ioo 0 (T : ℝ)) (fun r x => f (a + r) x) =
        slabUniformNorm (Ioo a (a + T)) f := by
    rw [slabUniformNorm_comp_const_add a _ f, image_const_add_Ioo, add_zero]
  dsimp only [nearYangMillsFlowNorm]
  simp only [hdB, hdF, hddB]
  have hTime₂ := hNorm (fun r x => deriv (fun s => dB s x) r)
  have hCurvTime := hNorm (fun r x => deriv (fun s => F s x) r)
  have hTimeGrad := hNorm (fun r x => covariantGradientOneForm S.bracket (B r) (dB r) x)
  have hCurvGrad := hNorm (fun r x => covariantGradient S.bracket (B r) (F r) x)
  rw [hTime₂, hCurvTime, hTimeGrad, hCurvGrad, hNorm dB]

private theorem slabUniformNorm_mono {E : Type*} [NormedAddCommGroup E]
    {I J : Set ℝ} (hIJ : I ⊆ J) (f : ℝ → Torus2 → E) :
    slabUniformNorm I f ≤ slabUniformNorm J f := by
  unfold slabUniformNorm
  exact iSup_le fun p : I × Torus2 =>
    le_iSup (fun x : J × Torus2 => ‖f x.1 x.2‖ₑ) (⟨p.1, hIJ p.1.property⟩, p.2)

/-- Restriction to a shorter time window decreases the curvature size and
the duration-weighted norm of the original flow. -/
theorem nearYangMills_sourceNorms_comp_const_add_le
    (S : YMHSetting n 𝔤 V) {a : ℝ} (ha : 0 ≤ a) {T U : ℝ≥0} (hU : a + T ≤ (U : ℝ))
    (B : ℝ → Torus2 → OneFormVal 𝔤) :
    nearYangMillsCurvatureSize S T (fun r => B (a + r)) ≤ nearYangMillsCurvatureSize S U B ∧
      nearYangMillsFlowNorm S T (fun r => B (a + r)) ≤ nearYangMillsFlowNorm S U B := by
  have hClosed : Icc a (a + (T : ℝ)) ⊆ Icc 0 (U : ℝ) :=
    fun _ hr => ⟨ha.trans hr.1, hr.2.trans hU⟩
  have hOpen : Ioo a (a + (T : ℝ)) ⊆ Ioo 0 (U : ℝ) :=
    fun _ hr => ⟨ha.trans_lt hr.1, hr.2.trans_le hU⟩
  have hT : (T : ℝ) ≤ U := (le_add_of_nonneg_left ha).trans hU
  constructor
  · rw [nearYangMillsCurvatureSize_comp_const_add, nearYangMillsCurvatureSize]
    exact slabUniformNorm_mono hClosed _
  · rw [nearYangMillsFlowNorm_comp_const_add]
    dsimp only [nearYangMillsFlowNorm]
    have hTime : (T : ℝ≥0∞) ≤ (U : ℝ≥0∞) := ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 hT)
    have hTime₃ : ENNReal.ofReal ((T : ℝ) ^ (3 / 2 : ℝ)) ≤
        ENNReal.ofReal ((U : ℝ) ^ (3 / 2 : ℝ)) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow T.coe_nonneg hT (by norm_num))
    have hRoot : ENNReal.ofReal (Real.sqrt T) ≤ ENNReal.ofReal (Real.sqrt U) :=
      ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hT)
    exact add_le_add
      (add_le_add (mul_le_mul' hTime₃ (slabUniformNorm_mono hOpen _))
        (mul_le_mul' hTime
          (add_le_add (slabUniformNorm_mono hOpen _) (slabUniformNorm_mono hOpen _))))
      (mul_le_mul' hRoot (add_le_add (slabUniformNorm_mono hOpen _) (slabUniformNorm_mono hOpen _)))

private theorem curvatureKernelTimeZeroTrace_comp_const_add
    (S : YMHSetting n 𝔤 V) {U a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket U B q) (ha : 0 < a) (hb : 0 < b)
    (hU : a + b ≤ U) (y x : Torus2) :
    curvatureKernelTimeZeroTrace (fun s y t x => q (a + s) y (a + t) x) b y x =
      q a y (a + b) x := by
  apply curvatureKernelTimeZeroTrace_eq_of_tendsto
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let I := Icc (0 : ℝ) (b / 2)
  have hc : ContinuousOn (fun s => q (a + s) (torusProj η) (a + b) (torusProj ξ)) I :=
    hq.1.continuousOn.comp
      (((continuous_const (y := a)).add continuous_id).prodMk
        (continuous_const (y := (η, a + b, ξ)))).continuousOn (fun s hs => by
      change s ∈ Icc (0 : ℝ) (b / 2) at hs
      exact ⟨add_pos_of_pos_of_nonneg ha hs.1,
        add_lt_add_right (hs.2.trans_lt (half_lt_self hb)) a, hU⟩)
  have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[I] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT (half_pos hb)]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  simpa only [add_zero] using (hc 0 ⟨le_rfl, (half_pos hb).le⟩).tendsto.mono_left hFilter

/-- The near–Yang–Mills remainder bound on a closed window with positive
initial time. The operator is the actual kernel at that initial time. -/
theorem exists_norm_stationaryMehler_rayRemainder_le_sourceNorm_on_window
    (S : YMHSetting n 𝔤 V) {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2})
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
      ∀ {a U : ℝ} {T : ℝ≥0} (ha : 0 < a) (haT : a + T ≤ U)
        {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + T)) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q → (T : ℝ) ≤ 1 →
        ∀ {c₀ : ℝ},
          let Bₐ := fun r => B (a + r)
          let Φ := (nearYangMillsCurvatureSize S T Bₐ).toReal
          let Υ := (nearYangMillsFlowNorm S T Bₐ).toReal
          let hBₐ : IsYMFlowOn S (Icc 0 (T : ℝ)) Bₐ :=
            (hB.comp_const_add a).mono fun r hr => by
              exact ⟨le_add_of_nonneg_right hr.1, add_le_add le_rfl hr.2⟩
          (T : ℝ) * (1 + T * Φ) ^ 5 * Υ * (1 + T * Υ) ^ 5 ≤ c₀ →
          ∀ b ∈ Ioc 0 (T : ℝ), ∀ (y : Fin 2 → ℝ) (x : Torus2),
            let _ : CompleteSpace (OneFormVal 𝔤) :=
              FiniteDimensional.complete ℝ (OneFormVal 𝔤)
            let z := centredCellLift y x - y
            let X := curvature S (B a) (torusProj y) 0 1
            let D := oneFormDiagonalAction S.bracket
            let P := transportAlongRay D
              (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
              hBₐ.1.continuousOn y b z 1
            ‖χ z • (P.adjoint.comp (q a (torusProj y) (a + b) x) -
              stationaryMehlerF (S.bracket X) (S.inner_bracket_left X) b z)‖ ≤
                C * (c₀ + b ^ (10 : ℕ)) * Real.exp (C₀ * T * Φ) *
                  b ^ (-1 : ℝ) * Real.exp (-(C₀⁻¹ * planeSq z / b)) := by
  obtain ⟨C₀, C, hC₀, hC, hEstimate⟩ :=
    exists_norm_stationaryMehler_rayRemainder_le_sourceNorm S hχ hχs hχ₁
  refine ⟨C₀, C, hC₀, hC, ?_⟩
  intro a U T ha haT B hB q hq hT c₀ Bₐ Φ Υ hBₐ hSmall b hb y x _ z X D P
  have hqₐ := IsCovHeatKernelCurv.mono_horizon S S.bracket (le_sub_iff_add_le'.2 haT)
    (IsCovHeatKernelCurv.comp_const_add S S.bracket ha.le hq)
  have h := hEstimate hBₐ hqₐ hT hSmall b hb y x
  have hTrace := curvatureKernelTimeZeroTrace_comp_const_add
    S hq ha hb.1 ((add_le_add le_rfl hb.2).trans haT) (torusProj y) x
  simpa only [hTrace, Bₐ, add_zero] using h

end YangMillsGlobal.Proofs
