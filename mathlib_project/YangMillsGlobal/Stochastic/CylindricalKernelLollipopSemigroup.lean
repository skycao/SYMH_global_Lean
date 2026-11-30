/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.FluctuationMoments

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import YangMillsGlobal.Stochastic.CylindricalKernelMovingTerminalTorus
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.Stochastic.ShiftedFieldKernels
import YangMillsGlobal.Stochastic.SlabFieldChaos

/-!
# Same-noise semigroup identity for the unregularized lollipop

Internal helpers for #106, `Yang-Mills_Global.tex` L10815–10891 and L11576–11659.
For `0 < t < τ₀ < τ ≤ 2` the field `∫_0^t q(u, y; τ, x) ξ` is a.s. the propagation from `τ₀`
to `τ` of the field with terminal `τ₀`, on the same Wiener process and for every version.
General argument: `IsCylindricalWiener.ae_integral_clm_slabField_eq`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

section LollipopSemigroup

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Internal (L10841 and L11622–11641, linearity of propagation). Two a.s. operator-weight
identities give the identity for the difference of fields. -/
theorem ae_integral_clm_sub_eq [IsProbabilityMeasure P]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Torus2 → Y →L[ℝ] Y} {U₁ U₂ : Torus2 × Ω → Y} {V₁ V₂ : Ω → Y}
    (h₁ : ∀ᵐ ω ∂P, Integrable (fun z => G z (U₁ (z, ω))) ∧ ∫ z, G z (U₁ (z, ω)) = V₁ ω)
    (h₂ : ∀ᵐ ω ∂P, Integrable (fun z => G z (U₂ (z, ω))) ∧ ∫ z, G z (U₂ (z, ω)) = V₂ ω) :
    ∀ᵐ ω ∂P, Integrable (fun z => G z (U₂ (z, ω) - U₁ (z, ω))) ∧
      ∫ z, G z (U₂ (z, ω) - U₁ (z, ω)) = V₂ ω - V₁ ω := by
  filter_upwards [h₁, h₂] with ω h₁ω h₂ω
  simp only [map_sub]
  exact ⟨h₂ω.1.sub h₁ω.1, by rw [integral_sub h₂ω.1 h₁ω.1, h₁ω.2, h₂ω.2]⟩

omit [IsProbabilityMeasure P] in
/-- Internal (L10855–10860, L11597–11604: one null set for all field points). If the propagated
field and the target field are continuous in `x` for every `ω` and agree a.s. at each `x`, they
agree for all `x` on one a.s. event. -/
theorem ae_forall_integral_clm_eq_of_continuous [IsProbabilityMeasure P]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {G : Torus2 → Torus2 → Y →L[ℝ] Y} (hG : Continuous fun p : Torus2 × Torus2 => G p.1 p.2)
    {U : Torus2 × Ω → Y} (hUc : ∀ ω, Continuous fun z => U (z, ω))
    {V : Torus2 × Ω → Y} (hVc : ∀ ω, Continuous fun x => V (x, ω))
    (h : ∀ x, ∀ᵐ ω ∂P, ∫ z, G x z (U (z, ω)) = V (x, ω)) :
    ∀ᵐ ω ∂P, ∀ x, ∫ z, G x z (U (z, ω)) = V (x, ω) := by
  have hL (ω : Ω) : Continuous fun x => ∫ z, G x z (U (z, ω)) := by
    have hcont : Continuous fun p : Torus2 × Torus2 => G p.1 p.2 (U (p.2, ω)) :=
      hG.clm_apply ((hUc ω).comp continuous_snd)
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ) hcont isCompact_univ
  have hall := ae_forall_eq_of_continuous_of_forall_ae_eq (ι := Unit) (P := P)
    (fun _ x ω => ∫ z, G x z (U (z, ω))) (fun _ x ω => V (x, ω))
    (fun _ ω => hL ω) (fun _ ω => hVc ω) (fun _ x => h x)
  filter_upwards [hall] with ω hω x
  exact hω () x

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L10841 and L11622–11641, `1`-form lollipop with start `0`). For
`0 < t < τ₀ < τ ≤ 2`, let `U` be any version of `∫_0^t q(u, y; τ₀, z) ξ` and `V` the a.s. field
`∫_0^t q(u, y; τ, x) ξ`. Then a.s. `∫_z q(τ₀, z; τ, x) U(z, ω) dz = V(ω)`. The case `a = 0` of
`IsCylindricalWiener.ae_integral_isCovHeatKernelCurv_shiftField_eq`. -/
theorem IsCylindricalWiener.ae_integral_isCovHeatKernelCurv_lollipop_eq
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 2) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 B q) {t : ℝ≥0} {τ₀ τ : ℝ}
    (ht : 0 < (t : ℝ)) (htτ₀ : (t : ℝ) < τ₀) (hτ₀τ : τ₀ < τ) (hτ : τ ≤ 2)
    {U : Torus2 × Ω → OneFormVal 𝔤}
    (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ z, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => q s y τ₀ z) r t)
        (𝓝[>] 0) (𝓝 (U (z, ω))))
    (x : Torus2) {V : Ω → OneFormVal 𝔤}
    (hV : ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => q s y τ x) r t)
        (𝓝[>] 0) (𝓝 (V ω))) :
    ∀ᵐ ω ∂P, Integrable (fun z => q τ₀ z τ x (U (z, ω))) ∧
      ∫ z, q τ₀ z τ x (U (z, ω)) = V ω := by
  have hB₀ : IsYMFlowOn S (Icc 0 (0 + 2)) B := by rw [zero_add]; exact hB
  have hq₀ : IsCovHeatKernelCurv S S.bracket 2 (fun r => B (0 + r)) q := by
    have hfun : (fun r : ℝ => B (0 + r)) = B := funext fun r => congrArg B (zero_add r)
    rw [hfun]
    exact hq
  have hτ₀ : τ ≤ 0 + 2 := by rw [zero_add]; exact hτ
  have hlim₀ : ∀ z, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => q (s - 0) y (τ₀ - 0) z) r t)
        (𝓝[>] 0) (𝓝 (U (z, ω))) := by
    simpa only [sub_zero] using hlim
  have hV₀ : ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => q (s - 0) y (τ - 0) x) r t)
        (𝓝[>] 0) (𝓝 (V ω)) := by
    simpa only [sub_zero] using hV
  have h := hW.ae_integral_isCovHeatKernelCurv_shiftField_eq S (a := 0) le_rfl hB₀ hq₀
    ht htτ₀ hτ₀τ hτ₀ hU hlim₀ x hV₀
  simpa only [sub_zero] using h

/-- Internal (L10841 and L11622–11641, propagator form, start `0`). With `U` continuous in
`z` for every `ω` and `v ω` the frozen propagation along `B(τ₀ + ·)` of `U(·, ω)`, a.s.
`v ω (τ − τ₀) x = V(ω)`. The case `a = 0` of
`IsCylindricalWiener.ae_isCovHeatPropagationCurv_shiftField_eq`. -/
theorem IsCylindricalWiener.ae_isCovHeatPropagationCurv_lollipop_eq
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 2) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 B q) {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {t : ℝ≥0} {τ₀ τ : ℝ}
    (ht : 0 < (t : ℝ)) (htτ₀ : (t : ℝ) < τ₀) (hτ₀τ : τ₀ < τ) (hτ : τ ≤ 2)
    {U : Torus2 × Ω → OneFormVal 𝔤}
    (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hUc : ∀ ω, Continuous fun z => U (z, ω))
    (hlim : ∀ z, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => q s y τ₀ z) r t)
        (𝓝[>] 0) (𝓝 (U (z, ω))))
    {v : Ω → ℝ → Torus2 → OneFormVal 𝔤}
    (hv : ∀ᵐ ω ∂P, IsCovHeatPropagationCurv S S.bracket κ (2 - τ₀) (fun r => B (τ₀ + r))
      (torusContinuousTestDual ⟨fun z => U (z, ω), hUc ω⟩) (v ω))
    (x : Torus2) {V : Ω → OneFormVal 𝔤}
    (hV : ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => q s y τ x) r t)
        (𝓝[>] 0) (𝓝 (V ω))) :
    ∀ᵐ ω ∂P, v ω (τ - τ₀) x = V ω := by
  have hB₀ : IsYMFlowOn S (Icc 0 (0 + 2)) B := by rw [zero_add]; exact hB
  have hq₀ : IsCovHeatKernelCurv S S.bracket 2 (fun r => B (0 + r)) q := by
    have hfun : (fun r : ℝ => B (0 + r)) = B := funext fun r => congrArg B (zero_add r)
    rw [hfun]
    exact hq
  have hτ₀ : τ ≤ 0 + 2 := by rw [zero_add]; exact hτ
  have hlim₀ : ∀ z, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => q (s - 0) y (τ₀ - 0) z) r t)
        (𝓝[>] 0) (𝓝 (U (z, ω))) := by
    simpa only [sub_zero] using hlim
  have hV₀ : ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => q (s - 0) y (τ - 0) x) r t)
        (𝓝[>] 0) (𝓝 (V ω)) := by
    simpa only [sub_zero] using hV
  have hv₀ : ∀ᵐ ω ∂P, IsCovHeatPropagationCurv S S.bracket κ (0 + 2 - τ₀)
      (fun r => B (τ₀ + r)) (torusContinuousTestDual ⟨fun z => U (z, ω), hUc ω⟩) (v ω) := by
    simpa only [zero_add] using hv
  exact hW.ae_isCovHeatPropagationCurv_shiftField_eq S (a := 0) le_rfl hB₀ hq₀ hκ hκ₂
    ht htτ₀ hτ₀τ hτ₀ hU hUc hlim₀ (v := v) hv₀ x hV₀

section Higgs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (L10841, L10891, and L11622–11641). The Higgs
analogue of `IsCylindricalWiener.ae_integral_isCovHeatKernelCurv_shiftField_eq`: for
`a < σ < m < t ≤ a + 2`, a.s. `∫_z p(m − a, z; t − a, x) U(z, ω) dz = V(ω)`. Route:
`IsCylindricalWiener.ae_integral_clm_slabField_eq` with the `p` lemmas of W5-B. -/
theorem IsCylindricalWiener.ae_integral_isCovHeatKernel_shiftField_eq
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a (a + 2) ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act 2 (fun τ => B (a + τ)) p) {σ : ℝ≥0} {m t : ℝ}
    (haσ : a < (σ : ℝ)) (hσm : (σ : ℝ) < m) (hmt : m < t) (ht : t ≤ a + 2)
    {U : Torus2 × Ω → E} (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ z, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => p (s - a) y (m - a) z) r σ)
        (𝓝[>] a) (𝓝 (U (z, ω))))
    (x : Torus2) {V : Ω → E}
    (hV : ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => p (s - a) y (t - a) x) r σ)
        (𝓝[>] a) (𝓝 (V ω))) :
    ∀ᵐ ω ∂P, Integrable (fun z => p (m - a) z (t - a) x (U (z, ω))) ∧
      ∫ z, p (m - a) z (t - a) x (U (z, ω)) = V ω := by
  have hm := hmt.le.trans ht
  have hσt := hσm.trans hmt
  have hG : Continuous fun z => p (m - a) z (t - a) x := by
    let r : Ioo (0 : ℝ) (t - a) :=
      ⟨m - a, sub_pos.mpr (haσ.trans hσm), sub_lt_sub_right hmt a⟩
    have hc := continuous_fundamentalSol_terminal_slice hp (show t - a ≤ 2 by linarith)
    exact hc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const) :
      Continuous (fun z : Torus2 => (r, z, x)))
  obtain ⟨C, -, hC⟩ := exists_norm_isCovHeatKernel_shift_le act hskew hBs hp hσm hm
  exact hW.ae_integral_clm_slabField_eq ha haσ
    (kernelSmoothOnTailsFrom_isCovHeatKernel_shift act hp hσm hm) hC
    (continuous_isCovHeatKernel_shift_target act hp hσm hm) hU hlim hG
    (kernelSmoothOnTailsFrom_isCovHeatKernel_shift act hp hσt ht x)
    (fun s hs y =>
      isCovHeatKernel_shift_eq_integral_comp act hskew hBs hp hmt ht s
        ⟨hs.1, hs.2.trans_lt hσm⟩ y x)
    hV

/-- Internal (L10841, L10891, and L11622–11641, Higgs lollipop with start `0`). For
`0 < t < τ₀ < τ ≤ 2`, a.s.
`∫_z p(τ₀, z; τ, x) U(z, ω) dz = V(ω)`. The case `a = 0` of the previous lemma. Source
instantiation: `act = (ContinuousLinearMap.coeLM ℝ).comp S.ρStar` ,
`hskew = S.inner_rhoStar_left` . -/
theorem IsCylindricalWiener.ae_integral_isCovHeatKernel_lollipop_eq
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 2 ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act 2 B p)
    {t : ℝ≥0} {τ₀ τ : ℝ}
    (ht : 0 < (t : ℝ)) (htτ₀ : (t : ℝ) < τ₀) (hτ₀τ : τ₀ < τ) (hτ : τ ≤ 2)
    {U : Torus2 × Ω → E} (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ z, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => p s y τ₀ z) r t)
        (𝓝[>] 0) (𝓝 (U (z, ω))))
    (x : Torus2) {V : Ω → E}
    (hV : ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => p s y τ x) r t)
        (𝓝[>] 0) (𝓝 (V ω))) :
    ∀ᵐ ω ∂P, Integrable (fun z => p τ₀ z τ x (U (z, ω))) ∧
      ∫ z, p τ₀ z τ x (U (z, ω)) = V ω := by
  have hBs₀ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 (0 + 2) ×ˢ univ) := by
    rw [zero_add]; exact hBs
  have hp₀ : IsCovHeatKernel act 2 (fun r => B (0 + r)) p := by
    have hfun : (fun r : ℝ => B (0 + r)) = B := funext fun r => congrArg B (zero_add r)
    rw [hfun]
    exact hp
  have hτ₀ : τ ≤ 0 + 2 := by rw [zero_add]; exact hτ
  have hlim₀ : ∀ z, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => p (s - 0) y (τ₀ - 0) z) r t)
        (𝓝[>] 0) (𝓝 (U (z, ω))) := by
    simpa only [sub_zero] using hlim
  have hV₀ : ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => p (s - 0) y (τ - 0) x) r t)
        (𝓝[>] 0) (𝓝 (V ω)) := by
    simpa only [sub_zero] using hV
  have h := hW.ae_integral_isCovHeatKernel_shiftField_eq act hskew (a := 0) le_rfl hBs₀ hp₀
    ht htτ₀ hτ₀τ hτ₀ hU hlim₀ x hV₀
  simpa only [sub_zero] using h

end Higgs

end LollipopSemigroup

end YangMillsGlobal

end
