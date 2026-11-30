/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Heat.RoughPropagation
public import YangMillsGlobal.Stochastic.FluctuationGradientBounds
public import YangMillsGlobal.Stochastic.ShiftedLinearField

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.ContinuousMap.Compact
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Stochastic.ShiftedFieldKernels
import YangMillsGlobal.Stochastic.SlabFieldChaos
import YangMillsGlobal.Stochastic.SlabFieldSecondChaos
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Fluctuation moments of the shifted linear fields

Internal helpers for #107, the `L^p(Ω)` moment forms of §10.3 (L13136–13261), no jump, Q4 slab.

Internal helpers with stand-ins: `Gr_t(c F_B)` is
`Real.exp (c ‖[·,·]‖ ∫_a^t sup_z |F_B(r, z)| dr)` and `𝓕_{[σ,t],1}` is
`weightedCurvatureGradient01L1 S S.bracket B σ t`. The field is the a.s. pathwise limit `r ↓ a`
of the frozen `∫_r^σ` of the direct kernel (Q1); each statement holds for every version `U`
(W5 decision). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

section FluctuationMoments

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Existence

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Internal (L12450–12459, Q1, Q4; the field `Z = e^{(t−σ)Δ} Ψ(σ)` at every `x` has a jointly
measurable version). `IsCylindricalWiener.exists_stronglyMeasurable_slabField` with
`kernelSmoothOnTailsFrom_isCovHeatKernelCurv_shift`, `exists_norm_isCovHeatKernelCurv_shift_le`
and `continuous_isCovHeatKernelCurv_shift_target`. -/
theorem IsCylindricalWiener.exists_stronglyMeasurable_isCovHeatKernelCurv_shiftField
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (haσ : a < (σ : ℝ)) (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) :
    ∃ U : Torus2 × Ω → OneFormVal 𝔤, StronglyMeasurable U ∧ ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => q (s - a) y (t - a) x) r σ)
        (𝓝[>] a) (𝓝 (U (x, ω))) := by
  obtain ⟨C, -, hC⟩ := exists_norm_isCovHeatKernelCurv_shift_le S hB hq hσt ht
  exact hW.exists_stronglyMeasurable_slabField ha haσ
    (kernelSmoothOnTailsFrom_isCovHeatKernelCurv_shift S hq hσt ht) hC
    (continuous_isCovHeatKernelCurv_shift_target S hq hσt ht)

/-- Internal (L13227–13236, Q1, Q4; the field `∇^k_{B(t)} Z` has a jointly measurable version).
As the previous lemma with the `∇^k q` lemmas of W5-B. -/
theorem IsCylindricalWiener.exists_stronglyMeasurable_terminalGradient_shiftField
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (haσ : a < (σ : ℝ)) (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) (k : Fin 2) :
    ∃ U : Torus2 × Ω → OneFormVal 𝔤, StronglyMeasurable U ∧ ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y =>
          curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q k (s - a) y (t - a) x) r σ)
        (𝓝[>] a) (𝓝 (U (x, ω))) := by
  obtain ⟨C, -, hC⟩ := exists_norm_terminalGradientKernel_shift_le S hB hq hσt ht k
  exact hW.exists_stronglyMeasurable_slabField ha haσ
    (kernelSmoothOnTailsFrom_terminalGradientKernel_shift S hq hσt ht k) hC
    (continuous_terminalGradientKernel_shift_target S hB hq hσt ht k)

/-- Internal (L12471–12479, Q1, Q4, Q5f; the curl/div field of `Z` has a jointly measurable
version). A family `K_x` of direct curl/div kernels (`A = B(t)`) exists by
`exists_curlDivKernel_isCovHeatKernelCurv_shift` (choice in `x`); the field version by
`IsCylindricalWiener.exists_stronglyMeasurable_slabField` with
`kernelSmoothOnTailsFrom_curlDivKernel_shift`, `exists_norm_curlDivKernel_shift_le_uniform` and
`continuous_curlDivKernel_shift_target`. -/
theorem IsCylindricalWiener.exists_stronglyMeasurable_curlDiv_shiftField
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (haσ : a < (σ : ℝ)) (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2)
    {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ x, ∀ s ∈ Ioo a t, ∀ y v,
      K x s y v 0 = covariantCurl S (B t) (fun x' => q (s - a) y (t - a) x' v) x ∧
      K x s y v 1 = -covCodiff S.bracket (B t) (fun x' => q (s - a) y (t - a) x' v) x) :
    ∃ U : Torus2 × Ω → OneFormVal 𝔤, StronglyMeasurable U ∧ ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K x) r σ) (𝓝[>] a) (𝓝 (U (x, ω))) := by
  obtain ⟨C, -, hC⟩ := exists_norm_curlDivKernel_shift_le_uniform S hB hq hσt ht hK
  exact hW.exists_stronglyMeasurable_slabField ha haσ
    (fun x => kernelSmoothOnTailsFrom_curlDivKernel_shift S hq hσt ht (B t) x (hK x)) hC
    (continuous_curlDivKernel_shift_target S hB hq hσt ht hK)

/-- Internal (L13159–13165, Q1, Q4; the Higgs field `e^{(t−σ)Δ} Φ_lin(σ)` has a jointly
measurable version). As above with the `p` lemmas of W5-B. Source instantiation:
`act = (ContinuousLinearMap.coeLM ℝ).comp S.ρStar`, `hskew = S.inner_rhoStar_left`. -/
theorem IsCylindricalWiener.exists_stronglyMeasurable_isCovHeatKernel_shiftField
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a (a + 2) ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act 2 (fun τ => B (a + τ)) p) {σ : ℝ≥0} {t : ℝ}
    (haσ : a < (σ : ℝ)) (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) :
    ∃ U : Torus2 × Ω → E, StronglyMeasurable U ∧ ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => p (s - a) y (t - a) x) r σ)
        (𝓝[>] a) (𝓝 (U (x, ω))) := by
  obtain ⟨C, -, hC⟩ := exists_norm_isCovHeatKernel_shift_le act hskew hBs hp hσt ht
  exact hW.exists_stronglyMeasurable_slabField ha haσ
    (kernelSmoothOnTailsFrom_isCovHeatKernel_shift act hp hσt ht) hC
    (continuous_isCovHeatKernel_shift_target act hp hσt ht)

end Existence

private theorem integral_comp_sub_fst_fluctuation_slab (a b : ℝ) (f : ℝ × Torus2 → ℝ) :
    (∫ z in Prod.fst ⁻¹' Ioc a b, f (z.1 - a, z.2)) =
      ∫ z in Prod.fst ⁻¹' Ioc 0 (b - a), f z :=
  (measurePreserving_sub_fst_restrict_slab a b).integral_comp
    ((Homeomorph.subRight a).prodCongr (Homeomorph.refl Torus2)).measurableEmbedding f

private theorem integral_comp_sub_fst_fluctuation_slab_prod (a b : ℝ)
    (f : (ℝ × Torus2) × (ℝ × Torus2) → ℝ) :
    (∫ z in (Prod.fst ⁻¹' Ioc a b) ×ˢ (Prod.fst ⁻¹' Ioc a b),
      f ((z.1.1 - a, z.1.2), (z.2.1 - a, z.2.2))) =
      ∫ z in (Prod.fst ⁻¹' Ioc 0 (b - a)) ×ˢ (Prod.fst ⁻¹' Ioc 0 (b - a)), f z := by
  have hshift := ((Homeomorph.subRight a).prodCongr (Homeomorph.refl Torus2)).measurableEmbedding
  exact (measurePreserving_sub_fst_restrict_slab_prod a b).integral_comp
    (hshift.prodMap hshift) f

private theorem integral_shifted_fluctuation_exponent (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (a t : ℝ) :
    (∫ r in 0..(t - a), ⨆ z : Torus2, ‖curvature S (B (a + r)) z 0 1‖) =
      ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖ := by
  have h := intervalIntegral.integral_comp_add_left
    (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) (a := 0) (b := t - a) a
  simpa only [add_zero, show a + (t - a) = t by ring] using h

private theorem fluctuation_terminalGradient_column (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {a s t : ℝ} {y : Torus2} (hQ : ContDiff ℝ 1 (q (s - a) y (t - a) ∘ torusProj))
    (k l : Fin 2) (x : Torus2) (v : OneFormVal 𝔤) :
    curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q k (s - a) y (t - a) x v l =
      covD S.bracket (B t) k (fun z => q (s - a) y (t - a) z v l) x := by
  let Q := q (s - a) y (t - a)
  let L := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) l).comp
    (ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) v)
  have hconnection :
      oneFormKernelConnection S.bracket (B t) k x (Q x v) l =
        S.bracket (B t x k) (Q x v l) := by
    classical
    change ∑ j : Fin 2, S.bracket (if j = l then B t x k else 0) (Q x v j) = _
    rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  unfold curvatureTerminalGradientKernel covDTerminalKernel covD
  simp only [show a + (t - a) = t by ring, add_apply,
    ContinuousLinearMap.comp_apply, PiLp.add_apply]
  change (torusPartial k Q x) v l + oneFormKernelConnection S.bracket (B t) k x (Q x v) l = _
  exact congrArg₂ (· + ·) (torusPartial_clm_comp L hQ k x).symm hconnection

private theorem fluctuation_integral_inner_covD_eq_neg
    (S : YMHSetting n 𝔤 V) {A G Q : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hG : ContDiff ℝ 1 (G ∘ torusProj))
    (hQ : ContDiff ℝ 1 (Q ∘ torusProj)) (k : Fin 2) :
    (∫ x, inner ℝ (G x)
        (WithLp.toLp 2 (fun l => covD S.bracket A k (fun y => Q y l) x) : OneFormVal 𝔤)) =
      -∫ x, inner ℝ
        (WithLp.toLp 2 (fun l => covD S.bracket A k (fun y => G y l) x) : OneFormVal 𝔤)
        (Q x) := by
  have component {f : Torus2 → OneFormVal 𝔤} (hf : ContDiff ℝ 1 (f ∘ torusProj))
      (l : Fin 2) : ContDiff ℝ 1 ((fun y => f y l) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) l).contDiff.comp hf
  simp only [PiLp.inner_apply]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_inner_covD_eq_neg S hA (component hG l) (component hQ l) k, neg_neg]
  · intro l _
    exact ((continuous_covD_bracket S hA (component hG l) k).inner
      (continuous_of_continuous_comp_torusProj (component hQ l).continuous))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  · intro l _
    exact ((continuous_of_continuous_comp_torusProj (component hG l).continuous).inner
      (continuous_covD_bracket S hA (component hQ l) k))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)

section FirstChaos

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Internal (L13136–13157, `le:cross_term_expansion`, no jump, Q4 slab). Let `U` be any version
of the field `∇^k_{B(t)} Z(t, ·)` (kernel `∇^k 𝔮_B(·, ·; t, x)`) and `G` a `C¹` one-form (in the
source `G = F_B(t)` in one slot; the curl pairing of L13973 is a sum of two such). For `p ≥ 2`,
`‖∫_x ⟨G, U(x, ·)⟩‖_{L^p} ≤ √(p + 2) Gr_{[a,t]}(2‖[·,·]‖F_B) (σ − a)^{1/2} ‖∇^k_{B(t)} G‖_{L²}`
(with `√(p + 2) ≤ √2 p^{1/2}` this is the printed bound; `‖∇^k G‖ ≤ ‖∇_B G‖`). Route:
`IsCylindricalWiener.eLpNorm_integral_inner_slabField_le` with W5-B; integration by parts per
component (`integral_inner_covD_eq_neg`, with the column form of `∇^k 𝔮 e_i` from
`Proofs.covDTerminalKernel_apply`), `∫_x ⟨G, ∇^k 𝔮 e_i⟩ = −∫_x ⟨∇^k G, 𝔮 e_i⟩`; the slab
translation `measurePreserving_sub_fst_restrict_slab`; and
`setIntegral_sum_sq_integral_inner_isCovHeatKernelCurv_le` for `B(a + ·)` on `[0, 2]`, window
`(0, σ − a]`, `ψ = ∇^k G` (exponent by `intervalIntegral.integral_comp_add_left`). -/
theorem IsCylindricalWiener.eLpNorm_integral_inner_terminalGradient_shiftField_le
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (haσ : a < (σ : ℝ)) (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) (k : Fin 2)
    {U : Torus2 × Ω → OneFormVal 𝔤}
    (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y =>
          curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q k (s - a) y (t - a) x) r σ)
        (𝓝[>] a) (𝓝 (U (x, ω))))
    {G : Torus2 → OneFormVal 𝔤} (hG : ContDiff ℝ 1 (G ∘ torusProj)) {p : ℝ} (hp : 2 ≤ p) :
    MemLp (fun ω => ∫ x, inner ℝ (G x) (U (x, ω))) (ENNReal.ofReal p) P ∧
      eLpNorm (fun ω => ∫ x, inner ℝ (G x) (U (x, ω))) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Real.sqrt (p + 2) *
          Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
            ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) *
          Real.sqrt ((σ : ℝ) - a) *
          Real.sqrt (∫ x, ∑ l : Fin 2, ‖covD S.bracket (B t) k (fun y => G y l) x‖ ^ 2)) := by
  let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
  let K x s y :=
    curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q k (s - a) y (t - a) x
  let ψ (x : Torus2) : OneFormVal 𝔤 :=
    WithLp.toLp 2 (fun l => covD S.bracket (B t) k (fun y => G y l) x)
  have hAt : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 (show t ∈ Icc a (a + 2) from
      ⟨(haσ.trans hσt).le, ht⟩)).of_le (by simp)
  have hψc : Continuous ψ := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
    apply continuous_pi
    intro l
    exact continuous_covD_bracket S hAt
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) l).contDiff.comp hG) k
  have hψ : MemLp ψ 2 := hψc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hGc := continuous_of_continuous_comp_torusProj hG.continuous
  have hGLp : MemLp G 2 := hGc.memLp_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨C, -, hC⟩ := exists_norm_terminalGradientKernel_shift_le S hB hq hσt ht k
  obtain ⟨hMem, hMoment⟩ := hW.eLpNorm_integral_inner_slabField_le (K := K) ha haσ
    (kernelSmoothOnTailsFrom_terminalGradientKernel_shift S hq hσt ht k) hC
    (continuous_terminalGradientKernel_shift_target S hB hq hσt ht k) hU hlim hGLp e hp
  refine ⟨hMem, hMoment.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hPair (s : ℝ) (hs : s ∈ Ioc a (σ : ℝ)) (y : Torus2) (v : OneFormVal 𝔤) :
      (∫ x, inner ℝ (G x) (K x s y v)) =
        -∫ x, inner ℝ (ψ x) (q (s - a) y (t - a) x v) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    have hQ : ContDiff ℝ 1 (q (s - a) (torusProj η) (t - a) ∘ torusProj) :=
      (hq.1.of_le (by simp)).comp_contDiff
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
        (fun _ => ⟨sub_pos.mpr hs.1, sub_lt_sub_right (hs.2.trans_lt hσt) a, by linarith⟩)
    have hQv : ContDiff ℝ 1 ((fun x => q (s - a) (torusProj η) (t - a) x v) ∘ torusProj) := by
      change ContDiff ℝ 1 (⇑(ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) v) ∘
        (q (s - a) (torusProj η) (t - a) ∘ torusProj))
      exact (ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) v).contDiff.comp hQ
    refine (integral_congr_ae (ae_of_all _ fun x => congrArg (inner ℝ (G x)) ?_)).trans
      (fluctuation_integral_inner_covD_eq_neg S hAt hG hQv k)
    apply PiLp.ext
    intro l
    exact fluctuation_terminalGradient_column S (B := B) hQ k l x v
  let f (z : ℝ × Torus2) :=
    ∑ i, (∫ x, inner ℝ (ψ x) (q z.1 z.2 (t - a) x (e i))) ^ 2
  have hTranslate :
      (∫ z in Prod.fst ⁻¹' Ioc a (σ : ℝ),
        ∑ i, (∫ x, inner ℝ (G x) (K x z.1 z.2 (e i))) ^ 2) =
        ∫ z in Prod.fst ⁻¹' Ioc 0 ((σ : ℝ) - a), f z := by
    refine (setIntegral_congr_fun (measurableSet_Ioc.preimage measurable_fst) ?_).trans
      (integral_comp_sub_fst_fluctuation_slab a σ f)
    intro z hz
    dsimp only [f]
    simp only [hPair z.1 hz z.2, neg_sq]
  have hShift := (exists_isCovHeatKernelCurv_comp_const_add S (by norm_num) hB).1
  have hKernel := (setIntegral_sum_sq_integral_inner_isCovHeatKernelCurv_le S hShift hq
    (a := 0) le_rfl (sub_nonneg.mpr haσ.le) (sub_lt_sub_right hσt a)
    (by linarith : t - a ≤ 2) hψ e).2
  let J := ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  have hExp : Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ * J) =
      (Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * J)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  change (∫ z in Prod.fst ⁻¹' Ioc 0 ((σ : ℝ) - a), f z) ≤ _ at hKernel
  rw [sub_zero, integral_shifted_fluctuation_exponent S B a t, hExp] at hKernel
  rw [hTranslate]
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hKernel) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ Real.exp
    (2 * ‖S.bracket.toContinuousBilinearMap‖ * J) ^ 2 * ((σ : ℝ) - a)),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  simp only [ψ, PiLp.norm_sq_eq_of_L2, J, mul_assoc]

/-- Internal (L13159–13182, `le:phi_cross_term_estimate`, no jump, Q4 slab). Let `U` be any
version of the Higgs field `e^{(t−σ)Δ} Φ_lin(σ)` (kernel `𝔭_B(·, ·; t, x)` of a skew action, in
the source `act = (ContinuousLinearMap.coeLM ℝ).comp S.ρStar` with `hskew = S.inner_rhoStar_left`;
background smooth on `[a, a + 2] × 𝕋²`) and `Φ` continuous (in the source
`Φ = e^{(t−σ)Δ} φ̃(σ)`). The moment exponent is `r` (`p` names the kernel). For `r ≥ 2`,
`‖∫_x |Φ|² ⟨Φ, U(x, ·)⟩‖_{L^r} ≤ √(r + 2) (σ − a)^{1/2} ‖Φ‖³_{L⁶}`. Route:
`IsCylindricalWiener.eLpNorm_integral_inner_slabField_le` with `G = |Φ|² Φ` (`inner_smul_left`),
the Higgs lemmas of W5-B, `measurePreserving_sub_fst_restrict_slab` and
`setIntegral_sum_sq_integral_inner_norm_sq_smul_isCovHeatKernel_le` (window `(0, σ − a]`). -/
theorem IsCylindricalWiener.eLpNorm_integral_norm_sq_mul_inner_isCovHeatKernel_shiftField_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a (a + 2) ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act 2 (fun τ => B (a + τ)) p) {σ : ℝ≥0} {t : ℝ}
    (haσ : a < (σ : ℝ)) (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2)
    {U : Torus2 × Ω → E} (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => p (s - a) y (t - a) x) r σ)
        (𝓝[>] a) (𝓝 (U (x, ω))))
    {Φ : Torus2 → E} (hΦ : Continuous Φ) {r : ℝ} (hr : 2 ≤ r) :
    MemLp (fun ω => ∫ x, ‖Φ x‖ ^ 2 * inner ℝ (Φ x) (U (x, ω))) (ENNReal.ofReal r) P ∧
      eLpNorm (fun ω => ∫ x, ‖Φ x‖ ^ 2 * inner ℝ (Φ x) (U (x, ω))) (ENNReal.ofReal r) P ≤
        ENNReal.ofReal (Real.sqrt (r + 2) * Real.sqrt ((σ : ℝ) - a) *
          Real.sqrt (∫ x, ‖Φ x‖ ^ 6)) := by
  let e := stdOrthonormalBasis ℝ E
  let G (x : Torus2) := ‖Φ x‖ ^ 2 • Φ x
  have hG : MemLp G 2 := ((hΦ.norm.pow 2).smul hΦ).memLp_of_hasCompactSupport
    (.of_compactSpace _)
  obtain ⟨C, -, hC⟩ := exists_norm_isCovHeatKernel_shift_le act hskew hBs hp hσt ht
  have hMoment := hW.eLpNorm_integral_inner_slabField_le ha haσ
    (kernelSmoothOnTailsFrom_isCovHeatKernel_shift act hp hσt ht) hC
    (continuous_isCovHeatKernel_shift_target act hp hσt ht) hU hlim hG e hr
  have hInner (x : Torus2) (v : E) : inner ℝ (G x) v = ‖Φ x‖ ^ 2 * inner ℝ (Φ x) v := by
    simp only [G, real_inner_smul_left]
  refine ⟨by simpa only [hInner] using hMoment.1, ?_⟩
  refine (by simpa only [hInner] using hMoment.2 :
    _ ≤ ENNReal.ofReal (Real.sqrt (r + 2) * Real.sqrt
      (∫ z in Prod.fst ⁻¹' Ioc a (σ : ℝ),
        ∑ i, (∫ x, inner ℝ (G x) (p (z.1 - a) z.2 (t - a) x (e i))) ^ 2))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hSlice (u : ℝ) (hu : u ∈ Ioo 0 (t - a)) : ContDiff ℝ 1 (B (a + u) ∘ torusProj) :=
    (contDiff_torusLift_slice hBs (show a + u ∈ Icc a (a + 2) from
      ⟨by linarith [hu.1], by linarith [hu.2]⟩)).of_le (by simp)
  have hKernel :=
    (setIntegral_sum_sq_integral_inner_norm_sq_smul_isCovHeatKernel_le act hskew hp (a := 0)
      le_rfl (sub_nonneg.mpr haσ.le) (sub_lt_sub_right hσt a)
      (by linarith : t - a ≤ 2) hSlice hΦ e).2
  rw [sub_zero] at hKernel
  rw [integral_comp_sub_fst_fluctuation_slab a σ
    (fun z => ∑ i, (∫ x, inner ℝ (G x) (p z.1 z.2 (t - a) x (e i))) ^ 2)]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hKernel) (Real.sqrt_nonneg _)).trans_eq
    (by rw [Real.sqrt_mul (sub_nonneg.mpr haσ.le), mul_assoc])

end FirstChaos

private theorem fluctuation_bilinear_slab_moment
    {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ → TestDual Y} (hW : IsCylindricalWiener 𝓕 P W)
    {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ} {σ : ℝ≥0}
    (ha : 0 ≤ a) (haσ : a < (σ : ℝ))
    (hsmooth : ∀ x, KernelSmoothOnTailsFrom (K x) a σ) {C₀ : ℝ}
    (hbound : ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K x s y‖ ≤ C₀)
    (hcont : ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun x => K x s y)
    {U : Torus2 × Ω → Y} (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K x) r σ) (𝓝[>] a) (𝓝 (U (x, ω))))
    {β : Torus2 → Y →L[ℝ] Y →L[ℝ] ℝ} (hβ : AEStronglyMeasurable β) {M : ℝ}
    (hβM : ∀ x, ‖β x‖ ≤ M) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Y)
    {p C A : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hkernel :
      (∫ z in (Prod.fst ⁻¹' Ioc a (σ : ℝ)) ×ˢ (Prod.fst ⁻¹' Ioc a (σ : ℝ)),
        ∑ i, ∑ j, (∫ x, β x (K x z.1.1 z.1.2 (e i)) (K x z.2.1 z.2.2 (e j))) ^ 2) ≤
        C * A ^ 2) :
    Integrable (fun ω => ∫ x, β x (U (x, ω)) (U (x, ω))) P ∧
      MemLp (fun ω => (∫ x, β x (U (x, ω)) (U (x, ω))) -
        ∫ ω', (∫ x, β x (U (x, ω')) (U (x, ω'))) ∂P) (ENNReal.ofReal p) P ∧
      eLpNorm (fun ω => (∫ x, β x (U (x, ω)) (U (x, ω))) -
        ∫ ω', (∫ x, β x (U (x, ω')) (U (x, ω'))) ∂P) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (24 * Real.sqrt (2 * C) * p * A) := by
  obtain ⟨_, hInt, _, Z, hZ, hEq, hZsq⟩ :=
    hW.exists_mem_secondChaos_integral_bilinear_slabField ha haσ hsmooth hsmooth
      hbound hbound hcont hcont hU hU hlim hlim hβ hβM e
  have hZnorm : ‖Z‖ ≤ Real.sqrt (2 * C) * A := by
    calc
      _ ≤ Real.sqrt (2 * (C * A ^ 2)) :=
        Real.le_sqrt_of_sq_le (hZsq.trans (mul_le_mul_of_nonneg_left hkernel (by norm_num)))
      _ = _ := by
        rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hA]
  have hNorm := (hW.eLpNorm_le_of_mem_secondChaos hZ hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hZnorm (show 0 ≤ 24 * p by positivity)))
  rw [← eLpNorm_congr_ae hEq] at hNorm
  rw [show 24 * p * (Real.sqrt (2 * C) * A) = 24 * Real.sqrt (2 * C) * p * A by ring] at hNorm
  exact ⟨hInt, memLp_iff.2 (hNorm.trans_lt ENNReal.ofReal_lt_top), hNorm⟩

private theorem fluctuation_gradient_kernel_rescale {C D J H w d : ℝ}
    (hw : 0 ≤ w)
    (h : D ≤ C * Real.exp (2 * J) * H ^ 4 * w / d ^ 2) :
    D ≤ C * (Real.exp J * H ^ 2 * Real.sqrt w / d) ^ 2 := by
  refine h.trans_eq ?_
  have he : Real.exp (2 * J) = (Real.exp J) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he, div_pow, mul_pow, mul_pow, Real.sq_sqrt hw]
  ring

/-- Internal (L13185–13224, `le:decay_mechanism_fluctuations`, no jump, Q4 slab). Let `U` be any
version of the field `Z = e^{(t−σ)Δ} Ψ(σ)` (kernel `𝔮_B(·, ·; t, x)`) and `F : 𝕋² → 𝔤`
measurable with `|F| ≤ M`. With `X = ⟨F, [Z¹, Z²]⟩_{L²} = ∫_x ⟨F, [U(x)₀, U(x)₁]⟩`, `X` is
integrable and for `p ≥ 2` its Wick product `X − E X` satisfies
`‖X − E X‖_{L^p} ≤ C p ‖[·,·]‖ M Gr_{[a,t]}(4‖[·,·]‖F_B) (σ − a)^{1/2}`, with `C` uniform in
everything (depending on `𝔤` through `dim`). Route:
`IsCylindricalWiener.eLpNorm_sub_integral_bilinear_slabField_le` with `K₁ = K₂ = 𝔮`,
`β_x(u, w) = ⟨F(x), [u₀, w₁]⟩`, W5-B, `measurePreserving_sub_fst_restrict_slab_prod`, and
`exists_setIntegral_sum_sq_integral_inner_bracket_isCovHeatKernelCurv_le` for `B(a + ·)`
(`e = stdOrthonormalBasis`, so `|ι| = dim 𝔤²`). -/
theorem exists_eLpNorm_wick_integral_inner_bracket_shiftField_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} {a : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {σ : ℝ≥0} {t M p : ℝ}
      {F : Torus2 → 𝔤} {U : Torus2 × Ω → OneFormVal 𝔤},
      IsCylindricalWiener 𝓕 P W → 0 ≤ a → IsYMFlowOn S (Icc a (a + 2)) B →
      IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q →
      a < (σ : ℝ) → (σ : ℝ) < t → t ≤ a + 2 →
      AEStronglyMeasurable F → (∀ x, ‖F x‖ ≤ M) →
      AEStronglyMeasurable U ((volume : Measure Torus2).prod P) →
      (∀ x, ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral (W ω) (fun s y => q (s - a) y (t - a) x) r σ)
          (𝓝[>] a) (𝓝 (U (x, ω)))) →
      2 ≤ p →
      Integrable (fun ω => ∫ x, inner ℝ (F x) (S.bracket (U (x, ω) 0) (U (x, ω) 1))) P ∧
        MemLp (fun ω => (∫ x, inner ℝ (F x) (S.bracket (U (x, ω) 0) (U (x, ω) 1))) -
            ∫ ω', (∫ x, inner ℝ (F x) (S.bracket (U (x, ω') 0) (U (x, ω') 1))) ∂P)
          (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => (∫ x, inner ℝ (F x) (S.bracket (U (x, ω) 0) (U (x, ω) 1))) -
            ∫ ω', (∫ x, inner ℝ (F x) (S.bracket (U (x, ω') 0) (U (x, ω') 1))) ∂P)
          (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * p * ‖S.bracket.toContinuousBilinearMap‖ * M *
            Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) *
            Real.sqrt ((σ : ℝ) - a)) := by
  obtain ⟨C, hC, hdet⟩ :=
    exists_setIntegral_sum_sq_integral_inner_bracket_isCovHeatKernelCurv_le
      (n := n) (𝔤 := 𝔤) (V := V)
  let N : ℝ := (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨24 * Real.sqrt (2 * (C * N ^ 2)), by positivity, ?_⟩
  intro S Ω mΩ 𝓕 P _ W a B q σ t M p F U hW ha hB hq haσ hσt ht hF hFM hU hlim hp
  let E := OneFormVal 𝔤
  let e := stdOrthonormalBasis ℝ E
  let K (x : Torus2) (s : ℝ) (y : Torus2) := q (s - a) y (t - a) x
  let b := S.bracket.toContinuousBilinearMap
  let br : E →L[ℝ] E →L[ℝ] 𝔤 :=
    b.bilinearComp (PiLp.proj 2 _ 0) (PiLp.proj 2 _ 1)
  let β (x : Torus2) : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E 𝔤 ℝ (innerSL ℝ (F x))).comp br
  have hβeval (x : Torus2) (u v : E) :
      β x u v = inner ℝ (F x) (S.bracket (u 0) (v 1)) := rfl
  have hbcont : Continuous (fun v : 𝔤 => ContinuousLinearMap.compL ℝ E 𝔤 ℝ (innerSL ℝ v)) :=
    (ContinuousLinearMap.compL ℝ E 𝔤 ℝ).continuous.comp (innerSL ℝ).continuous
  have hβ : AEStronglyMeasurable β := (hbcont.clm_comp_const br).comp_aestronglyMeasurable hF
  have hM : 0 ≤ M := (norm_nonneg _).trans (hFM 0)
  have hβM (x : Torus2) := (β x).opNorm_le_bound₂ (show 0 ≤ ‖b‖ * M by positivity)
    fun u v => by
      rw [hβeval]
      calc
        _ ≤ ‖F x‖ * ‖S.bracket (u 0) (v 1)‖ := norm_inner_le_norm _ _
        _ ≤ M * (‖b‖ * ‖u‖ * ‖v‖) := mul_le_mul (hFM x)
          (b.le_of_opNorm₂_le_of_le le_rfl (PiLp.norm_apply_le u 0) (PiLp.norm_apply_le v 1))
          (norm_nonneg _) hM
        _ = _ := by ring
  let J := ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let A := ‖b‖ * M * Real.exp (4 * ‖b‖ * J) * Real.sqrt ((σ : ℝ) - a)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hShift := (exists_isCovHeatKernelCurv_comp_const_add S (by norm_num) hB).1
  have hdet' := (hdet S (a := 0) e hShift hq le_rfl (sub_nonneg.mpr haσ.le)
    (sub_lt_sub_right hσt a) (by linarith : t - a ≤ 2)
    (by simpa only [sub_zero] using (show t - a ≤ 2 by linarith)) hF hFM).2
  rw [sub_zero, integral_shifted_fluctuation_exponent S B a t, Fintype.card_fin] at hdet'
  have hDim : (Module.finrank ℝ E : ℝ) ≤ N := by dsimp [N, E]; linarith
  have hExp : Real.exp (8 * ‖b‖ * J) = (Real.exp (4 * ‖b‖ * J)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  obtain ⟨C₀, -, hbound⟩ := exists_norm_isCovHeatKernelCurv_shift_le S hB hq hσt ht
  have hMoment := fluctuation_bilinear_slab_moment (K := K) hW ha haσ
    (kernelSmoothOnTailsFrom_isCovHeatKernelCurv_shift S hq hσt ht) hbound
    (continuous_isCovHeatKernelCurv_shift_target S hq hσt ht) hU hlim hβ hβM e
    (one_le_two.trans hp) (show 0 ≤ C * N ^ 2 by positivity) hA (by
      simp only [K, hβeval]
      rw [integral_comp_sub_fst_fluctuation_slab_prod a σ (fun z => ∑ i, ∑ j,
        (∫ x, inner ℝ (F x) (S.bracket ((q z.1.1 z.1.2 (t - a) x (e i)) 0)
          ((q z.2.1 z.2.2 (t - a) x (e j)) 1))) ^ 2)]
      refine hdet'.trans ?_
      change C * (Module.finrank ℝ E : ℝ) ^ 2 * ‖b‖ ^ 2 * M ^ 2 *
        Real.exp (8 * ‖b‖ * J) * ((σ : ℝ) - a) ≤ _
      rw [hExp]
      calc
        _ ≤ C * N ^ 2 * ‖b‖ ^ 2 * M ^ 2 *
            (Real.exp (4 * ‖b‖ * J)) ^ 2 * ((σ : ℝ) - a) := by gcongr
        _ = _ := by dsimp only [A]; rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr haσ.le)]; ring)
  simpa only [hβeval, A, b, J, mul_assoc] using hMoment

/-- Internal (L13227–13261, `le:curl_square_fluctuations`, no jump, Q4 slab). Let `U` be any
version of the field `∇^k_{B(t)} Z(t, ·)` (kernel `∇^k 𝔮_B(·, ·; t, x)`). With
`X = ‖∇^k Z‖²_{L²} = ∫_x |U(x)|²`, `X` is integrable and for `p ≥ 2`
`‖X − E X‖_{L^p} ≤ C p Gr_{[a,t]}(8‖[·,·]‖F_B) (1 + 𝓕_{[σ,t],1})² (σ − a)^{1/2} (t − σ)^{−1}`.
Route: `IsCylindricalWiener.eLpNorm_sub_integral_bilinear_slabField_le` with `K₁ = K₂ = ∇^k 𝔮`,
`β_x = ⟨·, ·⟩`, W5-B, `measurePreserving_sub_fst_restrict_slab_prod`,
`exists_setIntegral_sum_sq_integral_inner_curvatureTerminalGradientKernel_le` for `B(a + ·)`, and
`weightedCurvatureGradient01L1_comp_const_add`. -/
theorem exists_eLpNorm_wick_integral_sq_norm_terminalGradient_shiftField_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} {a : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {σ : ℝ≥0} {t p : ℝ}
      (k : Fin 2) {U : Torus2 × Ω → OneFormVal 𝔤},
      IsCylindricalWiener 𝓕 P W → 0 ≤ a → IsYMFlowOn S (Icc a (a + 2)) B →
      IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q →
      a < (σ : ℝ) → (σ : ℝ) < t → t ≤ a + 2 →
      AEStronglyMeasurable U ((volume : Measure Torus2).prod P) →
      (∀ x, ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral (W ω) (fun s y =>
            curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q k (s - a) y (t - a) x) r σ)
          (𝓝[>] a) (𝓝 (U (x, ω)))) →
      2 ≤ p →
      Integrable (fun ω => ∫ x, ‖U (x, ω)‖ ^ 2) P ∧
        MemLp (fun ω => (∫ x, ‖U (x, ω)‖ ^ 2) - ∫ ω', (∫ x, ‖U (x, ω')‖ ^ 2) ∂P)
          (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => (∫ x, ‖U (x, ω)‖ ^ 2) - ∫ ω', (∫ x, ‖U (x, ω')‖ ^ 2) ∂P)
          (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * p *
            Real.exp (8 * ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) *
            (1 + weightedCurvatureGradient01L1 S S.bracket B σ t) ^ 2 *
            Real.sqrt ((σ : ℝ) - a) / (t - σ)) := by
  obtain ⟨C, hC, hdet⟩ :=
    exists_setIntegral_sum_sq_integral_inner_curvatureTerminalGradientKernel_le
      (n := n) (𝔤 := 𝔤) (V := V)
  let N : ℝ := (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨24 * Real.sqrt (2 * (C * N ^ 2)), by positivity, ?_⟩
  intro S Ω mΩ 𝓕 P _ W a B q σ t p k U hW ha hB hq haσ hσt ht hU hlim hp
  let E := OneFormVal 𝔤
  let e := stdOrthonormalBasis ℝ E
  let Q := curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q k
  let K (x : Torus2) (s : ℝ) (y : Torus2) := Q (s - a) y (t - a) x
  let β : Torus2 → E →L[ℝ] E →L[ℝ] ℝ := fun _ => innerSL ℝ
  have hβeval (x : Torus2) (u v : E) : β x u v = inner ℝ u v := rfl
  let J := 8 * ‖S.bracket.toContinuousBilinearMap‖ *
    ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let H := 1 + weightedCurvatureGradient01L1 S S.bracket B σ t
  let A := Real.exp J * H ^ 2 * Real.sqrt ((σ : ℝ) - a) / (t - σ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hShift := (exists_isCovHeatKernelCurv_comp_const_add S (by norm_num) hB).1
  have hdet' := (hdet S (a := 0) k e hShift hq le_rfl (sub_nonneg.mpr haσ.le)
    (sub_lt_sub_right hσt a) (by linarith : t - a ≤ 2)
    (by simpa only [sub_zero] using (show t - a ≤ 2 by linarith))).2
  rw [sub_zero, sub_sub_sub_cancel_right, integral_shifted_fluctuation_exponent S B a t,
    weightedCurvatureGradient01L1_comp_const_add, Fintype.card_fin] at hdet'
  have hDim : (Module.finrank ℝ E : ℝ) ≤ N := by dsimp [N, E]; linarith
  obtain ⟨C₀, -, hbound⟩ := exists_norm_terminalGradientKernel_shift_le S hB hq hσt ht k
  have hMoment := fluctuation_bilinear_slab_moment (K := K) hW ha haσ
    (kernelSmoothOnTailsFrom_terminalGradientKernel_shift S hq hσt ht k) hbound
    (continuous_terminalGradientKernel_shift_target S hB hq hσt ht k) hU hlim
    (β := β) aestronglyMeasurable_const (fun _ => norm_innerSL_le ℝ) e
    (one_le_two.trans hp) (show 0 ≤ C * N ^ 2 by positivity) hA (by
      simp only [K, hβeval]
      rw [integral_comp_sub_fst_fluctuation_slab_prod a σ (fun z => ∑ i, ∑ j,
        (∫ x, inner ℝ (Q z.1.1 z.1.2 (t - a) x (e i))
          (Q z.2.1 z.2.2 (t - a) x (e j))) ^ 2)]
      apply fluctuation_gradient_kernel_rescale (sub_nonneg.mpr haσ.le)
      refine hdet'.trans ?_
      rw [show 2 * J = 16 * ‖S.bracket.toContinuousBilinearMap‖ *
        ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖ by dsimp only [J]; ring]
      change C * (Module.finrank ℝ E : ℝ) ^ 2 * _ * H ^ 4 * _ / _ ≤ _
      gcongr)
  simpa only [hβeval, real_inner_self_eq_norm_sq, A, J, H, mul_assoc, div_eq_mul_inv] using hMoment

omit [FiniteDimensional ℝ 𝔤] in
private theorem exists_fluctuation_curlDiv_projection (i : Fin 2) :
    ∃ Λ : OneFormVal 𝔤 × OneFormVal 𝔤 →L[ℝ] 𝔤, ‖Λ‖ ≤ 2 ∧
      ∀ u v, Λ (u, v) = if i = 0 then u 1 - v 0 else u 0 + v 1 := by
  let E := OneFormVal 𝔤
  let π (l : Fin 2) : E →L[ℝ] 𝔤 := PiLp.proj 2 _ l
  let Λ : E × E →L[ℝ] 𝔤 :=
    (π (1 - i)).comp (ContinuousLinearMap.fst ℝ E E) +
      (if i = 0 then (-1 : ℝ) else 1) • (π i).comp (ContinuousLinearMap.snd ℝ E E)
  refine ⟨Λ, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_, ?_⟩
  · have hfst : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
    have hsnd : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
    change ‖v.1 (1 - i) + (if i = 0 then (-1 : ℝ) else 1) • v.2 i‖ ≤ _
    rw [two_mul]
    refine (norm_add_le _ _).trans (add_le_add ((PiLp.norm_apply_le _ _).trans hfst) ?_)
    have hsign : ‖if i = 0 then (-1 : ℝ) else 1‖ = 1 := by split <;> simp_all
    rw [norm_smul, hsign, one_mul]
    exact (PiLp.norm_apply_le _ _).trans hsnd
  · intro u v
    fin_cases i
    · change u 1 + (-1 : ℝ) • v 0 = u 1 - v 0
      rw [neg_one_smul, sub_eq_add_neg]
    · change u 0 + (1 : ℝ) • v 1 = u 0 + v 1
      rw [one_smul]

private theorem exists_fluctuation_curlDiv_kernel_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a : ℝ}
      {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {σ : ℝ≥0} {t : ℝ} {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      (i : Fin 2),
      IsYMFlowOn S (Icc a (a + 2)) B →
      IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q →
      a < (σ : ℝ) → (σ : ℝ) < t → t ≤ a + 2 →
      (∀ x, ∀ s ∈ Ioo a t, ∀ y v,
        K x s y v 0 = covariantCurl S (B t) (fun x' => q (s - a) y (t - a) x' v) x ∧
        K x s y v 1 = -covCodiff S.bracket (B t) (fun x' => q (s - a) y (t - a) x' v) x) →
      let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
      (∫ z in (Prod.fst ⁻¹' Ioc a (σ : ℝ)) ×ˢ (Prod.fst ⁻¹' Ioc a (σ : ℝ)),
        ∑ l, ∑ j, (∫ x, inner ℝ (K x z.1.1 z.1.2 (e l) i) (K x z.2.1 z.2.2 (e j) i)) ^ 2) ≤
        C * (Real.exp (8 * ‖S.bracket.toContinuousBilinearMap‖ *
          ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) *
          (1 + weightedCurvatureGradient01L1 S S.bracket B σ t) ^ 2 *
          Real.sqrt ((σ : ℝ) - a) / (t - σ)) ^ 2 := by
  classical
  obtain ⟨C, hC, hdet⟩ :=
    exists_setIntegral_sum_sq_integral_inner_clm_curvatureTerminalGradientKernel_le
      (n := n) (𝔤 := 𝔤) (V := V)
  let N : ℝ := (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨C * 16 * N ^ 2, by positivity, ?_⟩
  intro S a B q σ t K i hB hq haσ hσt ht hK
  let E := OneFormVal 𝔤
  let e := stdOrthonormalBasis ℝ E
  obtain ⟨Λ, hΛ, hΛeval⟩ := exists_fluctuation_curlDiv_projection (𝔤 := 𝔤) i
  let Q := curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q
  have hColumn (x : Torus2) (s : ℝ) (hs : s ∈ Ioc a (σ : ℝ)) (y : Torus2) (v : E) :
      K x s y v i = Λ (Q 0 (s - a) y (t - a) x v, Q 1 (s - a) y (t - a) x v) := by
    have h := curlDivKernel_shift_eq_terminalGradientKernel S hq ht x (hK x) s
      ⟨hs.1, hs.2.trans_lt hσt⟩ y v
    rw [hΛeval]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl
    · rw [ite_eq_left rfl]
      exact h.1
    · rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
      exact h.2
  let J := 8 * ‖S.bracket.toContinuousBilinearMap‖ *
    ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let H := 1 + weightedCurvatureGradient01L1 S S.bracket B σ t
  have hShift := (exists_isCovHeatKernelCurv_comp_const_add S (by norm_num) hB).1
  have hdet' := (hdet S (a := 0) Λ e hShift hq le_rfl (sub_nonneg.mpr haσ.le)
    (sub_lt_sub_right hσt a) (by linarith : t - a ≤ 2)
    (by simpa only [sub_zero] using (show t - a ≤ 2 by linarith))).2
  rw [sub_zero, sub_sub_sub_cancel_right, integral_shifted_fluctuation_exponent S B a t,
    weightedCurvatureGradient01L1_comp_const_add, Fintype.card_fin] at hdet'
  have hDim : (Module.finrank ℝ E : ℝ) ≤ N := by dsimp [N, E]; linarith
  have hCoeff : C * (Module.finrank ℝ E : ℝ) ^ 2 * ‖Λ‖ ^ 4 ≤ C * 16 * N ^ 2 := by
    calc
      _ ≤ C * N ^ 2 * (2 : ℝ) ^ 4 := by gcongr
      _ = _ := by ring
  let f (z : (ℝ × Torus2) × (ℝ × Torus2)) :=
    ∑ l, ∑ j, (∫ x, inner ℝ
      (Λ (Q 0 z.1.1 z.1.2 (t - a) x (e l), Q 1 z.1.1 z.1.2 (t - a) x (e l)))
      (Λ (Q 0 z.2.1 z.2.2 (t - a) x (e j), Q 1 z.2.1 z.2.2 (t - a) x (e j)))) ^ 2
  apply fluctuation_gradient_kernel_rescale (sub_nonneg.mpr haσ.le)
  have hs : MeasurableSet (Prod.fst ⁻¹' Ioc a (σ : ℝ) : Set (ℝ × Torus2)) :=
    measurableSet_Ioc.preimage measurable_fst
  have hTranslate :
      (∫ z in (Prod.fst ⁻¹' Ioc a (σ : ℝ)) ×ˢ (Prod.fst ⁻¹' Ioc a (σ : ℝ)),
        ∑ l, ∑ j, (∫ x, inner ℝ (K x z.1.1 z.1.2 (e l) i)
          (K x z.2.1 z.2.2 (e j) i)) ^ 2) =
      ∫ z in (Prod.fst ⁻¹' Ioc 0 ((σ : ℝ) - a)) ×ˢ (Prod.fst ⁻¹' Ioc 0 ((σ : ℝ) - a)), f z :=
    (setIntegral_congr_fun (hs.prod hs) (fun z hz => by
      simp only [f, hColumn _ _ hz.1, hColumn _ _ hz.2])).trans
      (integral_comp_sub_fst_fluctuation_slab_prod a σ f)
  rw [hTranslate]
  refine hdet'.trans ?_
  rw [show 16 * ‖S.bracket.toContinuousBilinearMap‖ *
    (∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) = 2 * J by dsimp only [J]; ring]
  change C * (Module.finrank ℝ E : ℝ) ^ 2 * ‖Λ‖ ^ 4 *
    Real.exp (2 * J) * H ^ 4 * ((σ : ℝ) - a) / (t - σ) ^ 2 ≤ _
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (Real.exp_pos _).le)
        (by positivity)) (sub_nonneg.mpr haσ.le)) (sq_nonneg _)

/-- Internal (Q5f, companion of `le:curl_square_fluctuations` (L13227–13261) for the centered
squared curl and divergence, no jump, Q4 slab). Let `U` be any version of the curl/div field of
`Z` (direct kernel `K_x` with `A = B(t)`: component `0` is `curl_{B(t)} Z`, component `1` is
`−∇^*_{B(t)} Z`). For `i ∈ {0, 1}`, with `X = ∫_x |U(x)_i|²`, `X` is integrable and for `p ≥ 2`
`‖X − E X‖_{L^p} ≤ C p Gr_{[a,t]}(8‖[·,·]‖F_B) (1 + 𝓕_{[σ,t],1})² (σ − a)^{1/2} (t − σ)^{−1}`.
This is not the triangle inequality on the printed statement (centered squares are not
positive): `IsCylindricalWiener.eLpNorm_sub_integral_bilinear_slabField_le` with `K₁ = K₂ = K`,
`β_x(u, w) = ⟨u_i, w_i⟩`, the identity `curlDivKernel_shift_eq_terminalGradientKernel`
(`K_x v = Λ_i(∇⁰𝔮 v, ∇¹𝔮 v)` with `Λ₀(u, u') = u₁ − u'₀`, `Λ₁(u, u') = u₀ + u'₁`, `‖Λ_i‖ ≤ 2`),
`measurePreserving_sub_fst_restrict_slab_prod`, and
`exists_setIntegral_sum_sq_integral_inner_clm_curvatureTerminalGradientKernel_le`. -/
theorem exists_eLpNorm_wick_integral_sq_norm_curlDiv_shiftField_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} {a : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {σ : ℝ≥0} {t p : ℝ}
      {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} (i : Fin 2)
      {U : Torus2 × Ω → OneFormVal 𝔤},
      IsCylindricalWiener 𝓕 P W → 0 ≤ a → IsYMFlowOn S (Icc a (a + 2)) B →
      IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q →
      a < (σ : ℝ) → (σ : ℝ) < t → t ≤ a + 2 →
      (∀ x, ∀ s ∈ Ioo a t, ∀ y v,
        K x s y v 0 = covariantCurl S (B t) (fun x' => q (s - a) y (t - a) x' v) x ∧
        K x s y v 1 = -covCodiff S.bracket (B t) (fun x' => q (s - a) y (t - a) x' v) x) →
      AEStronglyMeasurable U ((volume : Measure Torus2).prod P) →
      (∀ x, ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral (W ω) (K x) r σ) (𝓝[>] a) (𝓝 (U (x, ω)))) →
      2 ≤ p →
      Integrable (fun ω => ∫ x, ‖U (x, ω) i‖ ^ 2) P ∧
        MemLp (fun ω => (∫ x, ‖U (x, ω) i‖ ^ 2) - ∫ ω', (∫ x, ‖U (x, ω') i‖ ^ 2) ∂P)
          (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => (∫ x, ‖U (x, ω) i‖ ^ 2) - ∫ ω', (∫ x, ‖U (x, ω') i‖ ^ 2) ∂P)
          (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * p *
            Real.exp (8 * ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) *
            (1 + weightedCurvatureGradient01L1 S S.bracket B σ t) ^ 2 *
            Real.sqrt ((σ : ℝ) - a) / (t - σ)) := by
  obtain ⟨C, hC, hdet⟩ := exists_fluctuation_curlDiv_kernel_bound (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨24 * Real.sqrt (2 * C), by positivity, ?_⟩
  intro S Ω mΩ 𝓕 P _ W a B q σ t p K i U hW ha hB hq haσ hσt ht hK hU hlim hp
  let E := OneFormVal 𝔤
  let e := stdOrthonormalBasis ℝ E
  let π : E →L[ℝ] 𝔤 := PiLp.proj 2 _ i
  let β : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 →L[ℝ] ℝ :=
    fun _ => (innerSL ℝ (E := 𝔤)).bilinearComp π π
  have hβeval (x : Torus2) (u v : E) : β x u v = inner ℝ (u i) (v i) := rfl
  have hβM (x : Torus2) := (β x).opNorm_le_bound₂ zero_le_one fun u v => by
    rw [hβeval x, one_mul]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)
        (norm_nonneg _) (norm_nonneg _))
  let J := 8 * ‖S.bracket.toContinuousBilinearMap‖ *
    ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let H := 1 + weightedCurvatureGradient01L1 S S.bracket B σ t
  let A := Real.exp J * H ^ 2 * Real.sqrt ((σ : ℝ) - a) / (t - σ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨C₀, -, hbound⟩ := exists_norm_curlDivKernel_shift_le_uniform S hB hq hσt ht hK
  have hMoment := fluctuation_bilinear_slab_moment hW ha haσ
    (fun x => kernelSmoothOnTailsFrom_curlDivKernel_shift S hq hσt ht (B t) x (hK x)) hbound
    (continuous_curlDivKernel_shift_target S hB hq hσt ht hK) hU hlim
    (β := β) aestronglyMeasurable_const hβM e (one_le_two.trans hp)
    hC.le hA (by simpa only [hβeval, A, J, H] using hdet S i hB hq haσ hσt ht hK)
  simpa only [hβeval, real_inner_self_eq_norm_sq, A, J, H, mul_assoc, div_eq_mul_inv] using hMoment

end FluctuationMoments

section ShiftedFieldSemigroup

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Internal (L11597–11604 and L14155, Q1, Q4; the field `e^{(t−σ)Δ^F} Ψ_B(σ)` has a version
continuous in `x`). As
`IsCylindricalWiener.exists_stronglyMeasurable_isCovHeatKernelCurv_shiftField`, with
`IsCylindricalWiener.exists_continuous_slabField` and
`exists_lipschitz_isCovHeatKernelCurv_shift_target`. -/
theorem IsCylindricalWiener.exists_continuous_isCovHeatKernelCurv_shiftField
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (haσ : a < (σ : ℝ)) (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) :
    ∃ U : Torus2 × Ω → OneFormVal 𝔤, StronglyMeasurable U ∧
      (∀ ω, Continuous fun x => U (x, ω)) ∧ ∀ x, ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral (W ω) (fun s y => q (s - a) y (t - a) x) r σ)
          (𝓝[>] a) (𝓝 (U (x, ω))) := by
  obtain ⟨C, -, hC⟩ := exists_norm_isCovHeatKernelCurv_shift_le S hB hq hσt ht
  obtain ⟨D, -, hD⟩ := exists_lipschitz_isCovHeatKernelCurv_shift_target S hB hq hσt ht
  exact hW.exists_continuous_slabField ha haσ
    (kernelSmoothOnTailsFrom_isCovHeatKernelCurv_shift S hq hσt ht) hC hD

/-- Internal (L11643–11647, L12433–12434; Q1, Q4, W5: the random semigroup identity at a
positive lag on the same Wiener process). For `a < σ < m < t ≤ a + 2`, let `U` be any version of
the field `e^{(m−σ)Δ^F} Ψ_B(σ)` (kernel `q(· − a, ·; m − a, z)`, noise on `(a, σ]`) and `V` the
a.s. field `e^{(t−σ)Δ^F} Ψ_B(σ)` at `x`. Then a.s. `∫_z q(m − a, z; t − a, x) U(z, ω) dz = V(ω)`
(integrable). Route: `IsCylindricalWiener.ae_integral_clm_slabField_eq` with `G = q(m − a, ·;
t − a, x)` (continuous, `hq.1`), `J` the direct kernel at `t`, `hJ` from
`isCovHeatKernelCurv_shift_eq_integral_comp` (`(a, σ] ⊆ (a, m)`), and the W5-B kernel lemmas at
terminal `m` and `t`. -/
theorem IsCylindricalWiener.ae_integral_isCovHeatKernelCurv_shiftField_eq
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {m t : ℝ}
    (haσ : a < (σ : ℝ)) (hσm : (σ : ℝ) < m) (hmt : m < t) (ht : t ≤ a + 2)
    {U : Torus2 × Ω → OneFormVal 𝔤}
    (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ z, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => q (s - a) y (m - a) z) r σ)
        (𝓝[>] a) (𝓝 (U (z, ω))))
    (x : Torus2) {V : Ω → OneFormVal 𝔤}
    (hV : ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => q (s - a) y (t - a) x) r σ)
        (𝓝[>] a) (𝓝 (V ω))) :
    ∀ᵐ ω ∂P, Integrable (fun z => q (m - a) z (t - a) x (U (z, ω))) ∧
      ∫ z, q (m - a) z (t - a) x (U (z, ω)) = V ω := by
  have hm := hmt.le.trans ht
  have hσt := hσm.trans hmt
  have hG : Continuous fun z => q (m - a) z (t - a) x := by
    let r : Ioo (0 : ℝ) (t - a) :=
      ⟨m - a, sub_pos.mpr (haσ.trans hσm), sub_lt_sub_right hmt a⟩
    have hc := continuous_fundamentalSol_terminal_slice hq (show t - a ≤ 2 by linarith)
    exact hc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const) :
      Continuous (fun z : Torus2 => (r, z, x)))
  obtain ⟨C, -, hC⟩ := exists_norm_isCovHeatKernelCurv_shift_le S hB hq hσm hm
  exact hW.ae_integral_clm_slabField_eq ha haσ
    (kernelSmoothOnTailsFrom_isCovHeatKernelCurv_shift S hq hσm hm) hC
    (continuous_isCovHeatKernelCurv_shift_target S hq hσm hm) hU hlim hG
    (kernelSmoothOnTailsFrom_isCovHeatKernelCurv_shift S hq hσt ht x)
    (fun s hs y =>
      isCovHeatKernelCurv_shift_eq_integral_comp S hB hq hmt ht s ⟨hs.1, hs.2.trans_lt hσm⟩ y x)
    hV

/-- Internal (L6229–6243 with L11643–11647 and L14155; Q4, W5: the frozen propagator applied to
the positive-lag slab-start field on the same Wiener process is the field). For
`a < σ < m < t ≤ a + 2`, let `U` be a version of the field at terminal `m`, continuous in `z` for
every `ω`, and `v ω` the frozen propagation along `B(m + ·)` of the datum represented by
`U(·, ω)`. Then a.s. `v ω (t − m, x) = V(ω)`, the field at terminal `t`. Route:
`IsCovHeatPropagationCurv.apply_eq_pairKernel_shift` (start `m`),
`pairKernel_eq_integral_of_isRepresentedBy` with `isRepresentedBy_torusContinuousTestDual`, then
`IsCylindricalWiener.ae_integral_isCovHeatKernelCurv_shiftField_eq`. The hypothesis `hv` is
satisfiable for `κ < 1/2` by `existsUnique_isCovHeatPropagationCurv` and
`torusContinuousTestDual_mem_negHolderSpace`, and a continuous `U` exists by
`IsCylindricalWiener.exists_continuous_isCovHeatKernelCurv_shiftField`. -/
theorem IsCylindricalWiener.ae_isCovHeatPropagationCurv_shiftField_eq
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {κ : ℝ} (hκ : 0 < κ)
    (hκ₂ : κ ≤ 2) {σ : ℝ≥0} {m t : ℝ}
    (haσ : a < (σ : ℝ)) (hσm : (σ : ℝ) < m) (hmt : m < t) (ht : t ≤ a + 2)
    {U : Torus2 × Ω → OneFormVal 𝔤}
    (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hUc : ∀ ω, Continuous fun z => U (z, ω))
    (hlim : ∀ z, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => q (s - a) y (m - a) z) r σ)
        (𝓝[>] a) (𝓝 (U (z, ω))))
    {v : Ω → ℝ → Torus2 → OneFormVal 𝔤}
    (hv : ∀ᵐ ω ∂P, IsCovHeatPropagationCurv S S.bracket κ (a + 2 - m) (fun τ => B (m + τ))
      (torusContinuousTestDual ⟨fun z => U (z, ω), hUc ω⟩) (v ω))
    (x : Torus2) {V : Ω → OneFormVal 𝔤}
    (hV : ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (fun s y => q (s - a) y (t - a) x) r σ)
        (𝓝[>] a) (𝓝 (V ω))) :
    ∀ᵐ ω ∂P, v ω (t - m) x = V ω := by
  have ham := haσ.trans hσm
  have hK : ContDiff ℝ (⊤ : ℕ∞) ((fun z => q (m - a) z (t - a) x) ∘ torusProj) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    rw [← contDiffOn_univ]
    exact hq.1.comp (contDiff_const.prodMk (contDiff_id.prodMk
      (contDiff_const.prodMk contDiff_const))).contDiffOn
      (fun _ _ => ⟨sub_pos.mpr ham, sub_lt_sub_right hmt a, by linarith⟩)
  filter_upwards [hv,
    hW.ae_integral_isCovHeatKernelCurv_shiftField_eq S ha hB hq haσ hσm hmt ht hU hlim x hV]
    with ω hvω hIntegral
  let u : C(Torus2, OneFormVal 𝔤) := ⟨fun z => U (z, ω), hUc ω⟩
  calc
    v ω (t - m) x = pairKernel (torusContinuousTestDual u) (fun z => q (m - a) z (t - a) x) :=
      hvω.apply_eq_pairKernel_shift S hB hq hκ hκ₂ ham hmt ht x
    _ = ∫ z, q (m - a) z (t - a) x (u z) :=
      pairKernel_eq_integral_of_isRepresentedBy (isRepresentedBy_torusContinuousTestDual u)
        u.continuous hK
    _ = V ω := hIntegral.2

end ShiftedFieldSemigroup

end YangMillsGlobal
