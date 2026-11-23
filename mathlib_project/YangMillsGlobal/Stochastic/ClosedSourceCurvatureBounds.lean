module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.MehlerModel
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing

import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantRemainder
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Closed-source bounds for the fixed-terminal curvature kernel slice

For fixed terminal time `b` and point `x`, continuity transfers the positive-source Gaussian
bound with the uniform initial curvature factor and the fibre rotation identity to the closed
source slice `K`. These estimates use smooth backgrounds up to the source endpoint, as in the
smooth reference flow or the shifted post-restart branch. The jump kernel bound is at TeX
L12429–12434, and the rotation calculation is at L12471–12475. -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal

/-! ## Closure at the left endpoint of `[0, a]` -/

private theorem eventually_mem_Ioo_zero {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 a := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)]
    with r hr₀ hra
  exact ⟨hr₀, hra⟩

private theorem nhdsGT_zero_le_nhdsWithin_Icc {a : ℝ} (ha : 0 < a) :
    𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 a] 0 :=
  le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr ((eventually_mem_Ioo_zero ha).mono fun _ hr => Ioo_subset_Icc_self hr))

/-- Internal. A real inequality between functions continuous on `[0, a]` that holds on
`(0, a]` also holds at `0`. -/
theorem le_at_zero_of_continuousOn_Icc {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 a)) (hg : ContinuousOn g (Icc 0 a))
    (hfg : ∀ r ∈ Ioc 0 a, f r ≤ g r) : f 0 ≤ g 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩
  exact le_of_tendsto_of_tendsto
    (Filter.Tendsto.mono_left (hf 0 h0).tendsto (nhdsGT_zero_le_nhdsWithin_Icc ha))
    (Filter.Tendsto.mono_left (hg 0 h0).tendsto (nhdsGT_zero_le_nhdsWithin_Icc ha))
    ((eventually_mem_Ioo_zero ha).mono fun r hr => hfg r ⟨hr.1, hr.2.le⟩)

/-- Internal. Two maps into a Hausdorff space, continuous on `[0, a]` and equal on `(0, a]`,
agree at `0`. -/
theorem eq_at_zero_of_continuousOn_Icc {X : Type*} [TopologicalSpace X] [T2Space X]
    {a : ℝ} (ha : 0 < a) {f g : ℝ → X}
    (hf : ContinuousOn f (Icc 0 a)) (hg : ContinuousOn g (Icc 0 a))
    (hfg : ∀ r ∈ Ioc 0 a, f r = g r) : f 0 = g 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    (Filter.Tendsto.mono_left (hf 0 h0).tendsto (nhdsGT_zero_le_nhdsWithin_Icc ha))
    (Filter.Tendsto.mono_left (hg 0 h0).tendsto (nhdsGT_zero_le_nhdsWithin_Icc ha))
    ((eventually_mem_Ioo_zero ha).mono fun r hr => hfg r ⟨hr.1, hr.2.le⟩)

/-- Internal. A field continuous on the lifted closed slab `[0, a] × ℝ²` is continuous in the
source time at every fixed source point. -/
theorem continuousOn_closedSourceSlice_apply {W : Type*} [TopologicalSpace W] {a : ℝ}
    {K : ℝ → Torus2 → W}
    (hK : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2)) (Icc 0 a ×ˢ univ))
    (y : Torus2) : ContinuousOn (fun r => K r y) (Icc 0 a) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  exact hK.comp (continuous_id.prodMk (continuous_const (y := η))).continuousOn
    (fun r hr => show (r, η) ∈ Icc 0 a ×ˢ (univ : Set (Fin 2 → ℝ)) from ⟨hr, mem_univ _⟩)

private theorem continuousOn_torusHeatKernel_lag {a b : ℝ} (hab : a < b) (w : Torus2) :
    ContinuousOn (fun r => torusHeatKernel (b - r) w) (Icc 0 a) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective w
  exact contDiffOn_torusHeatKernel_lift.continuousOn.comp
    (((continuous_const (y := b)).sub continuous_id).prodMk
      (continuous_const (y := ξ))).continuousOn
    (fun r hr => show (b - r, ξ) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Fin 2 → ℝ)) from
      ⟨sub_pos.mpr (hr.2.trans_lt hab), mem_univ _⟩)

/-- Internal. The fibre rotation `R w = (w₂, −w₁)` of one-form values is continuous. -/
theorem continuous_rotBlock_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Continuous (rotBlock LinearMap.id : OneFormVal E → OneFormVal E) := by
  let R : OneFormVal E →ₗ[ℝ] OneFormVal E :=
    { toFun := rotBlock LinearMap.id
      map_add' := fun v w => PiLp.ext (Fin.forall_fin_two.2 ⟨by simp, by simp [add_comm]⟩)
      map_smul' := fun c v => PiLp.ext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩) }
  exact R.continuous_of_finiteDimensional

/-! ## Gaussian bound at the closed source time -/

section ClosedSourceGaussian

variable {n : ℕ} {𝔨 E V : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L12429–12434, `e:jump_heat_kernel_bound` at the restart time, `k = 0`). Let `K`
be a field on the closed source window `[0, a]`, continuous on the lifted slab, agreeing with
the curvature kernel `q r · b x` for `0 < r ≤ a`. For a background smooth on the closed slab
`[0, T]`, the positive-source Gaussian bound with the initial curvature factor holds on all of
`[0, a]`, including the endpoint `r = 0`:
`‖K r y‖ ≤ curvatureHeatGradientFactor S act B 0 b · p(b − r, x − y)`. -/
theorem norm_closedSourceCurvatureKernel_le_torusHeatKernel
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (x : Torus2)
    {K : ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hK : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2)) (Icc 0 a ×ˢ univ))
    (hKq : ∀ r ∈ Ioc 0 a, ∀ y, K r y = q r y b x) :
    ∀ r ∈ Icc 0 a, ∀ y,
      ‖K r y‖ ≤ curvatureHeatGradientFactor S act B 0 b * torusHeatKernel (b - r) (x - y) := by
  have hB₁ : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ) :=
    (hB.of_le (by simp)).mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hB₂ : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ) :=
    (hB.of_le (by simp)).mono (Set.prod_mono (Icc_subset_Icc_right hb) Subset.rfl)
  have hPos : ∀ r ∈ Ioc 0 a, ∀ y, ‖K r y‖ ≤
      curvatureHeatGradientFactor S act B 0 b * torusHeatKernel (b - r) (x - y) := by
    intro r hr y
    have hrb : r < b := hr.2.trans_lt hab
    rw [hKq r hr y]
    exact (Proofs.norm_isCovHeatKernelCurv_le_torusHeatKernel S act hSkew hB₁ hq hr.1 hrb hb
      y x).trans (mul_le_mul_of_nonneg_right
        (curvatureHeatGradientFactor_le_initial S act hr.1.le hrb hB₂).2
        (torusHeatKernel_pos (sub_pos.mpr hrb) _).le)
  intro r hr y
  rcases hr.1.eq_or_lt with h0 | hr0
  · subst h0
    have hKy : ContinuousOn (fun s : ℝ => K s y) (Icc 0 a) :=
      continuousOn_closedSourceSlice_apply (K := K) hK y
    let g (s : ℝ) := curvatureHeatGradientFactor S act B 0 b * torusHeatKernel (b - s) (x - y)
    have hg : ContinuousOn g (Icc 0 a) :=
      continuousOn_const.mul (continuousOn_torusHeatKernel_lag hab (x - y))
    have hg0 : 0 ≤ g 0 := le_at_zero_of_continuousOn_Icc ha
      (f := fun _ => 0) continuousOn_const hg
      (fun s hs => (K s y).opNorm_nonneg.trans (hPos s hs y))
    refine (K 0 y).opNorm_le_bound hg0 fun v => ?_
    have hKv : ContinuousOn (fun s : ℝ => ‖K s y v‖) (Icc 0 a) :=
      (hKy.clm_apply continuousOn_const).norm
    exact le_at_zero_of_continuousOn_Icc ha hKv (hg.mul continuousOn_const) fun s hs =>
      ((K s y).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hPos s hs y) (norm_nonneg v))
  · exact hPos r ⟨hr0, hr.2⟩ y

/-- Internal (L12429–12434, fixed terminal point). The closed source slice of the curvature
kernel, together with its Gaussian bound on the whole closed window `[0, a]`. The endpoint value
is the slice field `K 0`, not the kernel at source time `0`. -/
theorem exists_curvatureKernel_closed_source_slice_le_torusHeatKernel
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (x : Torus2) :
    ∃ K : ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
        (Icc 0 a ×ˢ univ) ∧
      (∀ r ∈ Ioc 0 a, ∀ y, K r y = q r y b x) ∧
      ∀ r ∈ Icc 0 a, ∀ y,
        ‖K r y‖ ≤ curvatureHeatGradientFactor S act B 0 b * torusHeatKernel (b - r) (x - y) := by
  obtain ⟨K, hK, hKq⟩ := exists_curvatureKernel_closed_source_slice S act hSkew ha hab hb
    (hB.mono (Set.prod_mono (Icc_subset_Icc_right hb) Subset.rfl)) hq x
  exact ⟨K, hK, hKq, norm_closedSourceCurvatureKernel_le_torusHeatKernel S act hSkew ha hab hb
    hB hq x hK.continuousOn hKq⟩

end ClosedSourceGaussian

/-! ## Fibre rotation at the closed source time (adjoint action) -/

section ClosedSourceRotation

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L12472, "rotational invariance of the kernel", at the closed source time). Under
the hypotheses of `isCovHeatKernelCurv_rotBlock_comm` (adjoint action, Yang–Mills flow on
`(0, T]`), a field `K` on `[0, a]`, continuous on the lifted slab and agreeing with
`q r · b x` for `0 < r ≤ a`, commutes with the fibre rotation `R = rotBlock LinearMap.id` on the
whole closed window, including `r = 0`. -/
theorem closedSourceCurvatureKernel_rotBlock_comm (S : YMHSetting n 𝔤 V)
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (x : Torus2)
    {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2)) (Icc 0 a ×ˢ univ))
    (hKq : ∀ r ∈ Ioc 0 a, ∀ y, K r y = q r y b x) :
    ∀ r ∈ Icc 0 a, ∀ (y : Torus2) (v : OneFormVal 𝔤),
      K r y (rotBlock LinearMap.id v) = rotBlock LinearMap.id (K r y v) := by
  have hT : 0 < T := (ha.trans hab).trans_le hb
  have hPos : ∀ r ∈ Ioc 0 a, ∀ (y : Torus2) (v : OneFormVal 𝔤),
      K r y (rotBlock LinearMap.id v) = rotBlock LinearMap.id (K r y v) := by
    intro r hr y v
    rw [hKq r hr y]
    exact isCovHeatKernelCurv_rotBlock_comm S hT hB hq hr.1 (hr.2.trans_lt hab) hb y x v
  intro r hr y v
  rcases hr.1.eq_or_lt with h0 | hr0
  · subst h0
    have hKy := continuousOn_closedSourceSlice_apply hK y
    exact eq_at_zero_of_continuousOn_Icc ha
      (f := fun r => K r y (rotBlock LinearMap.id v))
      (g := fun r => rotBlock LinearMap.id (K r y v))
      (hKy.clm_apply continuousOn_const)
      (continuous_rotBlock_id.comp_continuousOn (hKy.clm_apply continuousOn_const))
      (fun r hr => hPos r hr y v)
  · exact hPos r ⟨hr0, hr.2⟩ y v

/-- Internal (L12429–12434 and L12472, fixed terminal point, adjoint action). For a Yang–Mills
flow on the closed slab `[0, T]`, the closed source slice of `𝔮_B(·, ·; b, x)` satisfies the
Gaussian bound and commutes with the fibre rotation on the whole closed window `[0, a]`. -/
theorem exists_curvatureKernel_closed_source_slice_bracket (S : YMHSetting n 𝔤 V)
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (x : Torus2) :
    ∃ K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
        (Icc 0 a ×ˢ univ) ∧
      (∀ r ∈ Ioc 0 a, ∀ y, K r y = q r y b x) ∧
      (∀ r ∈ Icc 0 a, ∀ y, ‖K r y‖ ≤
        curvatureHeatGradientFactor S S.bracket B 0 b * torusHeatKernel (b - r) (x - y)) ∧
      ∀ r ∈ Icc 0 a, ∀ (y : Torus2) (v : OneFormVal 𝔤),
        K r y (rotBlock LinearMap.id v) = rotBlock LinearMap.id (K r y v) := by
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  obtain ⟨K, hK, hKq, hle⟩ := exists_curvatureKernel_closed_source_slice_le_torusHeatKernel
    S S.bracket S.inner_bracket_left ha hab hb hB.1 hq x
  exact ⟨K, hK, hKq, hle,
    closedSourceCurvatureKernel_rotBlock_comm S ha hab hb hB' hq x hK.continuousOn hKq⟩

end ClosedSourceRotation

end YangMillsGlobal

end
