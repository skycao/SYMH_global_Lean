/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.HigherCurvatureKernelComparison
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.YMFlow.Bracket

/-!
# Smooth time-zero kernel for the stationary Mehler comparison

The separated closed-source kernel has a single trace for the terminal words of
length zero and one. The Gaussian constants and the curvature losses are uniform
as the terminal time varies on the original smooth slab up to time one.

The base-zero column `curvatureKernelTimeZeroTrace q t y x` is the right limit at
source time zero of the actual kernel `q r y t x`. For every terminal time `0 < t ≤ T` this
limit exists, it is jointly smooth in the two space variables, it composes with the actual
kernel through every positive intermediate time, and it converges weakly to the identity as
the terminal time decreases to zero.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L5953–5973 inputs: bounds on `𝔮_B` and `∇𝔮_B` at source time `0`).
For every terminal time `b ∈ (0, T]` with `b ≤ 1` there is a jointly smooth closed-source
trace `K` of the actual kernel, with `K 0 y x` the limit of `q r y b x` as `r → 0⁺`, and the
near-diagonal Gaussian bound for the terminal words of length `0` and `1`. The constants
`c, C` and the factors `gronwallFactor … 0 T`, `curvNorm … 0 T 1` do not depend on `b`. -/
theorem eventually_exists_timeZeroTrace_curvatureKernel_gaussian
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q →
        ∀ b ∈ Ioc 0 T, b ≤ 1 →
        ∃ K : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤,
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
              K p.1 (torusProj p.2.1) (torusProj p.2.2)) (Icc 0 (b / 2) ×ˢ univ) ∧
          (∀ r ∈ Ioc 0 (b / 2), ∀ y x, K r y x = q r y b x) ∧
          (∀ y x, Tendsto (fun r => q r y b x) (𝓝[>] 0) (𝓝 (K 0 y x))) ∧
          ∀ (y x : Torus2) (w : List (Fin 2)), w.length ≤ 1 →
            ENNReal.ofReal
                ‖covariantDerivativeKernelWord (oneFormAct S.bracket) (B b) (K 0 y) w x‖ ≤
              ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
              (1 + curvNorm S B (fun r => curvature S (B r)) 0 T 1) *
              ENNReal.ofReal (b ^ (-((w.length : ℝ) + 2) / 2) *
                Real.exp (-(c * dist x y ^ 2 / b))) := by
  filter_upwards [eventually_exists_curvatureKernel_closed_source_terminalWord_gaussian S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hC₀ hC₀0
  obtain ⟨c, hc, hk⟩ := hC₀
  obtain ⟨C₁, hC₁, h₀⟩ := hk 0
  obtain ⟨C₂, hC₂, h₁⟩ := hk 1
  refine ⟨c, max C₁ C₂, hc, lt_max_of_lt_left hC₁, ?_⟩
  intro T B hB q hq b hb hb₁
  have ha : (0 : ℝ) < b / 2 := half_pos hb.1
  have hab : b / 2 < b := half_lt_self hb.1
  obtain ⟨K, hK, hKq⟩ := exists_curvatureKernel_closed_source_joint S S.bracket
    S.inner_bracket_left ha hab hb.2
    (hB.1.mono (Set.prod_mono (Icc_subset_Icc_right hb.2) Subset.rfl)) hq
  refine ⟨K, hK, hKq, fun y x => ?_, fun y x w hw => ?_⟩
  · obtain ⟨η, rfl⟩ := torusProj_surjective y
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
  · have hGr : gronwallFactor C₀ (fun r => curvature S (B r)) 0 b ≤
        gronwallFactor C₀ (fun r => curvature S (B r)) 0 T :=
      gronwallFactor_mono_interval hC₀0 _ le_rfl hb.2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hw with h | h
    · have hw₀ := h₀ ha hab hb.2 hb₁ hB hq K hK hKq y x w h
      rw [pow_zero, mul_one] at hw₀
      rw [h]
      exact hw₀.trans (mul_le_mul' ((mul_le_mul'
        (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hGr).trans
        (le_mul_of_one_le_right' le_self_add)) le_rfl)
    · have hw₁ := h₁ ha hab hb.2 hb₁ hB hq K hK hKq y x w h
      rw [pow_one] at hw₁
      rw [h]
      exact hw₁.trans (mul_le_mul' (mul_le_mul' (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hGr) le_rfl) le_rfl)

/-- Internal (L5953–5973: the kernel `𝔮_B(0, y; t, x)` at source time `0`). The base-zero
column of a two-time kernel `q`: the right limit at source time `0` of `q r y t x`. It is
only used at terminal times where this limit exists
(`tendsto_curvatureKernelTimeZeroTrace`). -/
@[expose] noncomputable def curvatureKernelTimeZeroTrace {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (q : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W) (t : ℝ) (y x : Torus2) :
    W →L[ℝ] W :=
  limUnder (𝓝[>] (0 : ℝ)) (fun r => q r y t x)

/-- Internal: any right limit at source time `0` is the base-zero column. -/
theorem curvatureKernelTimeZeroTrace_eq_of_tendsto {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {q : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W} {t : ℝ} {y x : Torus2}
    {L : W →L[ℝ] W} (h : Tendsto (fun r => q r y t x) (𝓝[>] 0) (𝓝 L)) :
    curvatureKernelTimeZeroTrace q t y x = L :=
  h.limUnder_eq

/-- Continuity on a product with the torus, read off from the lifted continuity. -/
private theorem continuousOn_prod_torus_of_lift {F : Type*} [TopologicalSpace F]
    {U : Set ℝ} {f : ℝ → Torus2 → F}
    (hf : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2)) (U ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Torus2 => f p.1 p.2) (U ×ˢ univ) := by
  have hπ : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) torusProj) :=
    IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  exact (hπ.restrictPreimage (U ×ˢ univ)).continuous_comp_iff.mp
    (continuousOn_iff_continuous_domRestrict.mp hf)

section SkewAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The canonical closed-source kernel at a terminal time `t ∈ (0, T]` realises the right
limit at source time `0`, and its value at source time `0` is the base-zero column. -/
private theorem exists_closedSource_eq_curvatureKernelTimeZeroTrace (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∃ K : ℝ → Torus2 → Torus2 → OneFormVal E →L[ℝ] OneFormVal E,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
          K p.1 (torusProj p.2.1) (torusProj p.2.2)) (Icc 0 (t / 2) ×ˢ univ) ∧
      (∀ r ∈ Ioc 0 (t / 2), ∀ y x, K r y x = q r y t x) ∧
      ∀ y x, Tendsto (fun r => q r y t x) (𝓝[>] 0) (𝓝 (K 0 y x)) ∧
        curvatureKernelTimeZeroTrace q t y x = K 0 y x := by
  have ha : (0 : ℝ) < t / 2 := half_pos ht.1
  have hab : t / 2 < t := half_lt_self ht.1
  obtain ⟨K, hK, hKq⟩ := exists_curvatureKernel_closed_source_joint S act hskew ha hab ht.2
    (hB.1.mono (Set.prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl)) hq
  refine ⟨K, hK, hKq, fun y x => ?_⟩
  have hLim : Tendsto (fun r => q r y t x) (𝓝[>] 0) (𝓝 (K 0 y x)) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hc' : ContinuousOn (fun r => K r (torusProj η) (torusProj ξ)) (Icc 0 (t / 2)) :=
      hK.continuousOn.comp (continuous_id.prodMk (continuous_const (y := (η, ξ)))).continuousOn
        (fun _ hr => ⟨hr, mem_univ _⟩)
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 (t / 2)] 0 := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT ha]
      exact nhdsWithin_mono _ Ioc_subset_Icc_self
    refine ((hc' 0 ⟨le_rfl, ha.le⟩).tendsto.mono_left hle).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT ha] with r hr
    exact hKq r hr _ _
  exact ⟨hLim, hLim.limUnder_eq⟩

/-- Internal (L5953–5973: `𝔮_B(0, y; t, x)` as the source-time limit). For every terminal time
`0 < t ≤ T` the actual curvature kernel `q r y t x` converges, as the source time `r`
decreases to `0`, to the base-zero column `curvatureKernelTimeZeroTrace q t y x`. -/
theorem tendsto_curvatureKernelTimeZeroTrace_of_skewAction (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) {t : ℝ} (ht : t ∈ Ioc 0 T) (y x : Torus2) :
    Tendsto (fun r => q r y t x) (𝓝[>] 0) (𝓝 (curvatureKernelTimeZeroTrace q t y x)) := by
  obtain ⟨K, -, -, hK₀⟩ :=
    exists_closedSource_eq_curvatureKernelTimeZeroTrace S act hskew hB hq ht
  rw [(hK₀ y x).2]
  exact (hK₀ y x).1

/-- Internal: for every terminal time `0 < t ≤ T` the base-zero column is jointly smooth in
the source and terminal space variables. -/
theorem contDiff_curvatureKernelTimeZeroTrace_of_skewAction (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      curvatureKernelTimeZeroTrace q t (torusProj p.1) (torusProj p.2)) := by
  obtain ⟨K, hK, -, hK₀⟩ :=
    exists_closedSource_eq_curvatureKernelTimeZeroTrace S act hskew hB hq ht
  have hf : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => ((0 : ℝ), p)) :=
    contDiff_const.prodMk contDiff_id
  have h := hK.comp_contDiff hf (fun _ => ⟨⟨le_rfl, (half_pos ht.1).le⟩, mem_univ _⟩)
  have heq : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      curvatureKernelTimeZeroTrace q t (torusProj p.1) (torusProj p.2)) =
      (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        K p.1 (torusProj p.2.1) (torusProj p.2.2)) ∘
        (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => ((0 : ℝ), p)) :=
    funext fun p => (hK₀ (torusProj p.1) (torusProj p.2)).2
  rw [heq]
  exact h

/-- Internal (positive-terminal semigroup law of the base-zero column). For a fixed
intermediate time `0 < m < t ≤ T`, the base-zero column at terminal time `t` is the
composition of the actual kernel from `m` to `t` with the base-zero column at terminal time
`m`. The proof passes the actual composition law `q s y t x = ∫ z, q m z t x ∘ q s y m z` to
the limit `s → 0⁺` by dominated convergence; the bound comes from the joint continuity of the
canonical closed-source kernel at terminal time `m` on a compact source-time slab. -/
theorem curvatureKernelTimeZeroTrace_eq_integral_comp_of_skewAction (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) {m t : ℝ} (hm : 0 < m) (hmt : m < t)
    (ht : t ≤ T) (y x : Torus2) :
    curvatureKernelTimeZeroTrace q t y x =
      ∫ z, (q m z t x).comp (curvatureKernelTimeZeroTrace q m y z) := by
  have hmT : m ∈ Ioc 0 T := ⟨hm, hmt.le.trans ht⟩
  have ha : (0 : ℝ) < m / 2 := half_pos hm
  have hBm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc m T ×ˢ univ) :=
    hB.1.mono (Set.prod_mono (Icc_subset_Icc_left hm.le) Subset.rfl)
  have hF : IsFundamentalSolOn (fun r => covLapCurv S act (B r)) T q := hq
  have hR : Continuous (fun z => q m z t x) := by
    apply continuous_of_continuous_comp_torusProj
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    exact (hF.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)))
      (fun _ => ⟨hm, hmt, ht⟩)).continuous
  obtain ⟨C₁, hC₁⟩ := isCompact_univ.exists_bound_of_continuousOn hR.continuousOn
  obtain ⟨K, hK, hKq, -⟩ :=
    exists_closedSource_eq_curvatureKernelTimeZeroTrace S act hskew hB hq hmT
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  have hf : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj η) (torusProj p.2))
      (Icc 0 (m / 2) ×ˢ univ) :=
    hK.continuousOn.comp
      (continuous_fst.prodMk ((continuous_const (y := η)).prodMk continuous_snd)).continuousOn
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have hG : ContinuousOn (fun p : ℝ × Torus2 => K p.1 (torusProj η) p.2)
      (Icc 0 (m / 2) ×ˢ univ) :=
    continuousOn_prod_torus_of_lift (f := fun r z => K r (torusProj η) z) hf
  have hCpt : IsCompact (Icc (0 : ℝ) (m / 2) ×ˢ (univ : Set Torus2)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hCpt.exists_bound_of_continuousOn hG
  have hLim := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure Torus2)) (l := 𝓝[>] (0 : ℝ))
    (F := fun s z => (q m z t x).comp (q s (torusProj η) m z))
    (f := fun z => (q m z t x).comp (curvatureKernelTimeZeroTrace q m (torusProj η) z))
    (fun _ => C₁ * C)
    (by
      filter_upwards [Ioc_mem_nhdsGT ha] with s hs
      have hKs : Continuous (fun z => K s (torusProj η) z) :=
        hG.comp_continuous ((continuous_const (y := s)).prodMk continuous_id)
          (fun _ => ⟨Ioc_subset_Icc_self hs, mem_univ _⟩)
      exact (hR.clm_comp hKs).aestronglyMeasurable.congr (Eventually.of_forall fun z =>
        congrArg (fun L => (q m z t x).comp L) (hKq s hs (torusProj η) z)))
    (by
      filter_upwards [Ioc_mem_nhdsGT ha] with s hs
      refine Eventually.of_forall fun z => ?_
      change ‖(q m z t x).comp (q s (torusProj η) m z)‖ ≤ C₁ * C
      rw [← hKq s hs]
      exact ((q m z t x).opNorm_comp_le _).trans (mul_le_mul (hC₁ z (mem_univ _))
        (hC (s, z) ⟨Ioc_subset_Icc_self hs, mem_univ _⟩) (norm_nonneg _)
        ((norm_nonneg _).trans (hC₁ z (mem_univ _)))))
    (integrable_const _)
    (Eventually.of_forall fun z => by
      have hc : Continuous (fun L : OneFormVal E →L[ℝ] OneFormVal E => (q m z t x).comp L) :=
        continuous_const.clm_comp continuous_id
      exact (hc.tendsto _).comp
        (tendsto_curvatureKernelTimeZeroTrace_of_skewAction S act hskew hB hq hmT _ z))
  have hLeft :=
    tendsto_curvatureKernelTimeZeroTrace_of_skewAction S act hskew hB hq
      ⟨hm.trans hmt, ht⟩ (torusProj η) x
  refine tendsto_nhds_unique hLeft (hLim.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hm] with s hs
  exact (isCovHeatKernelCurv_comp S act hskew hq hs.1 hs.2 hmt ht hBm (torusProj η) x).symm

/-- Internal (L5953–5973). On every strictly positive terminal slab, the actual time-zero
column solves the curvature heat equation. Its value at the earlier endpoint supplies smooth
data for the positive-time kernel, and the composition law identifies the resulting solution. -/
theorem isClassicalSolOn_curvatureKernelTimeZeroTrace_column_of_skewAction (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ T) (y : Torus2) (w : OneFormVal E) :
    IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b)
      (fun r z => curvatureKernelTimeZeroTrace q r y z w) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  have hF : IsFundamentalSolOn (fun r => covLapCurv S act (B r)) T q := hq
  have hCol : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 2 → ℝ =>
      curvatureKernelTimeZeroTrace q a (torusProj η) (torusProj z)) :=
    (contDiff_curvatureKernelTimeZeroTrace_of_skewAction S act hskew hB hq
      ⟨ha, hab.le.trans hb⟩).comp (contDiff_const.prodMk contDiff_id)
  let f (z : Torus2) := curvatureKernelTimeZeroTrace q a (torusProj η) z w
  have hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) :=
    (ContinuousLinearMap.apply ℝ (OneFormVal E) w).contDiff.comp hCol
  obtain ⟨u, hu, hua, hRep⟩ := hF.2 a ⟨ha, hab.trans_le hb⟩ f hf
  have hEq (r : ℝ) (hr : r ∈ Icc a b) :
      u r = fun z => curvatureKernelTimeZeroTrace q r (torusProj η) z w := by
    rcases hr.1.eq_or_lt with h | har
    · rw [← h]
      exact hua
    funext z
    have hL : Continuous (fun v => q a v r z) := by
      apply continuous_of_continuous_comp_torusProj
      obtain ⟨ξ, rfl⟩ := torusProj_surjective z
      exact (hF.1.comp_contDiff
        (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)))
        (fun _ => ⟨ha, har, hr.2.trans hb⟩)).continuous
    have hR : Continuous (fun v => curvatureKernelTimeZeroTrace q a (torusProj η) v) :=
      continuous_of_continuous_comp_torusProj hCol.continuous
    have hi : Integrable (fun v => (q a v r z).comp
        (curvatureKernelTimeZeroTrace q a (torusProj η) v)) volume :=
      (hL.clm_comp hR).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hRep r ⟨har, hr.2.trans hb⟩ z,
      curvatureKernelTimeZeroTrace_eq_integral_comp_of_skewAction
        S act hskew hB hq ha har (hr.2.trans hb)]
    simpa only [f, ContinuousLinearMap.comp_apply] using
      (ContinuousLinearMap.integral_apply hi w).symm
  have hSub : Icc a b ⊆ Icc a T := Icc_subset_Icc_right hb
  refine ⟨hu.1.congr_mono (fun p hp => (congrFun (hEq p.1 hp.1) _).symm)
    (Set.prod_mono hSub Subset.rfl), fun r hr z => ?_⟩
  have hd := hu.2 r (interior_mono hSub hr) z
  rw [interior_Icc] at hr
  rw [hEq r (Ioo_subset_Icc_self hr)] at hd
  have hNear : ∀ᶠ r' in 𝓝 r, r' ∈ Ioo a b := Ioo_mem_nhds hr.1 hr.2
  exact hd.congr_of_eventuallyEq (hNear.mono fun r' hr' =>
    (congrFun (hEq r' (Ioo_subset_Icc_self hr')) z).symm)

/-- Internal (L5953–5973: weak `δ` limit of the base-zero column). Testing
`x ↦ curvatureKernelTimeZeroTrace q t y x v` against fields `f t` converging uniformly to `f₀`
converges to `⟪f₀ y, v⟫` as the terminal time `t` decreases to zero. -/
theorem tendsto_integral_inner_curvatureKernelTimeZeroTrace_of_skewAction (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    {f : ℝ → C(Torus2, OneFormVal E)} {f₀ : C(Torus2, OneFormVal E)}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 f₀)) (y : Torus2) (v : OneFormVal E) :
    Tendsto (fun t => ∫ x, inner ℝ (f t x) (curvatureKernelTimeZeroTrace q t y x v))
      (𝓝[>] 0) (𝓝 (inner ℝ (f₀ y) v)) :=
  tendsto_integral_inner_curvatureKernel_timeZeroTrace S act hskew hT
    hB.1 hq (K := curvatureKernelTimeZeroTrace q)
    (fun _ ht y' x' => tendsto_curvatureKernelTimeZeroTrace_of_skewAction
      S act hskew hB hq ht y' x') hf y v

/-- The positive-source Gaussian derivative bounds pass to the canonical time-zero trace.
For a skew Lie action, the Gaussian rate is common to all terminal orders. -/
theorem eventually_exists_curvatureKernelTimeZeroTrace_terminalWord_gaussian
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Icc 0 T) B →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
          IsCovHeatKernelCurv S act T B q →
          ∀ b ∈ Ioc 0 T, b ≤ 1 → ∀ (y x : Torus2) (w : List (Fin 2)), w.length = k →
            ENNReal.ofReal
                ‖covariantDerivativeKernelWord (oneFormAct act) (B b)
                  (curvatureKernelTimeZeroTrace q b y) w x‖ ≤
              ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 b *
              (1 + curvNorm S B (fun r => curvature S (B r)) 0 b k) ^ k *
              ENNReal.ofReal (b ^ (-((k : ℝ) + 2) / 2) *
                Real.exp (-(c * dist x y ^ 2 / b))) := by
  filter_upwards [exists_isCovHeatKernelCurv_terminalWord_gaussian_local S act hLie hskew]
    with C₀ hC₀
  obtain ⟨hC₀, c, hc, hbound⟩ := hC₀
  refine ⟨c, hc, fun k => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hbound k
  refine ⟨C, hC, ?_⟩
  intro T B hB q hq b hb hb₁ y x w hw
  obtain ⟨K, hK, hAgree, hTrace⟩ :=
    exists_closedSource_eq_curvatureKernelTimeZeroTrace S act hskew hB hq hb
  let a := b / 2
  have ha : 0 < a := half_pos hb.1
  have hab : a < b := half_lt_self hb.1
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  let D := oneFormAct act
  let F (r : ℝ) := curvature S (B r)
  let P := (1 + curvNorm S B F 0 b k) ^ k
  let G (d : ℝ) := d ^ (-((k : ℝ) + 2) / 2) * Real.exp (-(c * dist x y ^ 2 / d))
  let R (r : ℝ) := ENNReal.ofReal C * gronwallFactor C₀ F 0 b * P * ENNReal.ofReal (G (b - r))
  let L (r : ℝ) := covariantDerivativeKernelWord D (B b) (K r y) w x
  have hRow (r : ℝ) (hr : r ∈ Ioc 0 a) : ENNReal.ofReal ‖L r‖ ≤ R r := by
    have hLag : b - r ≤ 1 := (sub_le_self b hr.1.le).trans hb₁
    have h := hbound hB' hq hr.1 (hr.2.trans_lt hab) hb.2 hLag w hw y x
    rw [show L r = covariantDerivativeKernelWord D (B b) (q r y b) w x by
      dsimp only [L]
      rw [show K r y = q r y b from funext (hAgree r hr y)]]
    have hP : (1 + curvNorm S B F r b k) ^ k ≤ P := by
      dsimp only [P]
      gcongr
      exact curvNorm_mono_interval S B F hr.1.le le_rfl k
    exact h.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl
      (gronwallFactor_mono_interval hC₀ F hr.1.le le_rfl)) hP) le_rfl)
  have hLag : Tendsto (fun r : ℝ => b - r) (𝓝[Ioc 0 a] 0) (𝓝 b) := by
    have h : Continuous (fun r : ℝ => b - r) := continuous_const.sub continuous_id
    simpa only [sub_zero] using
      (h.continuousAt (x := 0)).continuousWithinAt (s := Ioc 0 a).tendsto
  have hExp : ContinuousAt (fun d : ℝ => -(c * dist x y ^ 2 / d)) b :=
    (continuousAt_const.div continuousAt_id hb.1.ne').neg
  have hG : ContinuousAt G b :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hb.1.ne')).mul
      (Real.continuous_exp.continuousAt.comp hExp)
  have hGb : 0 < G b := mul_pos (Real.rpow_pos_of_pos hb.1 _) (Real.exp_pos _)
  have hRlim : Tendsto R (𝓝[Ioc 0 a] 0) (𝓝 (R 0)) := by
    simpa only [R, sub_zero, Function.comp_apply] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C * gronwallFactor C₀ F 0 b * P)
        ((ENNReal.continuous_ofReal.tendsto (G b)).comp (hG.tendsto.comp hLag))
        (Or.inl (ENNReal.ofReal_pos.mpr hGb).ne')
  have hA : ContDiff ℝ (⊤ : ℕ∞) (B b ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) hB.1 ⟨hb.1.le, hb.2⟩
  obtain ⟨η, hη⟩ := torusProj_surjective y
  have hSlice : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K p.1 y (torusProj p.2)) (Icc 0 a ×ˢ univ) := by
    rw [← hη]
    exact hK.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have hApply (r : ℝ) (hr : r ∈ Icc 0 a) (v : OneFormVal E) :
      L r v = covariantDerivativeWord D (B b) (fun z => K r y z v) w x :=
    covariantDerivativeKernelWord_apply_of_contDiff D hA
      (contDiff_torusLift_slice (f := fun r => K r y) hSlice hr) w x v
  have hConst : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => B b (torusProj p.2)) (Icc 0 a ×ˢ univ) :=
    (hA.comp contDiff_snd).contDiffOn
  have hNear : NeBot (𝓝[Ioc 0 a] (0 : ℝ)) := by
    rw [nhdsWithin_Ioc_eq_nhdsGT ha]
    infer_instance
  have hColumn (v : OneFormVal E) : ENNReal.ofReal ‖L 0 v‖ ≤ R 0 * ENNReal.ofReal ‖v‖ := by
    let u (r : ℝ) (z : Torus2) := K r y z v
    have hu : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2)) (Icc 0 a ×ˢ univ) :=
      hSlice.clm_apply contDiffOn_const
    have hWord := contDiffOn_covariantDerivativeWord D ha (B := fun _ => B b) (u := u) hConst hu w
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hCont : ContinuousOn (fun r => covariantDerivativeWord D (B b) (u r) w (torusProj ξ))
        (Icc 0 a) := hWord.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr, mem_univ _⟩)
    have hLim := (hCont 0 ⟨le_rfl, ha.le⟩).tendsto.mono_left
      (nhdsWithin_mono _ Ioc_subset_Icc_self)
    rw [hApply 0 ⟨le_rfl, ha.le⟩ v]
    refine le_of_tendsto_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLim.norm)
      (ENNReal.Tendsto.mul_const hRlim (Or.inr ENNReal.ofReal_ne_top)) ?_
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc 0 a)] with r hr
    change ENNReal.ofReal ‖covariantDerivativeWord D (B b) (fun z => K r y z v) w
      (torusProj ξ)‖ ≤ R r * ENNReal.ofReal ‖v‖
    rw [← hApply r (Ioc_subset_Icc_self hr) v]
    have h := ENNReal.ofReal_le_ofReal ((L r).le_opNorm v)
    rw [ENNReal.ofReal_mul (norm_nonneg (L r))] at h
    exact h.trans (mul_le_mul' (hRow r hr) le_rfl)
  have hK₀ : curvatureKernelTimeZeroTrace q b y = K 0 y := funext fun z => (hTrace y z).2
  rw [hK₀]
  suffices h : ENNReal.ofReal ‖L 0‖ ≤ R 0 by
    simpa only [L, R, F, P, G, sub_zero] using h
  by_cases hR : R 0 = ⊤
  · rw [hR]
    exact le_top
  rw [← ENNReal.ofReal_toReal hR]
  apply ENNReal.ofReal_le_ofReal
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun v => ?_
  have hv := hColumn v
  rw [← ENNReal.ofReal_toReal hR, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hv
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hv

end SkewAction

/-- The base-zero adjoint kernel is the right limit of the positive-source adjoint kernel. -/
theorem tendsto_curvatureKernelTimeZeroTrace (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {t : ℝ} (ht : t ∈ Ioc 0 T) (y x : Torus2) :
    Tendsto (fun r => q r y t x) (𝓝[>] 0) (𝓝 (curvatureKernelTimeZeroTrace q t y x)) :=
  tendsto_curvatureKernelTimeZeroTrace_of_skewAction S S.bracket S.inner_bracket_left
    hB hq ht y x

/-- The base-zero adjoint kernel is jointly smooth in its two spatial variables. -/
theorem contDiff_curvatureKernelTimeZeroTrace (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      curvatureKernelTimeZeroTrace q t (torusProj p.1) (torusProj p.2)) :=
  contDiff_curvatureKernelTimeZeroTrace_of_skewAction S S.bracket S.inner_bracket_left
    hB hq ht

/-- The base-zero adjoint kernel composes across each positive intermediate time. -/
theorem curvatureKernelTimeZeroTrace_eq_integral_comp (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {m t : ℝ} (hm : 0 < m) (hmt : m < t)
    (ht : t ≤ T) (y x : Torus2) :
    curvatureKernelTimeZeroTrace q t y x =
      ∫ z, (q m z t x).comp (curvatureKernelTimeZeroTrace q m y z) :=
  curvatureKernelTimeZeroTrace_eq_integral_comp_of_skewAction S S.bracket S.inner_bracket_left
    hB hq hm hmt ht y x

/-- Each column of the base-zero adjoint kernel solves the curvature heat equation
on positive slabs. -/
theorem isClassicalSolOn_curvatureKernelTimeZeroTrace_column (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ T) (y : Torus2) (w : OneFormVal 𝔤) :
    IsClassicalSolOn (fun r => covLapCurv S S.bracket (B r)) (Icc a b)
      (fun r z => curvatureKernelTimeZeroTrace q r y z w) :=
  isClassicalSolOn_curvatureKernelTimeZeroTrace_column_of_skewAction
    S S.bracket S.inner_bracket_left hB hq ha hab hb y w

/-- The base-zero adjoint kernel has the weak initial trace against uniformly
converging tests. -/
theorem tendsto_integral_inner_curvatureKernelTimeZeroTrace (S : YMHSetting n 𝔤 V)
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {f : ℝ → C(Torus2, OneFormVal 𝔤)} {f₀ : C(Torus2, OneFormVal 𝔤)}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 f₀)) (y : Torus2) (v : OneFormVal 𝔤) :
    Tendsto (fun t => ∫ x, inner ℝ (f t x) (curvatureKernelTimeZeroTrace q t y x v))
      (𝓝[>] 0) (𝓝 (inner ℝ (f₀ y) v)) :=
  tendsto_integral_inner_curvatureKernelTimeZeroTrace_of_skewAction S S.bracket S.inner_bracket_left
    hT hB hq hf y v

end YangMillsGlobal.Proofs
