/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Prod
public import YangMillsGlobal.Frozen.Setting.TorusProj

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Smooth test functions on the slab

Internal helpers for #107, for the duality step in `Yang-Mills_Global.tex` L12481–12486.
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace YangMillsGlobal

/-- Internal (L12481–12485, the test class lies in `L²` of the slab). A continuous `h` on
`ℝ × 𝕋²` is in `L²((a, σ] × 𝕋²)`: it is bounded on the compact closure `[a, σ] × 𝕋²` and the slab
has finite measure (`isFiniteMeasure_restrict_fst_preimage_Ioc`). -/
theorem memLp_two_restrict_fst_preimage_Ioc_of_continuous {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (a σ : ℝ) {h : ℝ × Torus2 → Y}
    (hh : Continuous h) :
    MemLp h 2 ((volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioc a σ)) := by
  let μ := (volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioc a σ)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict_fst_preimage_Ioc a σ
  have hK : IsCompact (Icc a σ ×ˢ (univ : Set Torus2)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
  refine MemLp.of_bound hh.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with z hz
  exact hC z ⟨Ioc_subset_Icc_self hz, mem_univ _⟩

private theorem exists_smooth_lift_uniform_approx_on_slab {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] {g : ℝ × Torus2 → Y} (hg : Continuous g)
    (a σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℝ × Torus2 → Y, Continuous G ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => G (p.1, torusProj p.2)) ∧
      ∀ z : ℝ × Torus2, z.1 ∈ Icc a σ → ‖G z - g z‖ ≤ ε := by
  classical
  let A : Subalgebra ℝ C(ℝ × Torus2, ℝ) :=
    { carrier := {f | ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (Fin 2 → ℝ) => f (p.1, torusProj p.2))}
      mul_mem' := by
        intro f g hf hg
        simp only [mem_ofPred_eq, ContinuousMap.coe_mul, Pi.mul_apply] at *
        exact hf.mul hg
      add_mem' := by
        intro f g hf hg
        simp only [mem_ofPred_eq, ContinuousMap.coe_add, Pi.add_apply] at *
        exact hf.add hg
      algebraMap_mem' := fun r => by
        change ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × (Fin 2 → ℝ) => algebraMap ℝ ℝ r)
        exact contDiff_const }
  have hA : A.SeparatesPoints := by
    intro p q hpq
    by_contra h
    have heq (f : C(ℝ × Torus2, ℝ)) (hf : f ∈ A) : f p = f q := by
      by_contra hne
      exact h ⟨f, ⟨f, hf, rfl⟩, hne⟩
    apply hpq
    have htime : p.1 = q.1 := heq ⟨Prod.fst, continuous_fst⟩ (by
      change ContDiff ℝ (⊤ : ℕ∞) (Prod.fst : ℝ × (Fin 2 → ℝ) → ℝ)
      exact contDiff_fst)
    refine Prod.ext htime (funext fun i => ?_)
    have hc := heq ⟨fun z => Real.Angle.cos (z.2 i),
      Real.Angle.continuous_cos.comp ((continuous_apply i).comp continuous_snd)⟩
      (by
        change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => Real.cos (z.2 i))
        exact Real.contDiff_cos.comp ((contDiff_apply ℝ _ i).comp contDiff_snd))
    have hs := heq ⟨fun z => Real.Angle.sin (z.2 i),
      Real.Angle.continuous_sin.comp ((continuous_apply i).comp continuous_snd)⟩
      (by
        change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => Real.sin (z.2 i))
        exact Real.contDiff_sin.comp ((contDiff_apply ℝ _ i).comp contDiff_snd))
    obtain ⟨x, hx⟩ := torusProj_surjective p.2
    obtain ⟨y, hy⟩ := torusProj_surjective q.2
    change Real.Angle.cos (p.2 i) = Real.Angle.cos (q.2 i) at hc
    change Real.Angle.sin (p.2 i) = Real.Angle.sin (q.2 i) at hs
    rw [← hx, ← hy] at hc hs ⊢
    exact Real.Angle.cos_sin_inj hc hs
  let N := Module.finrank ℝ Y
  let e := stdOrthonormalBasis ℝ Y
  let η := ε / ((N : ℝ) + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hK : IsCompact (Icc a σ ×ˢ (univ : Set Torus2)) := isCompact_Icc.prod isCompact_univ
  have happrox (i : Fin N) : ∃ F ∈ A, ∀ z ∈ Icc a σ ×ˢ (univ : Set Torus2),
      ‖(F : C(ℝ × Torus2, ℝ)) z - inner ℝ (e i) (g z)‖ < η :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hA
      ⟨fun z => inner ℝ (e i) (g z), (innerSL ℝ (e i)).continuous.comp hg⟩ hK hη
  choose F hFA hF using happrox
  refine ⟨fun z => ∑ i, F i z • e i,
    continuous_finsetSum _ (fun i _ => (F i).continuous.smul continuous_const),
    ContDiff.sum (fun i _ => ContDiff.smul (hFA i) contDiff_const), ?_⟩
  intro z hz
  rw [← e.sum_repr' (g z), ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  calc
    _ ≤ ∑ i, ‖(F i z - inner ℝ (e i) (g z)) • e i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, η := Finset.sum_le_sum fun i _ => by
      simpa only [norm_smul, e.orthonormal.norm_eq_one i, mul_one] using
        (hF i z ⟨hz, mem_univ _⟩).le
    _ ≤ ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        (N : ℝ) * η ≤ ((N : ℝ) + 1) * η :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
        _ = ε := by dsimp [η]; field_simp

private theorem exists_smooth_time_cutoff_on_slab (a σ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ t, χ t ∈ Icc 0 1) ∧
      (∀ t ∉ Icc (a + δ / 2) (σ - δ / 2), χ t = 0) ∧
      ∀ t ∈ Icc (a + δ) (σ - δ), χ t = 1 := by
  have hsub : Icc (a + δ) (σ - δ) ⊆ Ioo (a + δ / 2) (σ - δ / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨χ, hχ, hrange, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff isOpen_Ioo isClosed_Icc hsub
  refine ⟨χ, hχ, fun t => hrange (mem_range_self t), ?_, fun t ht => (hone t).1 ht⟩
  intro t ht
  rw [← Function.notMem_support, hsupp]
  exact fun ht' => ht (Ioo_subset_Icc_self ht')

private theorem ae_mem_open_test_slab (a σ : ℝ) :
    ∀ᵐ z : ℝ × Torus2 ∂(volume.restrict (Prod.fst ⁻¹' Ioc a σ)), z.1 ∈ Ioo a σ := by
  have hnull : ∀ᵐ z : ℝ × Torus2 ∂volume, z.1 ≠ σ := by
    apply ae_iff.2
    rw [show {z : ℝ × Torus2 | ¬ z.1 ≠ σ} = {σ} ×ˢ (univ : Set Torus2) by ext z; simp]
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst),
    ae_restrict_of_ae hnull] with z (hz : z.1 ∈ Ioc a σ) hne
  exact ⟨hz.1, lt_of_le_of_ne hz.2 hne⟩

private theorem tendsto_toLp_two_of_ae_tendsto_of_norm_le {α Y : Type*} [MeasurableSpace α]
    [NormedAddCommGroup Y] {μ : Measure α} [IsFiniteMeasure μ] {F : ℕ → α → Y} {g : α → Y}
    (hF : ∀ n, MemLp (F n) 2 μ) (hg : MemLp g 2 μ) {C : ℝ}
    (hbound : ∀ n, ∀ᵐ z ∂μ, ‖F n z‖ ≤ C)
    (hlim : ∀ᵐ z ∂μ, Tendsto (fun n => F n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hg.toLp g)) := by
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hp' : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hb : MemLp (fun _ : α => C) 2 μ := memLp_const _
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) μ := (hF n).aestronglyMeasurable
  have hui : UnifIntegrable F 2 μ := by
    refine unifIntegrable_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hδbound⟩ := unifIntegrable_iff.1 (unifIntegrable_const (ι := ℕ) hp hp' hb) ε hε
    refine ⟨δ, hδ, fun n s hs => ?_⟩
    exact (eLpNorm_mono_ae_real (hmeas n).restrict
      ((hbound n).filter_mono ae_restrict_le)).trans (hδbound n s hs)
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF g hg).2
    (tendsto_Lp_finite_of_tendsto_ae hp hp' hmeas hg hui hlim)

/-- Internal (L12481–12485, density of the smooth test class in `L²((a, σ] × 𝕋²; Y)`), in the
form taken by `integral_sum_norm_sq_le_finrank_mul_of_dense` and
`IsCylindricalWiener.integral_sq_norm_clm_le_finrank_mul_of_pathwise_tendsto_from`. Route: by
`dense_boundedContinuous_Lp_two` it suffices to approximate a bounded continuous `g`. By
Stone–Weierstrass on the compact slab `[a, σ] × 𝕋²`, component-wise in a basis of `Y`, for the
subalgebra of functions with a C^∞ lift (it contains `s`, `cos xᵢ`, `sin xᵢ`, which separate
points), approximate `g` uniformly by such `G`. Multiply by a smooth time cutoff `χ_δ` (support
in `[a + δ/2, σ − δ/2]`, `1` on `[a + δ, σ − δ]`); then `χ_δ G` is in the class, is uniformly
bounded, and converges to `g` almost everywhere on the slab as `δ ↓ 0` and the uniform error
`↓ 0`, so it converges in `L²` on the finite slab (Vitali). The same argument covers `σ ≤ a`,
where the restricted measure is zero. -/
theorem dense_contDiff_timeSupport_Lp_two (a σ : ℝ) (Y : Type*) [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] :
    Dense {f : Lp Y 2 ((volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioc a σ)) |
      ∃ h ∈ {h : ℝ × Torus2 → Y |
          ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => h (p.1, torusProj p.2)) ∧
            ∃ c d : ℝ, a < c ∧ d < σ ∧ ∀ z : ℝ × Torus2, z.1 ∉ Icc c d → h z = 0},
        (f : ℝ × Torus2 → Y) =ᵐ[(volume : Measure (ℝ × Torus2)).restrict
          (Prod.fst ⁻¹' Ioc a σ)] h} := by
  classical
  let μ := (volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioc a σ)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict_fst_preimage_Ioc a σ
  intro f
  refine (dense_boundedContinuous_Lp_two μ Y).induction ?_ isClosed_closure f
  rintro f ⟨_, ⟨g, rfl⟩, hfg⟩
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ_le (n : ℕ) : δ n ≤ 1 := by
    dsimp [δ]
    exact div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose χ hχ hχ_range hχ_zero hχ_one using
    fun n => exists_smooth_time_cutoff_on_slab a σ (hδ n)
  choose G hG_cont hG_smooth hG_err using
    fun n => exists_smooth_lift_uniform_approx_on_slab g.continuous a σ (hδ n)
  let H (n : ℕ) (z : ℝ × Torus2) : Y := χ n z.1 • G n z
  have hH (n : ℕ) : MemLp (H n) 2 μ :=
    memLp_two_restrict_fst_preimage_Ioc_of_continuous a σ
      (((hχ n).continuous.comp continuous_fst).smul (hG_cont n))
  have hg : MemLp (g : ℝ × Torus2 → Y) 2 μ :=
    memLp_two_restrict_fst_preimage_Ioc_of_continuous a σ g.continuous
  have hbound (n : ℕ) : ∀ᵐ z ∂μ, ‖H n z‖ ≤ ‖g‖ + 1 := by
    filter_upwards [ae_mem_open_test_slab a σ] with z hz
    have hχ_le : ‖χ n z.1‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (hχ_range n z.1).1]
      exact (hχ_range n z.1).2
    calc
      ‖H n z‖ = ‖χ n z.1‖ * ‖G n z‖ := norm_smul _ _
      _ ≤ ‖G n z‖ := mul_le_of_le_one_left (norm_nonneg _) hχ_le
      _ ≤ ‖G n z - g z‖ + ‖g z‖ := norm_le_norm_sub_add _ _
      _ ≤ ‖g‖ + 1 := by
        linarith [hG_err n z (Ioo_subset_Icc_self hz), hδ_le n, g.norm_coe_le_norm z]
  have hlim : Tendsto (fun n => (hH n).toLp (H n)) atTop (𝓝 (hg.toLp g)) := by
    refine tendsto_toLp_two_of_ae_tendsto_of_norm_le hH hg hbound ?_
    filter_upwards [ae_mem_open_test_slab a σ] with z hz
    apply tendsto_iff_norm_sub_tendsto_zero.2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hδ_lim
    have hsmall : ∀ᶠ n in atTop, δ n < min (z.1 - a) (σ - z.1) :=
      hδ_lim.eventually (Iio_mem_nhds (lt_min (sub_pos.mpr hz.1) (sub_pos.mpr hz.2)))
    filter_upwards [hsmall] with n hn
    have hinterval : z.1 ∈ Icc (a + δ n) (σ - δ n) :=
      ⟨by linarith [lt_of_lt_of_le hn (min_le_left _ _)],
        by linarith [lt_of_lt_of_le hn (min_le_right _ _)]⟩
    simpa only [H, hχ_one n z.1 hinterval, one_smul] using
      hG_err n z (Ioo_subset_Icc_self hz)
  rw [show f = hg.toLp g from Lp.ext (hfg.trans hg.coeFn_toLp.symm)]
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  refine ⟨H n, ⟨?_, a + δ n / 2, σ - δ n / 2, ?_, ?_, ?_⟩, (hH n).coeFn_toLp⟩
  · exact ((hχ n).comp contDiff_fst).smul (hG_smooth n)
  · linarith [hδ n]
  · linarith [hδ n]
  · intro z hz
    simp only [H, hχ_zero n z.1 hz, zero_smul]

end YangMillsGlobal
