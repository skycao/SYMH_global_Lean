/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalScalarTimeIntegral
public import YangMillsGlobal.Frozen.SYMHEps.NoiseConn
public import YangMillsGlobal.Stochastic.SecondChaosMoments
public import YangMillsGlobal.Stochastic.CurvatureTensorWick

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Basic
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability

/-! # The two projected Wiener integrals on the original noise carrier -/

public section

open ENNReal Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace YangMillsGlobal

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem compLpL_cylindricalIntervalIntegrandLp
    (L : E →L[ℝ] F) {n : ℕ} (s t : Fin n → ℝ≥0) (φ : Fin n → testFunctions) (v : Fin n → E) :
    L.compLpL 2 (volume : Measure (ℝ × Torus2)) (cylindricalIntervalIntegrandLp s t φ v) =
      cylindricalIntervalIntegrandLp s t φ (L ∘ v) := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (cylindricalIntervalIntegrandLp s t φ v),
    (memLp_cylindricalIntervalIntegrand s t φ v).coeFn_toLp,
    (memLp_cylindricalIntervalIntegrand s t φ (L ∘ v)).coeFn_toLp] with z hz h₁ h₂
  rw [hz, show cylindricalIntervalIntegrandLp s t φ v z = _ from h₁,
    show cylindricalIntervalIntegrandLp s t φ (L ∘ v) z = _ from h₂]
  simp only [cylindricalIntervalIntegrand, map_sum, map_smul, Function.comp_apply]

theorem compLpL_mem_cylindricalIntervalClosure (L : E →L[ℝ] F)
    (a : cylindricalIntervalClosure E) :
    L.compLpL 2 (volume : Measure (ℝ × Torus2))
      (a : Lp E 2 (volume : Measure (ℝ × Torus2))) ∈ cylindricalIntervalClosure F := by
  have hSub : (cylindricalIntervalSteps E : Set (Lp E 2 (volume : Measure (ℝ × Torus2)))) ⊆
      (L.compLpL 2 (volume : Measure (ℝ × Torus2))) ⁻¹'
        (cylindricalIntervalClosure F : Set (Lp F 2 (volume : Measure (ℝ × Torus2)))) := by
    rintro _ ⟨n, s, t, φ, v, hst, rfl⟩
    change L.compLpL 2 (volume : Measure (ℝ × Torus2)) (cylindricalIntervalIntegrandLp s t φ v) ∈
      cylindricalIntervalClosure F
    rw [compLpL_cylindricalIntervalIntegrandLp]
    exact (cylindricalIntervalSteps F).le_topologicalClosure
      (cylindricalIntervalIntegrandLp_mem_steps hst φ (L ∘ v))
  have hClosed : IsClosed ((L.compLpL 2 (volume : Measure (ℝ × Torus2))) ⁻¹'
      (cylindricalIntervalClosure F : Set (Lp F 2 (volume : Measure (ℝ × Torus2))))) :=
    (cylindricalIntervalSteps F).isClosed_topologicalClosure.preimage
      (L.compLpL 2 (volume : Measure (ℝ × Torus2))).continuous
  have ha : (a : Lp E 2 (volume : Measure (ℝ × Torus2))) ∈
      closure (cylindricalIntervalSteps E : Set (Lp E 2 (volume : Measure (ℝ × Torus2)))) := by
    rw [← Submodule.topologicalClosure_coe]
    exact a.property
  exact closure_minimal hSub hClosed ha

/-- An isometry of the coefficient space acts on the actual closed Wiener rows. -/
@[expose] noncomputable def cylindricalIntervalClosureMap (I : E →ₗᵢ[ℝ] F) :
    cylindricalIntervalClosure E →ₗᵢ[ℝ] cylindricalIntervalClosure F where
  toLinearMap :=
    ((I.toContinuousLinearMap.compLpL 2 (volume : Measure (ℝ × Torus2))).toLinearMap.comp
      (cylindricalIntervalClosure E).subtype).codRestrict (cylindricalIntervalClosure F)
        (compLpL_mem_cylindricalIntervalClosure I.toContinuousLinearMap)
  norm_map' a := by
    let f : Lp E 2 (volume : Measure (ℝ × Torus2)) := a
    let L := I.toContinuousLinearMap
    change ‖L.compLpL 2 (volume : Measure (ℝ × Torus2)) f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable f)
    filter_upwards [L.coeFn_compLpL f] with z hz
    rw [hz]
    exact I.norm_map _

/-- The embedding acts on the given time-space representative pointwise almost everywhere. -/
theorem coeFn_cylindricalIntervalClosureMap (I : E →ₗᵢ[ℝ] F) (a : cylindricalIntervalClosure E) :
    (cylindricalIntervalClosureMap I a : Lp F 2 (volume : Measure (ℝ × Torus2)))
      =ᵐ[(volume : Measure (ℝ × Torus2))]
      fun z => I ((a : Lp E 2 (volume : Measure (ℝ × Torus2))) z) :=
  I.toContinuousLinearMap.coeFn_compLpL _

theorem ae_cylindricalIntervalClosureMap_zero (I : E →ₗᵢ[ℝ] F)
    (a : cylindricalIntervalClosure E) (S : ℝ × Torus2 → Prop)
    (ha : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      S z → (a : Lp E 2 (volume : Measure (ℝ × Torus2))) z = 0) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)), S z →
      (cylindricalIntervalClosureMap I a : Lp F 2 (volume : Measure (ℝ × Torus2))) z = 0 := by
  filter_upwards [ha, coeFn_cylindricalIntervalClosureMap I a] with z hz he hS
  rw [he, hz hS, map_zero]

/-- Projecting the noise and embedding the deterministic test give the same stochastic integral
when their path pairings agree on the frozen smooth tests. -/
theorem IsCylindricalWiener.cylindricalIntegration_closureMap_of_pairing
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ → TestDual F} {U : Ω → ℝ → TestDual E}
    (hW : IsCylindricalWiener 𝓕 P W) (hU : IsCylindricalWiener 𝓕 P U)
    (I : E →ₗᵢ[ℝ] F)
    (hPair : ∀ ω (t : ℝ≥0) φ v, inner ℝ (U ω t φ) v = inner ℝ (W ω t φ) (I v))
    (a : cylindricalIntervalClosure E) :
    hW.cylindricalIntegration (cylindricalIntervalClosureMap I a) =
      hU.cylindricalIntegration a := by
  refine denseRange_cylindricalIntervalStepsInclusion.induction ?_
    (isClosed_eq
      (hW.cylindricalIntegration.continuous.comp (cylindricalIntervalClosureMap I).continuous)
      hU.cylindricalIntegration.continuous) a
  rintro _ ⟨⟨f, hf⟩, rfl⟩
  obtain ⟨n, s, t, φ, v, hst, rfl⟩ := hf
  have he : cylindricalIntervalClosureMap I (cylindricalIntervalStepsInclusion
      ⟨cylindricalIntervalIntegrandLp s t φ v, cylindricalIntervalIntegrandLp_mem_steps hst φ v⟩) =
      cylindricalIntervalStepsInclusion
        ⟨cylindricalIntervalIntegrandLp s t φ (I ∘ v),
          cylindricalIntervalIntegrandLp_mem_steps hst φ (I ∘ v)⟩ := by
    apply Subtype.ext
    exact compLpL_cylindricalIntervalIntegrandLp I.toContinuousLinearMap s t φ v
  rw [he, hW.cylindricalIntegration_apply_intervals hst φ (I ∘ v),
    hU.cylindricalIntegration_apply_intervals hst φ v]
  apply Lp.ext
  filter_upwards [(hW.memLp_two_integral_sq_cylindricalIntervalIntegral hst φ (I ∘ v)).1.coeFn_toLp,
    (hU.memLp_two_integral_sq_cylindricalIntervalIntegral hst φ v).1.coeFn_toLp] with ω h₁ h₂
  change (hW.cylindricalIntervalIntegralLp hst φ (I ∘ v)) ω =
    (hU.cylindricalIntervalIntegralLp hst φ v) ω
  rw [show (hW.cylindricalIntervalIntegralLp hst φ (I ∘ v)) ω = _ from h₁,
    show (hU.cylindricalIntervalIntegralLp hst φ v) ω = _ from h₂]
  simp only [Function.comp_apply, cylindricalIntervalIntegral, testedWienerPath, hPair]

section NoiseComponents

variable {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Embed a connection-valued test by adding a zero Higgs component. -/
@[expose] noncomputable def connectionNoiseEmbedding : OneFormVal 𝔤 →ₗᵢ[ℝ] NoiseSpace 𝔤 V where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (OneFormVal 𝔤 × V)).symm.toLinearMap.comp
    (LinearMap.inl ℝ (OneFormVal 𝔤) V)
  norm_map' x := WithLp.norm_toLp_fst 2 (OneFormVal 𝔤) V x

/-- Embed a Higgs-valued test by adding a zero connection component. -/
@[expose] noncomputable def higgsNoiseEmbedding : V →ₗᵢ[ℝ] NoiseSpace 𝔤 V where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (OneFormVal 𝔤 × V)).symm.toLinearMap.comp
    (LinearMap.inr ℝ (OneFormVal 𝔤) V)
  norm_map' x := WithLp.norm_toLp_snd 2 (OneFormVal 𝔤) V x

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
theorem inner_cylindricalIntervalClosureMap_connection_higgs
    (a : cylindricalIntervalClosure (OneFormVal 𝔤)) (b : cylindricalIntervalClosure V) :
    inner ℝ (cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) a)
      (cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) b) = 0 := by
  change inner ℝ
    (cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) a :
      Lp (NoiseSpace 𝔤 V) 2 (volume : Measure (ℝ × Torus2)))
    (cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) b :
      Lp (NoiseSpace 𝔤 V) 2 (volume : Measure (ℝ × Torus2))) = 0
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [coeFn_cylindricalIntervalClosureMap
      (connectionNoiseEmbedding (V := V)) a,
    coeFn_cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) b] with z ha hb
  rw [ha, hb, WithLp.prod_inner_apply]
  change inner ℝ ((a : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) z) 0 +
    inner ℝ 0 ((b : Lp V 2 (volume : Measure (ℝ × Torus2))) z) = 0
  simp only [inner_zero_right, inner_zero_left, add_zero]

section NoiseProjection

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

omit [IsProbabilityMeasure P] in
/-- The frozen connection projection is a cylindrical Wiener process on the same filtered space. -/
theorem IsCylindricalWiener.noiseConn (hW : IsCylindricalWiener 𝓕 P w) :
    IsCylindricalWiener 𝓕 P (fun ω t => YangMillsGlobal.noiseConn (w ω t)) := by
  let π : NoiseSpace 𝔤 V →ₗ[ℝ] OneFormVal 𝔤 := WithLp.fstₗ 2 ℝ (OneFormVal 𝔤) V
  let I := connectionNoiseEmbedding (𝔤 := 𝔤) (V := V)
  have hπ (d : TestDual (NoiseSpace 𝔤 V)) (φ : testFunctions) :
      YangMillsGlobal.noiseConn d φ = π (d φ) := rfl
  have hCont : Continuous π := WithLp.continuous_fst 2 (OneFormVal 𝔤) V
  let : MeasurableSpace (NoiseSpace 𝔤 V) := borel (NoiseSpace 𝔤 V)
  let : BorelSpace (NoiseSpace 𝔤 V) := ⟨rfl⟩
  let : MeasurableSpace (OneFormVal 𝔤) := borel (OneFormVal 𝔤)
  let : BorelSpace (OneFormVal 𝔤) := ⟨rfl⟩
  have hMeas : Measurable π := hCont.measurable
  constructor
  · intro ω T
    obtain ⟨k, C, hC⟩ := hW.isDistribution ω T
    exact ⟨k, C, fun t ht φ => (WithLp.norm_fst_le (OneFormVal 𝔤) (w ω t φ)).trans (hC t ht φ)⟩
  · intro ω
    ext φ
    simp only [hπ, hW.zero, LinearMap.zero_apply, map_zero]
  · intro ω φ
    simpa only [hπ, Function.comp_def] using hCont.comp (hW.continuous ω φ)
  · intro t φ
    simpa only [hπ, Function.comp_def] using hMeas.comp (hW.adapted t φ)
  · intro s t hst m φ v
    have hpair (x : NoiseSpace 𝔤 V) (y : OneFormVal 𝔤) :
        inner ℝ (π x) y = inner ℝ x (I y) := by
      rw [WithLp.prod_inner_apply]
      change _ = inner ℝ (π x) y + inner ℝ x.snd (0 : V)
      rw [inner_zero_right, add_zero]
    simp_rw [hπ, ← map_sub, hpair]
    rw [hW.gaussian s t hst]
    congr 3
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hsum : (∑ i, (φ i : Torus2 → ℝ) x • I (v i)) =
        I (∑ i, (φ i : Torus2 → ℝ) x • v i) := by
      simp only [map_sum, map_smul]
    change ‖∑ i, (φ i : Torus2 → ℝ) x • I (v i)‖ ^ 2 =
      ‖∑ i, (φ i : Torus2 → ℝ) x • v i‖ ^ 2
    rw [hsum, I.norm_map]
  · intro s t hst
    apply indep_of_indep_of_le_left (hW.indep s t hst)
    refine iSup_le fun φ => ?_
    let m (ψ : testFunctions) : MeasurableSpace Ω :=
      (borel (NoiseSpace 𝔤 V)).comap (fun ω => w ω t ψ - w ω s ψ)
    have hφ : Measurable[⨆ ψ, m ψ, borel (NoiseSpace 𝔤 V)]
        (fun ω => w ω t φ - w ω s φ) :=
      measurable_iff_comap_le.2 (le_iSup m φ)
    refine measurable_iff_comap_le.1 ?_
    simpa only [hπ, ← map_sub, Function.comp_def] using hMeas.comp hφ

theorem IsCylindricalWiener.cylindricalIntegration_connectionEmbedding
    (hW : IsCylindricalWiener 𝓕 P w) (a : cylindricalIntervalClosure (OneFormVal 𝔤)) :
    hW.cylindricalIntegration (cylindricalIntervalClosureMap
      (connectionNoiseEmbedding (V := V)) a) = hW.noiseConn.cylindricalIntegration a := by
  apply hW.cylindricalIntegration_closureMap_of_pairing hW.noiseConn
  intro ω t φ v
  rw [WithLp.prod_inner_apply]
  change inner ℝ (w ω t φ).fst v =
    inner ℝ (w ω t φ).fst v + inner ℝ (w ω t φ).snd (0 : V)
  rw [inner_zero_right, add_zero]

theorem IsCylindricalWiener.cylindricalIntegration_higgsEmbedding
    (hW : IsCylindricalWiener 𝓕 P w) (b : cylindricalIntervalClosure V) :
    hW.cylindricalIntegration (cylindricalIntervalClosureMap
      (higgsNoiseEmbedding (𝔤 := 𝔤)) b) = hW.noiseHiggs.cylindricalIntegration b := by
  apply hW.cylindricalIntegration_closureMap_of_pairing hW.noiseHiggs
  intro ω t φ v
  rw [WithLp.prod_inner_apply]
  change inner ℝ (w ω t φ).snd v =
    inner ℝ (w ω t φ).fst (0 : OneFormVal 𝔤) + inner ℝ (w ω t φ).snd v
  rw [inner_zero_right, zero_add]

/-- The cross covariance for the two actual projections vanishes for any closed Wiener rows. -/
theorem IsCylindricalWiener.integral_mul_cylindricalIntegration_connection_higgs
    (hW : IsCylindricalWiener 𝓕 P w)
    (a : cylindricalIntervalClosure (OneFormVal 𝔤)) (b : cylindricalIntervalClosure V) :
    (∫ ω, hW.noiseConn.cylindricalIntegration a ω * hW.noiseHiggs.cylindricalIntegration b ω ∂P) =
      0 := by
  rw [← hW.cylindricalIntegration_connectionEmbedding,
    ← hW.cylindricalIntegration_higgsEmbedding, hW.integral_mul_cylindricalIntegration]
  exact inner_cylindricalIntervalClosureMap_connection_higgs a b

/-- The mixed Wick pair on the original noise is the product of its two projected integrals. -/
theorem IsCylindricalWiener.ae_centeredPairLp_connection_higgs
    (hW : IsCylindricalWiener 𝓕 P w)
    (a : cylindricalIntervalClosure (OneFormVal 𝔤)) (b : cylindricalIntervalClosure V) :
    (hW.centeredPairLp (cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) a)
      (cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) b) : Ω → ℝ) =ᵐ[P]
      fun ω => hW.noiseConn.cylindricalIntegration a ω *
        hW.noiseHiggs.cylindricalIntegration b ω := by
  filter_upwards [hW.ae_centeredPairLp
    (cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) a)
    (cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) b)] with ω hω
  rw [hω, hW.cylindricalIntegration_connectionEmbedding,
    hW.cylindricalIntegration_higgsEmbedding, inner_cylindricalIntervalClosureMap_connection_higgs,
    sub_zero]

end NoiseProjection

end NoiseComponents


section MixedTensor

variable {𝔤 V A Ω : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
  [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace (OneFormVal 𝔤 ⊗[ℝ] V)] [BorelSpace (OneFormVal 𝔤 ⊗[ℝ] V)]
  [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A] [CompactSpace A]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The mixed tensor of the two genuine projected cylindrical integrals
is a jointly measurable Wick product with zero centering tensor. -/
theorem IsCylindricalWiener.exists_measurable_connectionHiggsTensorWick_family_of_continuous
    (hW : IsCylindricalWiener 𝓕 P w)
    (F : A → Fin (Module.finrank ℝ (OneFormVal 𝔤)) → cylindricalIntervalClosure (OneFormVal 𝔤))
    (G : A → Fin (Module.finrank ℝ V) → cylindricalIntervalClosure V)
    (hF : ∀ i, Continuous (fun a => F a i)) (hG : ∀ i, Continuous (fun a => G a i)) :
    let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
    let f := stdOrthonormalBasis ℝ V
    ∃ (X : A × Ω → OneFormVal 𝔤) (Z : A × Ω → V) (Q : A × Ω → OneFormVal 𝔤 ⊗[ℝ] V),
      Measurable X ∧ Measurable Z ∧ Measurable Q ∧
      (∀ a, (fun ω => X (a, ω)) =ᵐ[P] hW.noiseConn.cylindricalVectorIntegral (F a)) ∧
      (∀ a, (fun ω => Z (a, ω)) =ᵐ[P] hW.noiseHiggs.cylindricalVectorIntegral (G a)) ∧
      (∀ a, Integrable (fun ω => X (a, ω) ⊗ₜ[ℝ] Z (a, ω)) P) ∧
      (∀ a, (∫ ω, X (a, ω) ⊗ₜ[ℝ] Z (a, ω) ∂P) = 0) ∧
      (∀ a ω, Q (a, ω) = X (a, ω) ⊗ₜ[ℝ] Z (a, ω)) ∧
      ∀ a ij, (fun ω => (e.tensorProduct f).repr (Q (a, ω)) ij) =ᵐ[P]
        hW.centeredPairLp
          (cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) (F a ij.1))
          (cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) (G a ij.2)) := by
  intro e f
  obtain ⟨X, hX, hXAe⟩ :=
    hW.noiseConn.exists_measurable_cylindricalVectorIntegral_family_of_continuous F hF
  obtain ⟨Z, hZ, hZAe⟩ :=
    hW.noiseHiggs.exists_measurable_cylindricalVectorIntegral_family_of_continuous G hG
  let Q (z : A × Ω) := X z ⊗ₜ[ℝ] Z z
  have hQ : Measurable Q := TensorProduct.continuous_tmul.measurable.comp (hX.prodMk hZ)
  have hInt (a : A) : Integrable (fun ω => X (a, ω) ⊗ₜ[ℝ] Z (a, ω)) P := by
    have hx := MemLp.ae_eq (hXAe a).symm (hW.noiseConn.memLp_cylindricalVectorIntegral (F a))
    have hz := MemLp.ae_eq (hZAe a).symm (hW.noiseHiggs.memLp_cylindricalVectorIntegral (G a))
    apply memLp_one_iff_integrable.1
    exact hx.of_bilin (fun x y => x ⊗ₜ[ℝ] y) 1 hz TensorProduct.continuous_tmul
      (ae_of_all _ fun ω => by simp only [TensorProduct.nnnorm_tmul, one_mul, le_refl])
  have hxCoord (a : A) (i : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
      (fun ω => inner ℝ (e i) (X (a, ω))) =ᵐ[P] hW.noiseConn.cylindricalIntegration (F a i) := by
    filter_upwards [hXAe a] with ω h
    exact (congrArg (inner ℝ (e i)) h).trans
      (hW.noiseConn.inner_basis_cylindricalVectorIntegral (F a) i ω)
  have hzCoord (a : A) (i : Fin (Module.finrank ℝ V)) :
      (fun ω => inner ℝ (f i) (Z (a, ω))) =ᵐ[P] hW.noiseHiggs.cylindricalIntegration (G a i) := by
    filter_upwards [hZAe a] with ω h
    exact (congrArg (inner ℝ (f i)) h).trans
      (hW.noiseHiggs.inner_basis_cylindricalVectorIntegral (G a) i ω)
  have hProd (a : A) (ij : Fin (Module.finrank ℝ (OneFormVal 𝔤)) × Fin (Module.finrank ℝ V)) :
      (fun ω => inner ℝ ((e.tensorProduct f) ij) (Q (a, ω))) =ᵐ[P]
        (fun ω => hW.noiseConn.cylindricalIntegration (F a ij.1) ω *
          hW.noiseHiggs.cylindricalIntegration (G a ij.2) ω) := by
    filter_upwards [hxCoord a ij.1, hzCoord a ij.2] with ω hx hz
    change inner ℝ ((e.tensorProduct f) ij) (X (a, ω) ⊗ₜ[ℝ] Z (a, ω)) = _
    rw [OrthonormalBasis.tensorProduct_apply', TensorProduct.inner_tmul, hx, hz]
  refine ⟨X, Z, Q, hX, hZ, hQ, hXAe, hZAe, hInt, ?_, fun _ _ => rfl, ?_⟩
  · intro a
    apply (e.tensorProduct f).repr.injective
    apply PiLp.ext
    intro ij
    change (e.tensorProduct f).repr (∫ ξ, X (a, ξ) ⊗ₜ[ℝ] Z (a, ξ) ∂P) ij =
      (e.tensorProduct f).repr 0 ij
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, inner_zero_right]
    change (innerSL ℝ ((e.tensorProduct f) ij)) (∫ ξ, X (a, ξ) ⊗ₜ[ℝ] Z (a, ξ) ∂P) = 0
    rw [← ContinuousLinearMap.integral_comp_comm _ (hInt a)]
    exact (integral_congr_ae (hProd a ij)).trans
      (hW.integral_mul_cylindricalIntegration_connection_higgs (F a ij.1) (G a ij.2))
  · intro a ij
    simpa only [OrthonormalBasis.repr_apply_apply] using (hProd a ij).trans
      (hW.ae_centeredPairLp_connection_higgs (F a ij.1) (G a ij.2)).symm

end MixedTensor


end YangMillsGlobal

end
