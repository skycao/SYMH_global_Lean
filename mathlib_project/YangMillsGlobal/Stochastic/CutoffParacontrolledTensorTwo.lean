module

public import YangMillsGlobal.Stochastic.CutoffParacontrolledTensor
public import YangMillsGlobal.Stochastic.NoiseProjectionWick
public import YangMillsGlobal.Stochastic.SecondChaosMoments
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import YangMillsGlobal.Stochastic.CutoffParaCovariantRows
import YangMillsGlobal.Stochastic.CurvatureTensorWick
import YangMillsGlobal.Stochastic.HiggsDerivativeWickTensor
import YangMillsGlobal.Stochastic.MixedDerivativeWickTime
import YangMillsGlobal.Stochastic.CutoffLinearJetMoments
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability
import YangMillsGlobal.Stochastic.WickBandReconstruction
import YangMillsGlobal.Stochastic.SharpDerivativeBandRows
import YangMillsGlobal.Stochastic.SharpHiggsDerivativeRows
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.WeightedSpaces

/-! # Wiener rows for the centered paracontrolled bands -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal TensorProduct Topology InnerProductSpace

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type u} [mΩ : MeasurableSpace Ω]

local notation "A" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "volTX" => (volume : Measure (ℝ × Torus2))

/-- Internal (#106). The differentiated output of one Duhamel input band. -/
@[expose] noncomputable def cutoffParaOuter (I : Inputs S χ Ω) (ϰ : ℝ)
    (m j k : ℕ) (i : Fin 2) (ω : Ω) (t : ℝ) (x : Torus2) : Y :=
  covD (yAct S) (I.B t) i (dyadicDuhamel (yKernel I.p' I.p) χ ((2 : ℝ) ^ j)
    ((I.D ϰ ω m).ansatz.linear k) t) x

/-- Internal (#106). The differentiated linear leg of a paracontrolled band. -/
@[expose] noncomputable def cutoffParaTerminal (I : Inputs S χ Ω) (ϰ : ℝ)
    (m r : ℕ) (l : Fin 2) (ω : Ω) (t : ℝ) (x : Torus2) : Y :=
  covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear r t) x

private theorem window_subset {M N t : ℝ} (hM : 0 < M) (hN : 0 < N) :
    duhamelIntermediateInterval M N t ⊆ Ioo 0 t := by
  intro s hs
  exact ⟨lt_of_lt_of_le (by positivity : 0 < (N ^ 2)⁻¹ / 16) hs.1,
    hs.2.trans_lt (sub_lt_self _ (by positivity))⟩

private theorem scaled_lag_lt {M τ : ℝ} (hM : 0 < M) (hτ : τ < (M ^ 2)⁻¹ / 16) :
    M ^ 2 * τ < 1 / 16 := by
  have h := mul_lt_mul_of_pos_left hτ (pow_pos hM 2)
  convert h using 1
  field_simp

private theorem cutoffPara_window_zero (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (m j k : ℕ) {s t : ℝ}
    (hs : s ∉ duhamelIntermediateInterval ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) t)
    (ω : Ω) (y : Torus2) :
    χ (((2 : ℝ) ^ j) ^ 2 * (t - s)) = 0 ∨ (I.D ϰ ω m).ansatz.linear k s y = 0 := by
  by_cases hk : s < (((2 : ℝ) ^ k) ^ 2)⁻¹ / 16
  · right
    rw [cutoffLinear_eq_raw I hχ hρ]
    simp only [cutoffLinearConn, cutoffLinearHiggs,
      cutoffLinearBlock_eq_zero_before_band _ _ hχ m k hk, map_zero, add_zero]
  · left
    have h : t - s < (((2 : ℝ) ^ j) ^ 2)⁻¹ / 16 := by
      have hs' : t - (((2 : ℝ) ^ j) ^ 2)⁻¹ / 16 < s :=
        lt_of_not_ge (fun h => hs ⟨le_of_not_gt hk, h⟩)
      linarith only [hs']
    by_contra hc
    exact (not_lt_of_ge (hχ.2.2.1 hc).1) (scaled_lag_lt (by positivity) h)

private theorem cutoffPara_componentBlock_eq_response
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ ρ : ℝ → ℝ)
    (w : ℝ → TestDual E) (m k : ℕ) (s : ℝ) (y : Torus2) :
    cutoffLinearBlock K χ ρ w m k s y = pathwiseResponse w
      (lagLocalizedCovariantHeatKernel K ρ χ (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ k) s y) s := by
  rw [cutoffLinearBlock]
  congr 1
  funext r z
  exact (lagLocalizedCovariantHeatKernel_eq_rhoEps_smul_dyadicKernel K ρ χ
    (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ k) s y r z).symm

private theorem cutoffPara_pathwise_eq_of_limit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {w : ℝ → TestDual E} {K : ℝ → Torus2 → E →L[ℝ] E} {s : ℝ} {v : E} (hs : 0 < s)
    (h : Tendsto (fun r => noisePathIntegral w K r s) (𝓝[>] (0 : ℝ)) (𝓝 v)) :
    pathwiseResponse w K s = v := by
  rw [pathwiseResponse, ite_eq_left hs]
  exact h.limUnder_eq

private theorem interval_integral_of_measurable_eq
    {E : Type*} {P : Measure Ω} [SFinite P]
    [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {f g : E × Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ a : E, (fun ω => f (a, ω)) =ᵐ[P] fun ω => g (a, ω)) :
    ∀ᵐ ω ∂P, (∫ a, f (a, ω) ∂μ) = (∫ a, g (a, ω) ∂μ) := by
  have h := (Measure.ae_ae_comm (μ := μ) (ν := P)
    (p := fun a ω => f (a, ω) = g (a, ω)) (measurableSet_eq_fun hf hg)).1
    (ae_of_all _ he)
  exact h.mono fun _ hω => integral_congr_ae hω

private theorem integral_duhamelWindow_eq {M N t : ℝ} (f : ℝ × Torus2 → ℝ) :
    (∫ z in duhamelIntermediateInterval M N t ×ˢ (univ : Set Torus2), f z) =
      ∫ z : duhamelIntermediateInterval M N t × Torus2, f (z.1, z.2)
        ∂duhamelIntermediateMeasure M N t := by
  let J := duhamelIntermediateInterval M N t
  have hJ : MeasurableSet J := measurableSet_Icc
  let : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : J → ℝ)) := by
    constructor
    rw [comap_subtype_coe_apply hJ, image_univ, Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top
  let π : J × Torus2 → ℝ × Torus2 := Prod.map Subtype.val id
  have hπ : MeasurableEmbedding π :=
    (MeasurableEmbedding.subtype_coe hJ).prodMap MeasurableEmbedding.id
  have hmap : Measure.map π (duhamelIntermediateMeasure M N t) =
      (volTX).restrict (J ×ˢ (univ : Set Torus2)) := by
    change Measure.map (Prod.map Subtype.val id) (duhamelIntermediateMeasure M N t) =
      ((volume : Measure ℝ).prod (volume : Measure Torus2)).restrict (J ×ˢ univ)
    rw [duhamelIntermediateMeasure, ← Measure.restrict_prod_eq_prod_univ,
      ← Measure.map_prod_map _ _ measurable_subtype_coe measurable_id,
      map_comap_subtype_coe hJ, Measure.map_id]
  exact hmap ▸ hπ.integral_map f

private theorem cutoffPara_jointRowIntegral (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (m j k : ℕ) (i : Fin 2) :
    let D := Ioc (0 : ℝ) I.T × Torus2
    ∃ U : Ω × D → Y, StronglyMeasurable U ∧ ∀ᵐ ω ∂I.P, ∀ z : D, U (ω, z) =
      ∫ a in Ioo 0 (z.1 : ℝ) ×ˢ (univ : Set Torus2),
        schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T ((2 : ℝ) ^ j)
          [some i] z.1 z.2 a.1 a.2 ((I.D ϰ ω m).ansatz.linear k a.1 a.2) := by
  intro D
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  classical
  obtain ⟨F, hF, he⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  let O (a z : D) := schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T
    ((2 : ℝ) ^ j) [some i] z.1 z.2 a.1 a.2
  let π : D × D → (ℝ × Torus2) × D := fun a => ((a.1.1, a.1.2), a.2)
  have hπ : MeasurableEmbedding π :=
    ((MeasurableEmbedding.subtype_coe measurableSet_Ioc).prodMap
      MeasurableEmbedding.id).prodMap MeasurableEmbedding.id
  let G : (ℝ × Torus2) × D → Y →L[ℝ] Y := Function.extend π (fun a => O a.1 a.2) fun _ => 0
  let H : (ℝ × Torus2) × D → Y →L[ℝ] Y :=
    ({a | a.1.1 ∈ Ioo 0 (a.2.1 : ℝ)} : Set _).indicator G
  have hG : StronglyMeasurable G := by
    let : MeasurableSpace (Y →L[ℝ] Y) := borel _
    let : BorelSpace (Y →L[ℝ] Y) := ⟨rfl⟩
    let : SecondCountableTopology (Y →L[ℝ] Y) :=
      (Module.finBasis ℝ (Y →L[ℝ] Y)).equivFunL.toHomeomorph.secondCountableTopology
    exact (hπ.measurable_extend (continuous_paraCutoffDuhamelRow I hχ hI j i).measurable
      measurable_const).stronglyMeasurable
  have hH : StronglyMeasurable H := hG.indicator
    ((measurableSet_lt measurable_const measurable_fst.fst).inter
      (measurableSet_lt measurable_fst.fst (measurable_subtype_coe.comp measurable_snd.fst)))
  let U (w : Ω × D) := ∫ a : ℝ × Torus2, H (a, w.2) (F m k (w.1, a))
  refine ⟨U, ?_, ?_⟩
  · have hEval : Continuous (fun w : (Y →L[ℝ] Y) × Y => w.1 w.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (hEval.comp_stronglyMeasurable
      ((hH.comp_measurable (measurable_snd.prodMk measurable_fst.snd)).prodMk
        ((hF m k).comp_measurable (measurable_fst.fst.prodMk measurable_snd)))).integral_prod_right'
  filter_upwards [he] with ω hω
  intro z
  rw [← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
  apply integral_congr_ae
  filter_upwards with a
  by_cases ha : a.1 ∈ Ioo 0 (z.1 : ℝ)
  · let a' : D := (⟨a.1, ha.1, ha.2.le.trans z.1.2.2⟩, a.2)
    have ha' : a ∈ Ioo 0 (z.1 : ℝ) ×ˢ (univ : Set Torus2) := ⟨ha, mem_univ _⟩
    change H (a, z) (F m k (ω, a)) = _
    have hA : (a, z) ∈ {b : (ℝ × Torus2) × D | b.1.1 ∈ Ioo 0 (b.2.1 : ℝ)} := ha
    rw [indicator_of_mem ha', show H (a, z) = G (π (a', z)) from indicator_of_mem hA _,
      show G (π (a', z)) = O a' z from hπ.injective.extend_apply ..,
      (hω m k).2 a.1 ⟨ha.1.le, a'.1.2.2⟩ a.2]
  · change H (a, z) (F m k (ω, a)) = _
    have hA : (a, z) ∉ {b : (ℝ × Torus2) × D | b.1.1 ∈ Ioo 0 (b.2.1 : ℝ)} := ha
    rw [show H (a, z) = 0 from indicator_of_notMem hA _, zero_apply,
      indicator_of_notMem (show a ∉ Ioo 0 (z.1 : ℝ) ×ˢ (univ : Set Torus2) from fun h => ha h.1)]

/-- Internal (#106). All outer and terminal bands have jointly measurable representatives
on a common event. -/
theorem eventually_exists_joint_cutoffParaLegs (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        let D := Ioc (0 : ℝ) I.T × Torus2
        ∃ (U : ℕ → ℕ → ℕ → Fin 2 → Ω × D → Y)
          (Z : ℕ → ℕ → Fin 2 → Ω × D → Y),
          (∀ m j k i, StronglyMeasurable (U m j k i)) ∧
          (∀ m r l, StronglyMeasurable (Z m r l)) ∧
          ∀ᵐ ω ∂I.P,
            (∀ m j k i, lowDyadicScale I.T ≤ (2 : ℝ) ^ j → ∀ z : D,
              U m j k i (ω, z) = cutoffParaOuter I ϰ m j k i ω z.1 z.2) ∧
            (∀ m r l (z : D), Z m r l (ω, z) = cutoffParaTerminal I ϰ m r l ω z.1 z.2) := by
  filter_upwards [eventually_ae_cutoffParaTensorBand_covD_eq_integral S hχ] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro Ω _ I T₀ hT₀ hκ hκ₁ hI D
  choose U hU hu using fun (m j k : ℕ) (i : Fin 2) =>
    cutoffPara_jointRowIntegral I hχ hT₀ hκ hκ₁ hI m j k i
  choose Z hZ hz using fun (m r : ℕ) (l : Fin 2) =>
    exists_joint_paraCutoffLinearCovD I hχ hT₀ hκ hκ₁ hI m r l
  refine ⟨U, Z, hU, hZ, ?_⟩
  filter_upwards [ae_all_iff.2 (fun m => ae_all_iff.2 fun j => ae_all_iff.2 fun k =>
      ae_all_iff.2 (hu m j k)), ae_all_iff.2 (fun m => ae_all_iff.2 fun r => ae_all_iff.2 (hz m r)),
    hϰ I hT₀ hκ hκ₁ hI] with ω hU hZ he
  exact ⟨fun m j k i hj z => (hU m j k i z).trans ((he m j k hj).2.2 i _ z.1.2 z.2).symm, hZ⟩

section Window

variable (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hI : I.Admissible C₀ ϰ T₀)
  (hχ : χ ∈ dyadicCutoffClass) (m j k : ℕ) (i : Fin 2)
  {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) I.T) (x : Torus2)

private noncomputable abbrev windowRow (t : ℝ) (x : Torus2) (s : ℝ) (y : Torus2) : Y →L[ℝ] Y :=
  schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T
    ((2 : ℝ) ^ j) [some i] t x s y

include hI hχ ht in
private theorem continuous_windowRow :
    Continuous (fun a : duhamelIntermediateInterval ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) t × Torus2 =>
      windowRow I j i t x a.1 a.2) := by
  let J := duhamelIntermediateInterval ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) t
  let D := Ioc (0 : ℝ) I.T × Torus2
  have hJ : J ⊆ Ioo 0 t := window_subset (by positivity) (by positivity)
  let a (z : J × Torus2) : D := (⟨z.1, (hJ z.1.2).1, (hJ z.1.2).2.le.trans ht.2⟩, z.2)
  have ha : Continuous a :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  let b (z : J × Torus2) : D × D := (a z, (⟨t, ht⟩, x))
  have hb : Continuous b := ha.prodMk continuous_const
  simpa only [Function.comp_def, b, a] using
    (continuous_paraCutoffDuhamelRow I hχ hI j i).comp hb

include hI hχ ht in
private theorem integral_windowRow_eq (p₀ : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤)
    (hp₀ : IsCovHeatKernel S.bracket I.T I.B p₀) (ω : Ω) :
    let J := duhamelIntermediateInterval ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) t
    let f (a : ℝ × Torus2) := windowRow I j i t x a.1 a.2 ((I.D ϰ ω m).ansatz.linear k a.1 a.2)
    (∫ z in Ioo 0 t ×ˢ (univ : Set Torus2), f z) =
      ∫ z in J ×ˢ (univ : Set Torus2), f z := by
  intro J f
  have hJ : J ⊆ Ioo 0 t := window_subset (by positivity) (by positivity)
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioo.prod MeasurableSet.univ) (prod_mono hJ Subset.rfl) fun z hz => ?_
  rcases cutoffPara_window_zero I hχ hI.2.2.2.1 ϰ m j k
      (fun h => hz.2 ⟨h, mem_univ _⟩) ω z.2 with h | h
  · have hs := hz.1.1
    change windowRow I j i t x z.1 z.2 ((I.D ϰ ω m).ansatz.linear k z.1 z.2) = 0
    rw [windowRow, paraTensor_terminalRow_eq_componentKernels I hI hp₀ hs.1 hs.2 ht.2,
      lagLocalizedDuhamelTerminalKernel, lagLocalizedDuhamelHiggsTerminalKernel, h]
    let f : A →L[ℝ] A := oneFormDiagonalKernel
      (covDTerminalKernel (kernelConnection S.bracket (I.B t) i) i (p₀ z.1 z.2 t) x)
    let g : V →L[ℝ] V := higgsTerminalGradientKernel S I.B I.p i z.1 z.2 t x
    have hf : (0 : ℝ) • f = 0 := zero_smul ℝ f
    have hg : (0 : ℝ) • g = 0 := zero_smul ℝ g
    change yEndSum ((0 : ℝ) • f) ((0 : ℝ) • g) _ = 0
    have hZero : yEndSum (0 : A →L[ℝ] A) (0 : V →L[ℝ] V) = 0 := by
      ext a : 1
      rfl
    rw [hf, hg, hZero, zero_apply]
  · change windowRow I j i t x z.1 z.2 ((I.D ϰ ω m).ansatz.linear k z.1 z.2) = 0
    rw [h, map_zero]

include hI hχ ht in
private theorem integrable_windowRow (ω : Ω)
    (hs : LiftSmooth I.T ((I.D ϰ ω m).ansatz.linear k)) :
    let J := duhamelIntermediateInterval ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) t
    IntegrableOn (fun z : ℝ × Torus2 =>
      windowRow I j i t x z.1 z.2 ((I.D ϰ ω m).ansatz.linear k z.1 z.2))
      (J ×ˢ (univ : Set Torus2)) := by
  intro J
  have hJ : J ⊆ Ioo 0 t := window_subset (by positivity) (by positivity)
  let D := Ioc (0 : ℝ) I.T × Torus2
  let K := J ×ˢ (univ : Set Torus2)
  let toD (z : K) : D := (⟨z.1.1, (hJ z.2.1).1, (hJ z.2.1).2.le.trans ht.2⟩, z.1.2)
  have hToD : Continuous toD := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((continuous_paraCutoffDuhamelRow I hχ hI j i).comp
    (hToD.prodMk (continuous_const (y := ((⟨t, ht⟩, x) : D))))).clm_apply
    ((continuous_torusLift_slab hs.continuousOn).comp hToD)

include hI hχ ht in
private theorem cutoffPara_outer_component_match
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (p₀ : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤)
    (hp₀ : IsCovHeatKernel S.bracket I.T I.B p₀)
    (hOuter : ∀ᵐ ω ∂I.P, cutoffParaOuter I ϰ m j k i ω t x =
      ∫ z in Ioo 0 t ×ˢ (univ : Set Torus2),
        windowRow I j i t x z.1 z.2 ((I.D ϰ ω m).ansatz.linear k z.1 z.2))
    (pr : Y →L[ℝ] E) (inc : E →L[ℝ] Y) (u : E) (Jω : Ω → ℝ) :
    let J := duhamelIntermediateInterval ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) t
    let η := duhamelIntermediateMeasure ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) t
    let O (s : ℝ) (z : Torus2) := pr.comp ((windowRow I j i t x s z).comp inc)
    (∀ (a : J × Torus2) v, pr (windowRow I j i t x a.1 a.2 v) = O a.1 a.2 (pr v)) →
    ∀ (X : (J × Torus2) × Ω → E), StronglyMeasurable X →
      (∀ a : J × Torus2, ∀ᵐ ω ∂I.P,
        X (a, ω) = pr ((I.D ϰ ω m).ansatz.linear k a.1 a.2)) →
      (∀ᵐ ω ∂I.P, Integrable (fun a : J × Torus2 => inner ℝ u (O a.1 a.2 (X (a, ω)))) η ∧
        (∫ s : J, (∫ y : Torus2, inner ℝ u (O s y (X ((s, y), ω))))
          ∂(volume : Measure ℝ).comap Subtype.val) = Jω ω) →
      (fun ω => inner ℝ u (pr (cutoffParaOuter I ϰ m j k i ω t x))) =ᵐ[I.P] Jω := by
  intro J η O hPr X hX hEq hInt
  let : IsProbabilityMeasure I.P := hI.1
  have hJ : J ⊆ Ioo 0 t := window_subset (by positivity) (by positivity)
  let : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : J → ℝ)) := by
    constructor
    rw [comap_subtype_coe_apply (show MeasurableSet J from measurableSet_Icc),
      image_univ, Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top
  let : IsFiniteMeasure η := inferInstanceAs <| IsFiniteMeasure
    (((volume : Measure ℝ).comap (Subtype.val : J → ℝ)).prod (volume : Measure Torus2))
  obtain ⟨F, hF, hReal⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  let K := J × Torus2
  let lift (a : K × Ω) : Ω × (ℝ × Torus2) := (a.2, a.1.1, a.1.2)
  have hLift : Measurable lift := measurable_snd.prodMk
    ((measurable_subtype_coe.comp measurable_fst.fst).prodMk measurable_fst.snd)
  let f (a : K × Ω) := inner ℝ u (O a.1.1 a.1.2 (pr (F m k (lift a))))
  let g (a : K × Ω) := inner ℝ u (O a.1.1 a.1.2 (X a))
  have hO : Continuous (fun a : K => O a.1 a.2) :=
    continuous_const.clm_comp ((continuous_windowRow I hI hχ j k i ht x).clm_comp continuous_const)
  have hEval : Continuous fun v : (E →L[ℝ] E) × E => inner ℝ u (v.1 v.2) :=
    (innerSL ℝ u).continuous.comp (continuous_fst.clm_apply continuous_snd)
  have hf : StronglyMeasurable f := hEval.comp_stronglyMeasurable
    ((hO.stronglyMeasurable.comp_measurable measurable_fst).prodMk
      (pr.continuous.comp_stronglyMeasurable ((hF m k).comp_measurable hLift)))
  have hg : StronglyMeasurable g := hEval.comp_stronglyMeasurable
    ((hO.stronglyMeasurable.comp_measurable measurable_fst).prodMk hX)
  have hFG (a : K) : (fun ω => f (a, ω)) =ᵐ[I.P] fun ω => g (a, ω) := by
    filter_upwards [hEq a, hReal] with ω hx hr
    have ha := hJ a.1.2
    simp only [f, g, lift, hx, (hr m k).2 _ ⟨ha.1.le, ha.2.le.trans ht.2⟩ _]
  have hSwap : ∀ᵐ ω ∂I.P, (fun a => f (a, ω)) =ᵐ[η] fun a => g (a, ω) :=
    (Measure.ae_ae_comm (p := fun a ω => f (a, ω) = g (a, ω))
      (measurableSet_eq_fun hf.measurable hg.measurable)).1 (ae_of_all _ hFG)
  filter_upwards [hOuter, hReal, hSwap, hInt] with ω hOut hr hSwap hIω
  let R (z : ℝ × Torus2) := windowRow I j i t x z.1 z.2 ((I.D ϰ ω m).ansatz.linear k z.1 z.2)
  let G (z : ℝ × Torus2) := inner ℝ u (pr (R z))
  have he (a : K) : f (a, ω) = G (a.1, a.2) := by
    have ha := hJ a.1.2
    rw [show f (a, ω) = inner ℝ u (O a.1 a.2 (pr (F m k (lift (a, ω))))) from rfl,
      show lift (a, ω) = (ω, (a.1 : ℝ), a.2) from rfl,
      (hr m k).2 _ ⟨ha.1.le, ha.2.le.trans ht.2⟩ _, ← hPr a]
  have hG : (fun a : K => G (a.1, a.2)) =ᵐ[η] fun a => g (a, ω) :=
    hSwap.mono fun a ha => (he a).symm.trans ha
  have hR := integrable_windowRow I hI hχ m j k i ht x ω (hr m k).1
  change inner ℝ u (pr (cutoffParaOuter I ϰ m j k i ω t x)) = _
  rw [hOut, integral_windowRow_eq I hI hχ m j k i ht x p₀ hp₀ ω]
  change ((innerSL ℝ u).comp pr) (∫ z in J ×ˢ (univ : Set Torus2), R z) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hR]
  change (∫ z in J ×ˢ (univ : Set Torus2), G z) = _
  rw [integral_duhamelWindow_eq, integral_congr_ae hG]
  let μ := (volume : Measure ℝ).comap (Subtype.val : J → ℝ)
  change (∫ a : K, g (a, ω) ∂μ.prod volume) = _
  rw [integral_prod _ (show Integrable (fun a => g (a, ω)) (μ.prod volume) from hIω.1)]
  exact hIω.2

end Window

private noncomputable abbrev paraConnProj : Y →L[ℝ] A :=
  (ContinuousLinearMap.fst ℝ A V).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ A V).toContinuousLinearMap

private noncomputable abbrev paraHiggsProj : Y →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ A V).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ A V).toContinuousLinearMap

/-- Internal (#106). The actual outer field has the two projected cylindrical rows used
by the derivative Duhamel interval estimates. -/
theorem exists_ae_cutoffParaOuter_component_tests
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hI : I.Admissible C₀ ϰ T₀)
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1)
    {p₀ : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp₀ : IsCovHeatKernel S.bracket I.T I.B p₀)
    (m j k : ℕ) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) I.T) (x : Torus2)
    (hOuter : ∀ᵐ ω ∂I.P, cutoffParaOuter I ϰ m j k i ω t x =
      ∫ z in Ioo 0 t ×ˢ (univ : Set Torus2),
        schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T ((2 : ℝ) ^ j)
          [some i] t x z.1 z.2 ((I.D ϰ ω m).ansatz.linear k z.1 z.2))
    (u : A) (v : V) :
    letI : IsProbabilityMeasure I.P := hI.1
    let M := (2 : ℝ) ^ j
    let N := (2 : ℝ) ^ k
    let ε := ((2 : ℝ) ^ m)⁻¹
    let KA s y := derivativeDuhamelCurvatureKernel S I.B p₀ I.q i I.ρ χ ε M N s y t x
    let KH s y := derivativeDuhamelHiggsKernel S I.B I.p i I.ρ χ ε M N s y t x
    ∃ a : cylindricalIntervalClosure A, ∃ b : cylindricalIntervalClosure V,
      (a : Lp A 2 volTX) =ᵐ[volTX] (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator
        (fun z => (KA z.1 z.2).adjoint u) ∧
      (b : Lp V 2 volTX) =ᵐ[volTX] (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator
        (fun z => (KH z.1 z.2).adjoint v) ∧
      (fun ω => inner ℝ u (cutoffParaOuter I ϰ m j k i ω t x).fst) =ᵐ[I.P]
        hI.2.1.noiseConn.cylindricalIntegration a ∧
      (fun ω => inner ℝ v (cutoffParaOuter I ϰ m j k i ω t x).snd) =ᵐ[I.P]
        hI.2.1.noiseHiggs.cylindricalIntegration b := by
  let : IsProbabilityMeasure I.P := hI.1
  intro M N ε KA KH
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : SecondCountableTopology V :=
    (Module.finBasis ℝ V).equivFunL.toHomeomorph.secondCountableTopology
  let J := duhamelIntermediateInterval M N t
  have hM : 0 < M := by dsimp only [M]; positivity
  have hN : 0 < N := by dsimp only [N]; positivity
  have hJ : J ⊆ Ioo 0 t := window_subset hM hN
  have hT : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.trans (by norm_num))
  have hFlow := hI.2.2.2.2.1
  have hρ := hI.2.2.2.1
  have ht' : t ∈ Icc 0 I.T := ⟨ht.1.le, ht.2⟩
  obtain ⟨X, a, hX, ha, hXlim, hXA⟩ :=
    hFlow.exists_ae_derivativeDuhamel_test_eq_cylindricalIntegration
    hI.2.1.noiseConn hκ₁ hT hp₀ hI.2.2.2.2.2.2.1 hρ hχ.1 hχ.2.1 hχ.2.2.1 i ε hM hN ht' x u
  obtain ⟨H, b, hH, hb, hHlim, hHB⟩ :=
    hFlow.exists_ae_derivativeDuhamelHiggs_test_eq_cylindricalIntegration
      hI.2.1 hT hI.2.2.2.2.2.2.2.2 hρ hχ.1 hχ.2.1 hχ.2.2.1 i ε hM hN ht' x v
  let OA := lagLocalizedDuhamelTerminalKernel S I.B p₀ i χ M t x
  let OH := lagLocalizedDuhamelHiggsTerminalKernel S I.B I.p i χ M t x
  have hRow (z : J × Torus2) : windowRow I j i t x z.1 z.2 =
      yEndSum (OA z.1 z.2) (OH z.1 z.2) :=
    paraTensor_terminalRow_eq_componentKernels I hI hp₀ (hJ z.1.2).1 (hJ z.1.2).2 ht.2 j i x z.2
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · have hEq (z : J × Torus2) : ∀ᵐ ω ∂I.P,
        X (z, ω) = paraConnProj ((I.D ϰ ω m).ansatz.linear k z.1 z.2) := by
      filter_upwards [hXlim z] with ω hω
      rw [cutoffLinear_eq_raw I hχ hρ]
      change X (z, ω) = cutoffLinearConn I.q χ I.ρ (I.W ω) m k z.1 z.2 + 0
      rw [add_zero, cutoffLinearConn, cutoffPara_componentBlock_eq_response]
      exact (cutoffPara_pathwise_eq_of_limit (hJ z.1.2).1 hω).symm
    have hMap (z : J × Torus2) : paraConnProj.comp ((windowRow I j i t x z.1 z.2).comp yInl) =
        OA z.1 z.2 := by
      rw [hRow z]
      ext a c
      rfl
    have hMap' (s : J) (y : Torus2) := hMap (s, y)
    refine cutoffPara_outer_component_match I hI hχ m j k i ht x hT₀ hκ hκ₁ p₀ hp₀ hOuter
      paraConnProj yInl u _ ?_ X hX.stronglyMeasurable hEq ?_
    · intro z w
      change paraConnProj (windowRow I j i t x z.1 z.2 w) =
        (paraConnProj.comp ((windowRow I j i t x z.1 z.2).comp yInl)) (paraConnProj w)
      rw [hMap z, hRow z]
      rfl
    · simpa only [hMap', OA] using hXA
  · have hEq (z : J × Torus2) : ∀ᵐ ω ∂I.P,
        H (z, ω) = paraHiggsProj ((I.D ϰ ω m).ansatz.linear k z.1 z.2) := by
      filter_upwards [hHlim z] with ω hω
      rw [cutoffLinear_eq_raw I hχ hρ]
      change H (z, ω) = 0 + cutoffLinearHiggs I.p χ I.ρ (I.W ω) m k z.1 z.2
      rw [zero_add, cutoffLinearHiggs, cutoffPara_componentBlock_eq_response]
      exact (cutoffPara_pathwise_eq_of_limit (hJ z.1.2).1 hω).symm
    have hMap (z : J × Torus2) : paraHiggsProj.comp ((windowRow I j i t x z.1 z.2).comp yInr) =
        OH z.1 z.2 := by
      rw [hRow z]
      ext b
      rfl
    have hMap' (s : J) (y : Torus2) := hMap (s, y)
    refine cutoffPara_outer_component_match I hI hχ m j k i ht x hT₀ hκ hκ₁ p₀ hp₀ hOuter
      paraHiggsProj yInr v _ ?_ H hH.stronglyMeasurable hEq ?_
    · intro z w
      change paraHiggsProj (windowRow I j i t x z.1 z.2 w) =
        (paraHiggsProj.comp ((windowRow I j i t x z.1 z.2).comp yInr)) (paraHiggsProj w)
      rw [hMap z, hRow z]
      rfl
    · simpa only [hMap', OH] using hHB

private theorem paraConn_kernelConnection_eq (B : Torus2 → A) (l : Fin 2) (x : Torus2) :
    oneFormKernelConnection S.bracket B l x = kernelConnection (oneFormAct S.bracket) B l x := by
  classical
  ext u i
  change ∑ j : Fin 2, S.bracket (if j = i then B x l else 0) (u j) = S.bracket (B x l) (u i)
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

private theorem paraConn_adjoint (K : A →L[ℝ] A) (H : V →L[ℝ] V) (u : A) :
    (yEndSum K H).adjoint (connectionNoiseEmbedding (V := V) u) =
      connectionNoiseEmbedding (V := V) (K.adjoint u) := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℝ (WithLp.toLp 2 (u, (0 : V))) (WithLp.toLp 2 (K v.fst, H v.snd)) =
    inner ℝ (WithLp.toLp 2 (K.adjoint u, (0 : V))) v
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change inner ℝ u (K v.fst) + inner ℝ (0 : V) (H v.snd) =
    inner ℝ (K.adjoint u) v.fst + inner ℝ (0 : V) v.snd
  rw [inner_zero_left, inner_zero_left, add_zero, add_zero, ContinuousLinearMap.adjoint_inner_left]

private theorem paraHiggs_adjoint (K : A →L[ℝ] A) (H : V →L[ℝ] V) (v : V) :
    (yEndSum K H).adjoint (higgsNoiseEmbedding (𝔤 := 𝔤) v) =
      higgsNoiseEmbedding (𝔤 := 𝔤) (H.adjoint v) := by
  apply ext_inner_right ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℝ (WithLp.toLp 2 ((0 : A), v)) (WithLp.toLp 2 (K u.fst, H u.snd)) =
    inner ℝ (WithLp.toLp 2 ((0 : A), H.adjoint v)) u
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change inner ℝ (0 : A) (K u.fst) + inner ℝ v (H u.snd) =
    inner ℝ (0 : A) u.fst + inner ℝ (H.adjoint v) u.snd
  rw [inner_zero_left, inner_zero_left, zero_add, zero_add, ContinuousLinearMap.adjoint_inner_left]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem inner_connEmbedding (u : A) (w : Y) :
    inner ℝ (connectionNoiseEmbedding (V := V) u) w = inner ℝ u w.fst := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ u w.fst + inner ℝ (0 : V) w.snd = _
  rw [inner_zero_left, add_zero]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem inner_higgsEmbedding (v : V) (w : Y) :
    inner ℝ (higgsNoiseEmbedding (𝔤 := 𝔤) v) w = inner ℝ v w.snd := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ (0 : A) w.fst + inner ℝ v w.snd = _
  rw [inner_zero_left, zero_add]

/-- Internal (#106). The actual terminal leg tested in either component uses the
embedded projected row on the same Wiener space. -/
theorem cutoffParaTerminal_component_tests
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hI : I.Admissible C₀ ϰ T₀)
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (m r : ℕ) (l : Fin 2) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) I.T) (x : Torus2) (u : A) (v : V) :
    letI : IsProbabilityMeasure I.P := hI.1
    let ε := ((2 : ℝ) ^ m)⁻¹
    let R := (2 : ℝ) ^ r
    let KA := lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S I.B I.q l)
      I.ρ χ ε R t x
    let KH := lagLocalizedCovariantHeatKernel (higgsTerminalGradientKernel S I.B I.p l)
      I.ρ χ ε R t x
    ∀ (a : cylindricalIntervalClosure A) (b : cylindricalIntervalClosure V),
      (a : Lp A 2 volTX) =ᵐ[volTX] (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator
        (fun z => (KA z.1 z.2).adjoint u) →
      (b : Lp V 2 volTX) =ᵐ[volTX] (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator
        (fun z => (KH z.1 z.2).adjoint v) →
      (fun ω => inner ℝ u (cutoffParaTerminal I ϰ m r l ω t x).fst) =ᵐ[I.P]
        hI.2.1.noiseConn.cylindricalIntegration a ∧
      (fun ω => inner ℝ v (cutoffParaTerminal I ϰ m r l ω t x).snd) =ᵐ[I.P]
        hI.2.1.noiseHiggs.cylindricalIntegration b := by
  let : IsProbabilityMeasure I.P := hI.1
  intro ε R KA KH a b ha hb
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let z := (t, ξ)
  let eA := connectionNoiseEmbedding (𝔤 := 𝔤) (V := V)
  let eH := higgsNoiseEmbedding (𝔤 := 𝔤) (V := V)
  obtain ⟨c, hc, hTestA⟩ := exists_ae_paraCutoffLinearCovD_test I hχ hT₀ hκ hκ₁ hI m r l z ht (eA u)
  obtain ⟨d, hd, hTestH⟩ := exists_ae_paraCutoffLinearCovD_test I hχ hT₀ hκ hκ₁ hI m r l z ht (eH v)
  have hRow (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) (y : Torus2) :
      paraCutoffLinearCovDRow I m r l z s y = yEndSum (KA s y) (KH s y) := by
    rw [paraCutoffLinearCovDRow_eq_smul I hI hχ m r l z ht s hs y]
    dsimp only [KA, KH, z]
    rw [lagLocalizedCovariantHeatKernel_eq_rhoEps_smul_dyadicKernel,
      lagLocalizedCovariantHeatKernel_eq_rhoEps_smul_dyadicKernel]
    simp only [dyadicKernel, smul_smul, curvatureTerminalGradientKernel,
      higgsTerminalGradientKernel]
    have hK : oneFormKernelConnection S.bracket (I.B t) l =
        kernelConnection (oneFormAct S.bracket) (I.B t) l :=
      funext (paraConn_kernelConnection_eq (S := S) (I.B t) l)
    rw [hK]
    ext w : 1
    rfl
  have hc' : c = cylindricalIntervalClosureMap eA a := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hc, ha, coeFn_cylindricalIntervalClosureMap eA a] with w hc ha he
    rw [hc, he, ha]
    by_cases h : w ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
    · simp only [z, indicator_of_mem h, hRow w.1 h w.2, eA, paraConn_adjoint]
    · simp only [z, indicator_of_notMem h, map_zero]
  have hd' : d = cylindricalIntervalClosureMap eH b := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hd, hb, coeFn_cylindricalIntervalClosureMap eH b] with w hd hb he
    rw [hd, he, hb]
    by_cases h : w ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
    · simp only [z, indicator_of_mem h, hRow w.1 h w.2, eH, paraHiggs_adjoint]
    · simp only [z, indicator_of_notMem h, map_zero]
  rw [hc', hI.2.1.cylindricalIntegration_connectionEmbedding] at hTestA
  rw [hd', hI.2.1.cylindricalIntegration_higgsEmbedding] at hTestH
  constructor
  · simpa only [z, eA, cutoffParaTerminal, inner_connEmbedding] using hTestA
  · simpa only [z, eH, cutoffParaTerminal, inner_higgsEmbedding] using hTestH

private theorem memLp_of_paraTests {ι : Type*} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}
    (hW : IsCylindricalWiener 𝓕 P W)
    (e : OrthonormalBasis ι ℝ Y) (F : ι → cylindricalIntervalClosure Y) {U : Ω → Y}
    (hU : ∀ i, (fun ω => inner ℝ (e i) (U ω)) =ᵐ[P] hW.cylindricalIntegration (F i)) :
    MemLp U 2 P := by
  have he : U = fun ω => ∑ i, inner ℝ (e i) (U ω) • e i :=
    funext fun ω => (e.sum_repr' (U ω)).symm
  rw [he]
  refine memLp_finsetSum Finset.univ fun i _ => ?_
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (e i)
  exact L.comp_memLp' ((Lp.memLp (hW.cylindricalIntegration (F i))).ae_eq (hU i).symm)

/-- Internal (#106). A finite basis of closed Wiener tests yields an integrable tensor
and identifies all centered coordinates. -/
theorem paraCentered_of_paraTests {ι : Type*} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}
    (hW : IsCylindricalWiener 𝓕 P W)
    (e : OrthonormalBasis ι ℝ Y) (F G : ι → cylindricalIntervalClosure Y) {U Z : Ω → Y}
    (hU : ∀ i, (fun ω => inner ℝ (e i) (U ω)) =ᵐ[P] hW.cylindricalIntegration (F i))
    (hZ : ∀ i, (fun ω => inner ℝ (e i) (Z ω)) =ᵐ[P] hW.cylindricalIntegration (G i)) :
    Integrable (fun ω => U ω ⊗ₜ[ℝ] Z ω) P ∧
    ∀ᵐ ω ∂P, ∀ i j, (e.tensorProduct e).repr
      (U ω ⊗ₜ[ℝ] Z ω - ∫ ξ, U ξ ⊗ₜ[ℝ] Z ξ ∂P) (i, j) =
      hW.centeredPairLp (F i) (G j) ω := by
  have hInt : Integrable (fun ω => U ω ⊗ₜ[ℝ] Z ω) P := by
    rw [← memLp_one_iff_integrable]
    exact MemLp.of_bilin (TensorProduct.tmul ℝ) 1 (memLp_of_paraTests hW e F hU)
      (memLp_of_paraTests hW e G hZ) TensorProduct.continuous_tmul (.of_forall fun _ => by simp)
  refine ⟨hInt, ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_⟩
  have hMean : inner ℝ ((e.tensorProduct e) (i, j)) (∫ ξ, U ξ ⊗ₜ[ℝ] Z ξ ∂P) =
      inner ℝ (F i) (G j) := by
    change (innerSL ℝ ((e.tensorProduct e) (i, j))) (∫ ξ, U ξ ⊗ₜ[ℝ] Z ξ ∂P) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hInt, ← hW.integral_mul_cylindricalIntegration]
    apply integral_congr_ae
    filter_upwards [hU i, hZ j] with ω h₁ h₂
    change inner ℝ ((e.tensorProduct e) (i, j)) (U ω ⊗ₜ[ℝ] Z ω) = _
    rw [OrthonormalBasis.tensorProduct_apply', TensorProduct.inner_tmul,
      show inner ℝ (e i) (U ω) = _ from h₁, show inner ℝ (e j) (Z ω) = _ from h₂]
  filter_upwards [hU i, hZ j, hW.ae_centeredPairLp (F i) (G j)] with ω h₁ h₂ hω
  rw [OrthonormalBasis.repr_apply_apply, inner_sub_right, hMean,
    OrthonormalBasis.tensorProduct_apply', TensorProduct.inner_tmul,
    show inner ℝ (e i) (U ω) = _ from h₁, show inner ℝ (e j) (Z ω) = _ from h₂, hω]

/-- Internal (#106). Use separate orthonormal bases for the two noise projections. -/
@[expose] noncomputable def cutoffParaBasis (𝔤 V : Type*)
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :=
  (stdOrthonormalBasis ℝ (OneFormVal 𝔤)).prod (stdOrthonormalBasis ℝ V)

/-- Internal (#106). Combine the two projected closed test families in the product basis. -/
@[expose] noncomputable def cutoffParaEmbedTests
    (a : Fin (Module.finrank ℝ A) → cylindricalIntervalClosure A)
    (b : Fin (Module.finrank ℝ V) → cylindricalIntervalClosure V) :
    Fin (Module.finrank ℝ A) ⊕ Fin (Module.finrank ℝ V) → cylindricalIntervalClosure Y :=
  Sum.elim (fun k => cylindricalIntervalClosureMap connectionNoiseEmbedding (a k))
    (fun k => cylindricalIntervalClosureMap higgsNoiseEmbedding (b k))

private theorem cutoffParaBasis_apply_conn (k : Fin (Module.finrank ℝ A)) :
    cutoffParaBasis 𝔤 V (Sum.inl k) =
      connectionNoiseEmbedding (V := V) (stdOrthonormalBasis ℝ A k) := by
  unfold cutoffParaBasis
  rw [OrthonormalBasis.prod_apply]
  rfl

private theorem cutoffParaBasis_apply_higgs (k : Fin (Module.finrank ℝ V)) :
    cutoffParaBasis 𝔤 V (Sum.inr k) =
      higgsNoiseEmbedding (𝔤 := 𝔤) (stdOrthonormalBasis ℝ V k) := by
  unfold cutoffParaBasis
  rw [OrthonormalBasis.prod_apply]
  rfl

private theorem cutoffPara_tests_of_components {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}
    (hW : IsCylindricalWiener 𝓕 P W)
    (a : Fin (Module.finrank ℝ A) → cylindricalIntervalClosure A)
    (b : Fin (Module.finrank ℝ V) → cylindricalIntervalClosure V) {U : Ω → Y}
    (ha : ∀ k, (fun ω => inner ℝ (stdOrthonormalBasis ℝ A k) (U ω).fst) =ᵐ[P]
      hW.noiseConn.cylindricalIntegration (a k))
    (hb : ∀ k, (fun ω => inner ℝ (stdOrthonormalBasis ℝ V k) (U ω).snd) =ᵐ[P]
      hW.noiseHiggs.cylindricalIntegration (b k)) :
    ∀ k, (fun ω => inner ℝ (cutoffParaBasis 𝔤 V k) (U ω)) =ᵐ[P]
      hW.cylindricalIntegration (cutoffParaEmbedTests a b k) := by
  intro k
  rcases k with k | k
  · have hm := hW.cylindricalIntegration_connectionEmbedding (a k)
    simpa only [cutoffParaBasis_apply_conn, cutoffParaEmbedTests, Sum.elim_inl,
      inner_connEmbedding, hm] using ha k
  · have hm := hW.cylindricalIntegration_higgsEmbedding (b k)
    simpa only [cutoffParaBasis_apply_higgs, cutoffParaEmbedTests, Sum.elim_inr,
      inner_higgsEmbedding, hm] using hb k

/-- Internal (#106). The four stochastic products are the centered Wiener pairs of the
tested rows. Integrability follows from the two vector legs in `L²`. -/
theorem cutoffParaBand_centeredPairs_of_tests {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}
    (hW : IsCylindricalWiener 𝓕 P W) {U Z : Ω → Y}
    (a c : Fin (Module.finrank ℝ A) → cylindricalIntervalClosure A)
    (b d : Fin (Module.finrank ℝ V) → cylindricalIntervalClosure V)
    (ha : ∀ k, (fun ω => inner ℝ (stdOrthonormalBasis ℝ A k) (U ω).fst) =ᵐ[P]
      hW.noiseConn.cylindricalIntegration (a k))
    (hb : ∀ k, (fun ω => inner ℝ (stdOrthonormalBasis ℝ V k) (U ω).snd) =ᵐ[P]
      hW.noiseHiggs.cylindricalIntegration (b k))
    (hc : ∀ k, (fun ω => inner ℝ (stdOrthonormalBasis ℝ A k) (Z ω).fst) =ᵐ[P]
      hW.noiseConn.cylindricalIntegration (c k))
    (hd : ∀ k, (fun ω => inner ℝ (stdOrthonormalBasis ℝ V k) (Z ω).snd) =ᵐ[P]
      hW.noiseHiggs.cylindricalIntegration (d k)) :
    Integrable (fun ω => U ω ⊗ₜ[ℝ] Z ω) P ∧
    ∀ᵐ ω ∂P, ∀ i j, ((cutoffParaBasis 𝔤 V).tensorProduct (cutoffParaBasis 𝔤 V)).repr
      (U ω ⊗ₜ[ℝ] Z ω - ∫ ξ, U ξ ⊗ₜ[ℝ] Z ξ ∂P) (i, j) =
      hW.centeredPairLp (cutoffParaEmbedTests a b i) (cutoffParaEmbedTests c d j) ω :=
  paraCentered_of_paraTests hW (cutoffParaBasis 𝔤 V) _ _
    (cutoffPara_tests_of_components hW a b ha hb) (cutoffPara_tests_of_components hW c d hc hd)

private theorem cutoffPara_outer_loss (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) (hI : I.Admissible C₀ ϰ T₀) :
    let J := ∫ s in 0..I.T, ⨆ x : Torus2, ‖curvature S (I.B s) x 0 1‖
    let W := Real.sqrt (weightedCurvature01L2Sq S I.B 0 I.T)
    let L := I.T ^ (-deltaLossOf ϰ)
    1 ≤ L ∧ Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * J) ≤ L ∧ W ≤ L := by
  intro J W L
  let F := fun s => curvature S (I.B s)
  let g := gronwallFactor C₀ F 0 I.T
  let C := curvNorm S I.B F 0 I.T 100
  let D := (1 + C + ENNReal.ofReal (I.T ^ ((1 - roughDataWeightOf ϰ) / 2)) *
    curvNorm S I.B (fun t x i k => (t ^ (-(1 - roughDataWeightOf ϰ) / 2)) • F t x i k) 0 I.T 1)
  have hδ : lossFactor S C₀ ϰ I.T I.B ≤ ENNReal.ofReal L := hI.2.2.2.2.2.1
  have hD : 1 ≤ D := le_self_add.trans le_self_add
  have hC : C ≤ D := le_add_self.trans le_self_add
  have hg : 1 ≤ g := one_le_gronwallFactor ((by positivity : 0 ≤ 2 *
    ‖S.bracket.toContinuousBilinearMap‖).trans hC₀) F 0 I.T
  have hGD : g * D ^ (100 : ℕ) ≤ ENNReal.ofReal L := hδ
  have hG : g ≤ ENNReal.ofReal L :=
    (le_mul_of_one_le_right zero_le (one_le_pow₀ hD)).trans hGD
  have hD' : D ≤ ENNReal.ofReal L := calc
    D = D ^ (1 : ℕ) := (pow_one D).symm
    _ ≤ D ^ (100 : ℕ) := pow_le_pow_right₀ hD (by decide)
    _ ≤ g * D ^ (100 : ℕ) := le_mul_of_one_le_left zero_le hg
    _ ≤ _ := hGD
  have hW : ENNReal.ofReal W ≤ ENNReal.ofReal L :=
    (ofReal_sqrt_weightedCurvature01L2Sq_le_curvNorm S I.B le_rfl hI.2.2.1.1.le le_rfl).trans
      ((curvNorm_mono_k S I.B F 0 I.T (by decide : 0 ≤ 100)).trans (hC.trans hD'))
  have hJ : ENNReal.ofReal (Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * J)) ≤
      ENNReal.ofReal L :=
    (ofReal_exp_curvature01_le_gronwallFactor S I.B (by positivity) hI.2.2.1.1.le).trans
      ((gronwallFactor_mono_const hC₀ F 0 I.T).trans hG)
  exact ⟨ENNReal.one_le_ofReal.1 (hg.trans hG),
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hI.2.2.1.1.le _)).1 hJ,
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hI.2.2.1.1.le _)).1 hW⟩

private theorem cutoffPara_sqrt_bound {z C E W L M : ℝ} (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (hW : 0 ≤ W) (hL : 0 ≤ L) (hM : 0 < M)
    (h : z ^ 2 ≤ C * E ^ 2 * (1 + L * W) ^ 2 / M ^ 2) :
    z ≤ Real.sqrt C * E * (1 + L * W) / M := by
  apply (sq_le_sq₀ hz (by positivity)).1
  rwa [div_pow, mul_pow, mul_pow, Real.sq_sqrt hC]

private theorem cutoffPara_outer_sum_norm {a b C D E W K H L R : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hW : 0 ≤ W) (hK : 0 ≤ K) (hH : 0 ≤ H) (hR : 0 < R)
    (hL : 1 ≤ L) (hEL : E ≤ L) (hWL : W ≤ L)
    (haSq : a ^ 2 ≤ C * E ^ 2 * (1 + K * W) ^ 2 / R ^ 2)
    (hbSq : b ^ 2 ≤ D * (1 + H * W) ^ 2 / R ^ 2) :
    a + b ≤ (Real.sqrt C * (1 + K) + Real.sqrt D * (1 + H)) * L ^ 2 / R := by
  have haN := cutoffPara_sqrt_bound ha hC hE hW hK hR haSq
  have hbN := cutoffPara_sqrt_bound hb hD zero_le_one hW hH hR
    (by simpa only [one_pow, mul_one] using hbSq)
  have scale {X q : ℝ} (hx : X ≤ L) (hq : 0 ≤ q) :
      X * (1 + q * W) ≤ (1 + q) * L ^ 2 := by
    have hLinear : 1 + q * W ≤ (1 + q) * L := by
      nlinarith only [hL, mul_le_mul_of_nonneg_left hWL hq]
    calc
      _ ≤ L * ((1 + q) * L) := mul_le_mul hx hLinear (by positivity) (zero_le_one.trans hL)
      _ = _ := by ring
  refine (add_le_add haN hbN).trans ?_
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ hR.le
  have h₁ := mul_le_mul_of_nonneg_left (scale hEL hK) (Real.sqrt_nonneg C)
  have h₂ := mul_le_mul_of_nonneg_left (scale hL hH) (Real.sqrt_nonneg D)
  linarith only [h₁, h₂]

private theorem cutoffPara_join_outer_test {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}
    (hW : IsCylindricalWiener 𝓕 P W) {U : Ω → Y} (v : Y)
    (a : cylindricalIntervalClosure A) (b : cylindricalIntervalClosure V)
    (ha : (fun ω => inner ℝ v.fst (U ω).fst) =ᵐ[P] hW.noiseConn.cylindricalIntegration a)
    (hb : (fun ω => inner ℝ v.snd (U ω).snd) =ᵐ[P] hW.noiseHiggs.cylindricalIntegration b) :
    (fun ω => inner ℝ v (U ω)) =ᵐ[P] hW.cylindricalIntegration
      (cylindricalIntervalClosureMap connectionNoiseEmbedding a +
        cylindricalIntervalClosureMap higgsNoiseEmbedding b) := by
  rw [map_add, hW.cylindricalIntegration_connectionEmbedding,
    hW.cylindricalIntegration_higgsEmbedding]
  filter_upwards [ha, hb, Lp.coeFn_add (hW.noiseConn.cylindricalIntegration a)
    (hW.noiseHiggs.cylindricalIntegration b)] with ω haω hbω he
  rw [he, Pi.add_apply, ← show inner ℝ v.fst (U ω).fst = _ from haω,
    ← show inner ℝ v.snd (U ω).snd = _ from hbω]
  rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem cutoffPara_join_outer_continuous {X : Type*} [TopologicalSpace X]
    {a : X → cylindricalIntervalClosure A} {b : X → cylindricalIntervalClosure V}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) (a t)
      + cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) (b t)) :=
  ((cylindricalIntervalClosureMap
    (connectionNoiseEmbedding (𝔤 := 𝔤) (V := V))).continuous.comp ha).add
    ((cylindricalIntervalClosureMap
      (higgsNoiseEmbedding (𝔤 := 𝔤) (V := V))).continuous.comp hb)

/-- Internal (#106). The derivative Duhamel row at a fixed spatial point has
the inverse-band mass bound, the sum of the two lag widths, and the actual Wiener pairing. -/
theorem eventually_cutoffParaOuter_rows (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → (hI : I.Admissible C₀ ϰ T₀) →
        ∀ (m j k : ℕ), lowDyadicScale I.T ≤ (2 : ℝ) ^ j → ∀ (i : Fin 2) (x : Torus2),
        letI : IsProbabilityMeasure I.P := hI.1
        let M := (2 : ℝ) ^ j
        let N := (2 : ℝ) ^ k
        ∃ F : Icc (0 : ℝ) I.T → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
          (∀ a, Continuous (fun t => F t a)) ∧
          (∀ t a, ‖F t a‖ ≤ C * I.T ^ (-2 * deltaLossOf ϰ) / max M N) ∧
          (∀ (t : Icc (0 : ℝ) I.T) a, ∀ᵐ z ∂volTX,
            ((t : ℝ) < z.1 ∨ 16 * ((M ^ 2)⁻¹ + (N ^ 2)⁻¹) < (t : ℝ) - z.1) →
              (F t a : Lp Y 2 volTX) z = 0) ∧
          ∀ (t : Icc (0 : ℝ) I.T), 0 < (t : ℝ) → ∀ a,
            (fun ω => inner ℝ (stdOrthonormalBasis ℝ Y a) (cutoffParaOuter I ϰ m j k i ω t x))
              =ᵐ[I.P] hI.2.1.cylindricalIntegration (F t a) := by
  obtain ⟨B, hB, hA⟩ := exists_norm_sq_closed_derivativeDuhamel_test_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨D, hD, hH⟩ := exists_norm_sq_closed_derivativeDuhamelHiggs_test_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V)
  let LA := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let LH := 2 * ‖((ContinuousLinearMap.coeLM ℝ).comp S.ρStar).toContinuousBilinearMap‖
  let C := Real.sqrt B * (1 + LA) + Real.sqrt D * (1 + LH)
  have hC : 0 < C := by dsimp only [C, LA, LH]; positivity
  filter_upwards [eventually_ae_cutoffParaTensorBand_covD_eq_integral S hχ,
    eventually_ge_atTop LA] with C₀ hC₀ hLA
  filter_upwards [hC₀] with ϰ hRows
  refine ⟨C, hC, ?_⟩
  intro Ω _ I T₀ hT₀ hκ hκ₁ hI m j k hj i x M N
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  have hM : 0 < M := by dsimp only [M]; positivity
  have hN : 0 < N := by dsimp only [N]; positivity
  have hMax := hM.trans_le (le_max_left M N)
  have hT : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.trans (by norm_num))
  let hFlow := hI.2.2.2.2.1
  let hq := hI.2.2.2.2.2.2.1
  let hp := hI.2.2.2.2.2.2.2.2
  let ρ := I.ρ
  have hρ := hI.2.2.2.1
  let ε := ((2 : ℝ) ^ m)⁻¹
  let hW := hI.2.1
  obtain ⟨⟨p₀, hp₀⟩, _⟩ := exists_isCovHeatKernel_bracket_and_unique_on S hFlow.1.2.1
  let e := stdOrthonormalBasis ℝ Y
  choose a _ haC _ haR _ using fun b => hFlow.exists_continuous_derivativeDuhamelWick_inputs
    hκ₁ hT hp₀ hq hρ hχ.1 hχ.2.1 hχ.2.2.1 ε hM hN hN x i i (e b).fst 0
  choose b _ hbC _ hbR _ using fun b => hFlow.exists_continuous_derivativeDuhamelHiggsWick_inputs
    hW hκ₁ hT hp hρ hχ.1 hχ.2.1 hχ.2.2.1 ε hM hN hN x i i (e b).snd 0
  let F (t : Icc (0 : ℝ) I.T) (c : Fin (Module.finrank ℝ Y)) :=
    cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) (a c t) +
      cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) (b c t)
  have hFC (c : Fin (Module.finrank ℝ Y)) : Continuous (fun t => F t c) :=
    cutoffPara_join_outer_continuous (haC c) (hbC c)
  refine ⟨F, hFC, ?_, ?_, ?_⟩
  · intro t c
    let W := Real.sqrt (weightedCurvature01L2Sq S I.B 0 I.T)
    let J := ∫ s in 0..I.T, ⨆ y : Torus2, ‖curvature S (I.B s) y 0 1‖
    let L := I.T ^ (-deltaLossOf ϰ)
    obtain ⟨hL, hJL, hWL⟩ := cutoffPara_outer_loss I hLA hI
    have ha₀ : ‖(e c).fst‖ ≤ 1 := (WithLp.norm_fst_le _ _).trans_eq (e.norm_eq_one c)
    have hb₀ : ‖(e c).snd‖ ≤ 1 := (WithLp.norm_snd_le _ _).trans_eq (e.norm_eq_one c)
    obtain ⟨a', ha', haN⟩ := hA S hFlow hκ₁ hT hp₀ hq i hρ hχ.1 hχ.2.1 hχ.2.2.1
      ε hM hN t t.2 x (e c).fst
    have hEq : a c t = a' := Subtype.ext (Lp.ext ((haR c t).trans ha'.symm))
    have haSq : ‖a c t‖ ^ 2 ≤ B * (Real.exp (LA * J)) ^ 2 * (1 + LA * W) ^ 2 / max M N ^ 2 := by
      rw [hEq, pow_two (Real.exp _), ← Real.exp_add, show LA * J + LA * J = 2 * LA * J by ring]
      exact haN.trans (mul_le_of_le_one_left (by positivity) (by
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) ha₀ 2))
    have hbN := hH S hFlow hκ₁ hT hp i hρ hχ.2.1 hχ.2.2.1 ε hM hN t t.2 x (e c).snd
      (b c t) (hbR c t)
    have hbSq : ‖b c t‖ ^ 2 ≤ D * (1 + LH * W) ^ 2 / max M N ^ 2 := by
      exact hbN.trans (mul_le_of_le_one_left (by positivity) (by
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hb₀ 2))
    refine (norm_add_le _ _).trans ?_
    rw [(cylindricalIntervalClosureMap
      (connectionNoiseEmbedding (𝔤 := 𝔤) (V := V))).norm_map (a c t),
      (cylindricalIntervalClosureMap
        (higgsNoiseEmbedding (𝔤 := 𝔤) (V := V))).norm_map (b c t)]
    have hLA₀ : 0 ≤ LA := by dsimp only [LA]; positivity
    have hLH₀ : 0 ≤ LH := by dsimp only [LH]; positivity
    refine (cutoffPara_outer_sum_norm (norm_nonneg _) (norm_nonneg _) hB.le hD.le
      (Real.exp_nonneg _) (Real.sqrt_nonneg _) hLA₀ hLH₀ hMax hL hJL hWL haSq hbSq).trans_eq ?_
    change C * (I.T ^ (-deltaLossOf ϰ)) ^ 2 / max M N = _
    rw [← Real.rpow_mul_natCast hI.2.2.1.1.le]
    push_cast
    rw [show -deltaLossOf ϰ * 2 = -2 * deltaLossOf ϰ by ring]
  · intro t c
    let R := 16 * ((M ^ 2)⁻¹ + (N ^ 2)⁻¹)
    have ha0 := ae_closedTest_zero_outside_lag (haR c t) (R := R) (fun s y hs =>
      derivativeDuhamelCurvatureKernel_eq_zero_outside_lag S I.B p₀ I.q i ρ hχ.2.2.1 ε
        hM hN y x (fun h => hs.not_ge h.2))
    have hb0 := ae_closedTest_zero_outside_lag (hbR c t) (R := R) (fun s y hs =>
      derivativeDuhamelHiggsKernel_eq_zero_outside_lag S I.B I.p i ρ hχ.2.2.1 ε
        hM hN y x (fun h => hs.not_ge h.2))
    let a' := cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) (a c t)
    let b' := cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) (b c t)
    filter_upwards [Lp.coeFn_add (a' : Lp Y 2 volTX) (b' : Lp Y 2 volTX),
      ae_cylindricalIntervalClosureMap_zero
        (connectionNoiseEmbedding (𝔤 := 𝔤) (V := V)) (a c t) _ ha0,
      ae_cylindricalIntervalClosureMap_zero
        (higgsNoiseEmbedding (𝔤 := 𝔤) (V := V)) (b c t) _ hb0]
      with z hz ha hb h
    change ((a' : Lp Y 2 volTX) + (b' : Lp Y 2 volTX)) z = _
    rw [hz, Pi.add_apply, ha h, hb h, add_zero]
  · intro t ht c
    have hOut := (hRows I hT₀ hκ hκ₁ hI).mono fun ω h => (h m j k hj).2.2 i t ⟨ht, t.2.2⟩ x
    obtain ⟨a', b', ha', hb', ha, hb⟩ := exists_ae_cutoffParaOuter_component_tests I hI hχ
      hT₀ hκ hκ₁ hp₀ m j k i ⟨ht, t.2.2⟩ x hOut (e c).fst (e c).snd
    have heqA : a c t = a' := Subtype.ext (Lp.ext ((haR c t).trans ha'.symm))
    have heqH : b c t = b' := Subtype.ext (Lp.ext ((hbR c t).trans hb'.symm))
    simpa only [F, heqA, heqH] using cutoffPara_join_outer_test hW (e c) a' b' ha hb

private theorem cutoffParaBand_interval {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}
    (hW : IsCylindricalWiener 𝓕 P W)
    [MeasurableSpace Y₂] [BorelSpace Y₂]
    {T R₁ R₂ A₁ A₂ : ℝ} (hT : 0 ≤ T) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (F G : Icc (0 : ℝ) T → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ i, Continuous (fun t => F t i)) (hG : ∀ i, Continuous (fun t => G t i))
    (hFn : ∀ t i, ‖F t i‖ ≤ A₁) (hGn : ∀ t i, ‖G t i‖ ≤ A₂)
    (hFs : ∀ (t : Icc (0 : ℝ) T) i, ∀ᵐ z ∂volTX,
      ((t : ℝ) < z.1 ∨ R₁ < (t : ℝ) - z.1) → (F t i : Lp Y 2 volTX) z = 0)
    (hGs : ∀ (t : Icc (0 : ℝ) T) i, ∀ᵐ z ∂volTX,
      ((t : ℝ) < z.1 ∨ R₂ < (t : ℝ) - z.1) → (G t i : Lp Y 2 volTX) z = 0)
    {Q : ℝ → Ω → Y₂} (hQ : Measurable (Function.uncurry Q))
    (hAe : ∀ t : Icc (0 : ℝ) T, 0 < (t : ℝ) →
      let e := stdOrthonormalBasis ℝ Y
      ∀ᵐ ω ∂P, ∀ i j, (e.tensorProduct e).repr (Q t ω) (i, j) =
        hW.centeredPairLp (F t i) (G t j) ω)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∀ᵐ ω ∂P, IntervalIntegrable (fun u => Q u ω) volume s t) ∧
      ∀ {p : ℝ}, 1 ≤ p →
        eLpNorm (fun ω => ∫ u in s..t, Q u ω) (ENNReal.ofReal p) P ≤
          (Module.finrank ℝ Y * Module.finrank ℝ Y : ℕ) *
            ENNReal.ofReal (24 * p *
              (Real.sqrt ((t - s) * min (t - s) (2 * min R₁ R₂)) *
                (Real.sqrt 2 * (A₁ * A₂)))) := by
  let e := stdOrthonormalBasis ℝ Y
  let E := e.tensorProduct e
  let K := Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y)
  let Z (ij : K) (u : Icc (0 : ℝ) T) := hW.centeredPairLp (F u ij.1) (G u ij.2)
  have hZ (ij : K) : Continuous (Z ij) :=
    continuous_centeredPairLp_of_continuous hW (hF ij.1) (hG ij.2)
  let : MeasurableSpace (Lp ℝ 2 P) := borel _
  let : BorelSpace (Lp ℝ 2 P) := ⟨rfl⟩
  choose J hJ hJZ using fun ij =>
    exists_measurable_Lp_two_family (Z ij) (hZ ij).measurable (isCompact_range (hZ ij)).isSeparable
  let c (ij : K) (z : ℝ × Ω) := E.repr (Q z.1 z.2) ij
  let d (ij : K) (z : ℝ × Ω) := J ij (projIcc 0 T hT z.1, z.2)
  have hc (ij : K) : Measurable (c ij) := by
    simp only [c, OrthonormalBasis.repr_apply_apply]
    exact (innerSL ℝ (E ij)).continuous.measurable.comp hQ
  have hd (ij : K) : Measurable (d ij) :=
    (hJ ij).comp ((continuous_projIcc.measurable.comp measurable_fst).prodMk measurable_snd)
  have hcd (ij : K) (u : ℝ) (hu : u ∈ Ioc s t) :
      (fun ω => c ij (u, ω)) =ᵐ[P] fun ω => d ij (u, ω) := by
    have hu' : u ∈ Icc 0 T := ⟨hs.trans hu.1.le, hu.2.trans ht⟩
    have he := hJZ ij (⟨u, hu'⟩ : Icc 0 T)
    filter_upwards [hAe ⟨u, hu'⟩ (hs.trans_lt hu.1), he] with ω huω heω
    change c ij (u, ω) = d ij (u, ω)
    simp only [c, d, projIcc_of_mem hT hu', E, e, heω, Z]
    rcases ij with ⟨i, j⟩
    exact huω i j
  have hMom (ij : K) :=
    hW.intervalIntegral_eLpNorm_le_of_secondChaos_covarianceSupport hT
      (le_min hR₁ hR₂) (by positivity : 0 ≤ Real.sqrt 2 * (A₁ * A₂))
      (Z ij) (hZ ij) (fun u => hW.centeredPairLp_mem_secondChaos (F u ij.1) (G u ij.2))
      (hJ ij) (hJZ ij)
      (fun u => (norm_centeredPairLp_le_row_norms hW _ _).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul (hFn u ij.1) (hGn u ij.2)
          (norm_nonneg _) hA₁) (Real.sqrt_nonneg _)))
      (inner_centeredPairLp_eq_zero_of_separated hW (fun u => F u ij.1) (fun u => G u ij.2)
        (fun u => hFs u ij.1) (fun u => hGs u ij.2)) hs hst ht
  obtain ⟨hInt, hBound⟩ := intervalIntegral_orthonormalTensorOfCoeffs_eLpNorm_le
    e e hst c d hc hd hcd (fun ij => (hMom ij).1)
  have hRep (u : ℝ) (ω : Ω) :
      orthonormalTensorOfCoeffs e e (fun ij => c ij (u, ω)) = Q u ω :=
    E.repr.symm_apply_apply (Q u ω)
  refine ⟨by simpa only [hRep] using hInt, fun {p} hp => ?_⟩
  simpa only [hRep, Fintype.card_fin] using
    (hBound (ENNReal.one_le_ofReal.2 hp) (fun ij => ((hMom ij).2 p hp).1)
      (fun ij => ((hMom ij).2 p hp).2)).2

/-- Internal (#106). Joint centered band versions have the sharp temporal bandwidth
and the inverse outer-input mass bound. The literal uncentered product is Wiener integrable. -/
theorem eventually_cutoffParaBand_interval (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ (m j k r : ℕ), lowDyadicScale I.T ≤ (2 : ℝ) ^ j → ∀ i l : Fin 2,
        let M := (2 : ℝ) ^ j
        let N := (2 : ℝ) ^ k
        let L := (2 : ℝ) ^ r
        let R := 2 * min (16 * ((M ^ 2)⁻¹ + (N ^ 2)⁻¹)) (16 * (L ^ 2)⁻¹)
        ∃ Q : ℝ → Torus2 → Ω → Y₂,
          StronglyMeasurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2) ∧
          (∀ᵐ ω ∂I.P, ∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x,
            Q t x ω = cutoffParaTensorBand I ϰ i l m j k r ω t x) ∧
          (∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x, Integrable (fun ω =>
            cutoffParaOuter I ϰ m j k i ω t x ⊗ₜ[ℝ] cutoffParaTerminal I ϰ m r l ω t x) I.P) ∧
          ∀ (x : Torus2) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ I.T →
            (∀ᵐ ω ∂I.P, IntervalIntegrable (fun u => Q u x ω) volume s t) ∧
            ∀ {p : ℝ}, 1 ≤ p →
              eLpNorm (fun ω => ∫ u in s..t, Q u x ω) (ENNReal.ofReal p) I.P ≤
                ENNReal.ofReal (C * p * I.T ^ (-3 * deltaLossOf ϰ) *
                  (L / max M N) * Real.sqrt ((t - s) * min (t - s) R)) := by
  filter_upwards [eventually_cutoffParaOuter_rows S hχ,
    eventually_exists_joint_cutoffParaLegs S hχ,
    eventually_exists_cutoffLinearWord_rows_bound S hχ] with C₀ hOut hJoint hGrad
  obtain ⟨D, hD, hGrad⟩ := hGrad
  filter_upwards [hOut, hJoint] with ϰ hOut hJoint
  obtain ⟨C₁, hC₁, hOut⟩ := hOut
  let dimY : ℝ := Module.finrank ℝ Y
  let C := 1 + dimY ^ 2 * 24 * Real.sqrt 2 * (C₁ * Real.sqrt D)
  have hC : 0 < C := by dsimp only [C, dimY]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω _ I T₀ hT₀ hκ hκ₁ hI m j k r hj i l M N L R
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let : SecondCountableTopology Y₂ :=
    (Module.finBasis ℝ Y₂).equivFunL.toHomeomorph.secondCountableTopology
  let : CompleteSpace Y₂ := FiniteDimensional.complete ℝ Y₂
  let D₀ := Ioc (0 : ℝ) I.T × Torus2
  let slabEmbed : D₀ × Ω → (ℝ × Torus2) × Ω := fun z => ((z.1.1, z.1.2), z.2)
  have hEmbed : MeasurableEmbedding slabEmbed :=
    ((MeasurableEmbedding.subtype_coe measurableSet_Ioc).prodMap
      MeasurableEmbedding.id).prodMap MeasurableEmbedding.id
  obtain ⟨U, Z, hU, hZ, hUZ⟩ := hJoint I hT₀ hκ hκ₁ hI
  let X (a : D₀ × Ω) := U m j k i (a.2, a.1) ⊗ₜ[ℝ] Z m r l (a.2, a.1)
  have hX : Measurable X := by
    exact TensorProduct.continuous_tmul.measurable.comp
      (((hU m j k i).measurable.comp measurable_swap).prodMk
        ((hZ m r l).measurable.comp measurable_swap))
  let P₀ (a : D₀ × Ω) := X a - ∫ ξ, X (a.1, ξ) ∂I.P
  have hP₀ : Measurable P₀ :=
    hX.sub (hX.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst)
  let Q₀ := Function.extend slabEmbed P₀ (fun _ => 0)
  let Q (t : ℝ) (x : Torus2) (ω : Ω) := Q₀ ((t, x), ω)
  have hQ : Measurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2) :=
    hEmbed.measurable_extend hP₀ measurable_const
  have hEq : ∀ᵐ ω ∂I.P, ∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x,
      Q t x ω = cutoffParaTensorBand I ϰ i l m j k r ω t x := by
    filter_upwards [hUZ] with ω hω
    intro t ht x
    let z : D₀ := (⟨t, ht⟩, x)
    have htX : (fun ξ => X (z, ξ)) =ᵐ[I.P] fun ξ =>
        cutoffParaOuter I ϰ m j k i ξ t x ⊗ₜ[ℝ] cutoffParaTerminal I ϰ m r l ξ t x := by
      filter_upwards [hUZ] with ξ hξ
      simp only [X, hξ.1 m j k i hj z, hξ.2 m r l z, z]
    change Q₀ (slabEmbed (z, ω)) = _
    rw [show Q₀ (slabEmbed (z, ω)) = P₀ (z, ω) from hEmbed.injective.extend_apply ..]
    change X (z, ω) - (∫ ξ, X (z, ξ) ∂I.P) = _
    rw [integral_congr_ae htX, show X (z, ω) =
      cutoffParaOuter I ϰ m j k i ω t x ⊗ₜ[ℝ] cutoffParaTerminal I ϰ m r l ω t x from by
        simp only [X, hω.1 m j k i hj z, hω.2 m r l z, z]]
    rfl
  have hT := hI.2.2.1.1
  have hLoss : 0 ≤ I.T ^ (-deltaLossOf ϰ) := Real.rpow_nonneg hT.le _
  have hMax : 0 < max M N := lt_of_lt_of_le (by dsimp [M]; positivity) (le_max_left _ _)
  let A₁ := C₁ * I.T ^ (-2 * deltaLossOf ϰ) / max M N
  let A₂ := Real.sqrt D * I.T ^ (-deltaLossOf ϰ) * L
  have hRows (x : Torus2) : ∃ (F G : Icc (0 : ℝ) I.T → Fin (Module.finrank ℝ Y) →
      cylindricalIntervalClosure Y),
      (∀ a, Continuous (fun t => F t a)) ∧ (∀ a, Continuous (fun t => G t a)) ∧
      (∀ t a, ‖F t a‖ ≤ A₁) ∧ (∀ t a, ‖G t a‖ ≤ A₂) ∧
      (∀ (t : Icc (0 : ℝ) I.T) a, ∀ᵐ z ∂volTX,
        ((t : ℝ) < z.1 ∨ 16 * ((M ^ 2)⁻¹ + (N ^ 2)⁻¹) < (t : ℝ) - z.1) →
          (F t a : Lp Y 2 volTX) z = 0) ∧
      (∀ (t : Icc (0 : ℝ) I.T) a, ∀ᵐ z ∂volTX,
        ((t : ℝ) < z.1 ∨ 16 * (L ^ 2)⁻¹ < (t : ℝ) - z.1) → (G t a : Lp Y 2 volTX) z = 0) ∧
      ∀ t : Icc (0 : ℝ) I.T, 0 < (t : ℝ) →
        Integrable (fun ω => cutoffParaOuter I ϰ m j k i ω t x ⊗ₜ[ℝ]
          cutoffParaTerminal I ϰ m r l ω t x) I.P ∧
        ∀ᵐ ω ∂I.P, ∀ a b, let e := stdOrthonormalBasis ℝ Y
          (e.tensorProduct e).repr (Q (t : ℝ) x ω) (a, b) =
            hI.2.1.centeredPairLp (F t a) (G t b) ω := by
    obtain ⟨F, hFC, hFB, hFS, hFU⟩ := hOut I hT₀ hκ hκ₁ hI m j k hj i x
    have hl : parabolicOrder [some l] = 1 := rfl
    obtain ⟨G, hGC, hGB, hGS, hGZ⟩ := hGrad I hT₀ hκ hκ₁ hI m r [some l]
      (show parabolicOrder [some l] ≤ 13 by rw [hl]; norm_num) x
    refine ⟨F, fun t a => G t a, hFC, fun a => continuousOn_iff_continuous_domRestrict.1 (hGC a),
      hFB, ?_, hFS, ?_, ?_⟩
    · intro t a
      have h := hGB t t.2 a
      apply (sq_le_sq₀ (norm_nonneg _) (by dsimp [A₂, L]; positivity)).1
      rw [show A₂ ^ 2 = D * (I.T ^ (-deltaLossOf ϰ) * L) ^ 2 by
        dsimp only [A₂]
        rw [mul_assoc, mul_pow, Real.sq_sqrt hD.le]]
      simpa only [hl, pow_one, L] using h
    · intro t a
      filter_upwards [hGS t t.2 a] with z hz h
      apply hz
      intro hz'
      exact h.elim (fun h₀ => (sub_neg.mpr h₀).not_ge hz'.1) (fun h₀ => h₀.not_ge hz'.2)
    · intro t ht
      let e := stdOrthonormalBasis ℝ Y
      have hZ := hGZ t ⟨ht, t.2.2⟩
      have hG' (a : Fin (Module.finrank ℝ Y)) :
          (fun ω => inner ℝ (e a) (cutoffParaTerminal I ϰ m r l ω t x)) =ᵐ[I.P]
            hI.2.1.cylindricalIntegration (G t a) := by
        filter_upwards [hZ] with ω hω
        have hω' : cutoffParaTerminal I ϰ m r l ω t x =
            hI.2.1.cylindricalVectorIntegral (G t) ω := hω
        rw [hω', hI.2.1.inner_basis_cylindricalVectorIntegral]
      obtain ⟨hInt, hCentre⟩ := paraCentered_of_paraTests hI.2.1 e (F t) (G t) (hFU t ht) hG'
      refine ⟨hInt, ?_⟩
      filter_upwards [hCentre, hEq] with ω hh he a b
      rw [he t ⟨ht, t.2.2⟩ x]
      exact hh a b
  refine ⟨Q, hQ.stronglyMeasurable, hEq, ?_, ?_⟩
  · intro t ht x
    obtain ⟨F, G, _, _, _, _, _, _, h⟩ := hRows x
    exact (h ⟨t, ht.1.le, ht.2⟩ ht.1).1
  · intro x s t hs hst ht
    obtain ⟨F, G, hFC, hGC, hFB, hGB, hFS, hGS, hMatch⟩ := hRows x
    have hQx : Measurable (Function.uncurry (fun u ω => Q u x ω)) :=
      hQ.comp ((measurable_fst.prodMk (measurable_const (a := x))).prodMk measurable_snd)
    obtain ⟨hInt, hBound⟩ := cutoffParaBand_interval hI.2.1 hT.le
      (by dsimp [M, N]; positivity) (by dsimp [L]; positivity)
      (by dsimp [A₁]; positivity) (by dsimp [A₂, L]; positivity)
      F G hFC hGC hFB hGB hFS hGS hQx (fun t ht => (hMatch t ht).2) hs hst ht
    refine ⟨hInt, fun {p} hp => (hBound hp).trans ?_⟩
    have hTpow : I.T ^ (-2 * deltaLossOf ϰ) * I.T ^ (-deltaLossOf ϰ) =
        I.T ^ (-3 * deltaLossOf ϰ) := by rw [← Real.rpow_add hT]; congr 1; ring
    rw [← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((Module.finrank ℝ Y *
        Module.finrank ℝ Y : ℕ) : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (dimY ^ 2 * 24 * Real.sqrt 2 * (C₁ * Real.sqrt D)) * p *
          I.T ^ (-3 * deltaLossOf ϰ) * (L / max M N) * Real.sqrt ((t - s) * min (t - s) R) := by
        push_cast
        dsimp only [A₁, A₂, dimY, R]
        rw [← hTpow]
        ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left zero_le_one

end YangMillsGlobal.Proofs.CutoffEnhancement

end
