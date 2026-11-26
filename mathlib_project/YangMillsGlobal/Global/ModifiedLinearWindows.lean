module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Section11.IsLinearLimit
public import YangMillsGlobal.Frozen.Section11.Prepared
public import YangMillsGlobal.Heat.RoughPropagation

import Mathlib.MeasureTheory.Group.Prod
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatKernel
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.OrdinaryCertificate
import YangMillsGlobal.Global.OrdinaryRoughJump
import YangMillsGlobal.Global.OrdinaryRoughJumpThree
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Stochastic.CutoffLinearLimit
import YangMillsGlobal.Stochastic.CylindricalCutoffResponse
import YangMillsGlobal.Stochastic.CylindricalKernelCutoffScale
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Linear connection windows in the modified iteration -/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Windows

variable {S : YMHSetting n 𝔤 V}

/-- Internal (#98; TeX L14169–14258). The connection kernel shifted to start at time `h`. -/
@[expose] noncomputable def modWindowQ (d : Prepared S) (h : ℝ) :
    ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
  fun s y t x => d.q (h + s) y (h + t) x

/-- Internal (#98; TeX L14169–14258). The Higgs kernel shifted to start at time `h`. -/
@[expose] noncomputable def modWindowP (d : Prepared S) (h : ℝ) :
    ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V :=
  fun s y t x => d.p (h + s) y (h + t) x

/-- Internal (#98; TeX L14169–14258). The noise restarted at time `h`. -/
@[expose] noncomputable def modWindowNoise (w : ℝ → TestDual (NoiseSpace 𝔤 V)) (h : ℝ) :
    ℝ → TestDual (NoiseSpace 𝔤 V) :=
  fun s => w (h + s) - w h

variable (S) in
/-- Internal (#98; TeX L14169–14258). The planned linear paths, the post-midpoint linear field and
the propagated first half. -/
@[expose] def ModWindowData (ϰ T h : ℝ) (χ ρ : ℝ → ℝ) (d : Prepared S)
    (w : ℝ → TestDual (NoiseSpace 𝔤 V)) (U : ℝ → TestDual (OneFormVal 𝔤)) (Z : ℝ → TestDual V)
    (Uhalf : ℝ → TestDual (OneFormVal 𝔤)) (v : C(Torus2, OneFormVal 𝔤)) : Prop :=
  IsLinearLimit ϰ T χ ρ d.q d.p w U Z ∧
  (h = 0 → v = 0) ∧
  (0 < h → (∃ Zhalf, IsLinearLimit ϰ (T - h) χ ρ (modWindowQ d h) (modWindowP d h)
      (modWindowNoise w h) Uhalf Zhalf) ∧
    ∃ f, IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) (T - h)
      (fun s => d.B (h + s)) (U h) f ∧ f (T - h) = ⇑v)

end Windows

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
local notation "RowMeasure" => (volume : Measure (ℝ × Torus2))

private theorem cutoffLinearSum_fst_congr_higgs {T : ℝ} {χ ρ : ℝ → ℝ} {q : Kernel Conn}
    (p p' : Kernel V) (w : ℝ → TestDual Noise) (m : ℕ) (t : ℝ) (x : Torus2) :
    (cutoffLinearSum T χ ρ q p w m t x).fst =
      (cutoffLinearSum T χ ρ q p' w m t x).fst := by
  let π : Noise →L[ℝ] Conn := WithLp.fstL 2 ℝ Conn V
  change π (cutoffLinearSum T χ ρ q p w m t x) =
    π (cutoffLinearSum T χ ρ q p' w m t x)
  simp only [cutoffLinearSum, linSum, map_sum, map_add]
  exact Finset.sum_congr rfl fun j _ => by
    change _ + (0 : Conn) = _ + 0
    rfl

private theorem isLinearLimit_replace_higgs {ϰ T : ℝ} {χ ρ : ℝ → ℝ} {q : Kernel Conn}
    {p p' : Kernel V} {w : ℝ → TestDual Noise} {U F : ℝ → TestDual Conn}
    {Z H : ℝ → TestDual V} (hU : IsLinearLimit ϰ T χ ρ q p w U Z)
    (hH : IsLinearLimit ϰ T χ ρ q p' w F H) : IsLinearLimit ϰ T χ ρ q p' w U H := by
  obtain ⟨hUc, hU₀, _, _, A, _, hA, hAlim, _⟩ := hU
  obtain ⟨_, _, hHc, hH₀, _, G, hG, _, hGlim⟩ := hH
  refine ⟨hUc, hU₀, hHc, hH₀, A, G, ?_, hAlim, hGlim⟩
  intro m
  obtain ⟨ha₀, _, hac, _, ha⟩ := hA m
  obtain ⟨_, hg₀, _, hgc, hg⟩ := hG m
  refine ⟨ha₀, hg₀, hac, hgc, fun t ht => ⟨?_, (hg t ht).2⟩⟩
  simpa only [← cutoffLinearSum_fst_congr_higgs p p' w m t] using (ha t ht).1

section Translation

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 𝓕' : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

private theorem cylindricalIntegration_translate
    (hW : IsCylindricalWiener 𝓕 P W) (h : ℝ≥0)
    (hW' : IsCylindricalWiener 𝓕' P (fun ω t => W ω ((h : ℝ) + t) - W ω h))
    (g : cylindricalIntervalClosure E) {row : ℝ × Torus2 → E}
    (hg : (g : Lp E 2 RowMeasure) =ᵐ[RowMeasure] row) :
    ∃ g' : cylindricalIntervalClosure E,
      (g' : Lp E 2 RowMeasure) =ᵐ[RowMeasure] (fun z => row (z.1 - h, z.2)) ∧
      hW.cylindricalIntegration g' = hW'.cylindricalIntegration g := by
  let shift (z : ℝ × Torus2) := (z.1 - (h : ℝ), z.2)
  have hm : MeasurePreserving shift RowMeasure RowMeasure := by
    rw [Measure.volume_eq_prod]
    exact (show MeasurePreserving (fun t : ℝ => t - (h : ℝ)) volume volume from
      by simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-(h : ℝ))).prod
        (MeasurePreserving.id volume)
  let L : Lp E 2 RowMeasure →ₗᵢ[ℝ] Lp E 2 RowMeasure := Lp.compMeasurePreservingₗᵢ ℝ shift hm
  let step {k : ℕ} (s : Fin k → ℝ≥0) := fun i => h + s i
  -- Translate the finite steps before passing to the closed integration domain.
  have hStep {k : ℕ} (s t : Fin k → ℝ≥0) (φ : Fin k → testFunctions) (e : Fin k → E) :
      L (cylindricalIntervalIntegrandLp s t φ e) =
        cylindricalIntervalIntegrandLp (step s) (step t) φ e := by
    apply Lp.ext
    have hc := Lp.coeFn_compMeasurePreserving (cylindricalIntervalIntegrandLp s t φ e) hm
    have h₁ := hm.quasiMeasurePreserving.ae (memLp_cylindricalIntervalIntegrand s t φ e).coeFn_toLp
    have h₂ := (memLp_cylindricalIntervalIntegrand (step s) (step t) φ e).coeFn_toLp
    filter_upwards [hc, h₁, h₂] with z hz hleft hright
    simp only [cylindricalIntervalIntegrand] at hleft hright
    change L (cylindricalIntervalIntegrandLp s t φ e) z = _ at hz
    rw [hz, Function.comp_apply]
    change cylindricalIntervalIntegrandLp s t φ e (shift z) = _ at hleft
    change cylindricalIntervalIntegrandLp (step s) (step t) φ e z = _ at hright
    change _ = cylindricalIntervalIntegrandLp (step s) (step t) φ e z
    rw [hleft, hright]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmem : (shift z).1 ∈ Ioc (s i : ℝ) (t i : ℝ) ↔
        z.1 ∈ Ioc ((step s i : ℝ≥0) : ℝ) ((step t i : ℝ≥0) : ℝ) := by
      simp only [shift, mem_Ioc, step, NNReal.coe_add]
      constructor <;> intro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
    simp only [Set.indicator, hmem, shift, Pi.one_apply]
  have hMem (a : cylindricalIntervalClosure E) : L a.1 ∈ cylindricalIntervalClosure E := by
    refine denseRange_cylindricalIntervalStepsInclusion.induction ?_
      ((Submodule.isClosed_topologicalClosure (cylindricalIntervalSteps E)).preimage
        (L.continuous.comp continuous_subtype_val)) a
    rintro _ ⟨⟨_, ⟨k, s, t, φ, e, hst, rfl⟩⟩, rfl⟩
    change L (cylindricalIntervalIntegrandLp s t φ e) ∈ _
    rw [hStep]
    exact (cylindricalIntervalSteps E).le_topologicalClosure
      (cylindricalIntervalIntegrandLp_mem_steps (fun i => add_le_add_right (hst i) h) φ e)
  let translate (a : cylindricalIntervalClosure E) : cylindricalIntervalClosure E :=
    ⟨L a.1, hMem a⟩
  refine ⟨translate g, (Lp.coeFn_compMeasurePreserving _ hm).trans
    (hm.quasiMeasurePreserving.ae hg), ?_⟩
  have ht : Continuous translate := (L.continuous.comp continuous_subtype_val).subtype_mk _
  refine denseRange_cylindricalIntervalStepsInclusion.induction ?_
    (isClosed_eq (hW.cylindricalIntegration.continuous.comp ht)
      hW'.cylindricalIntegration.continuous) g
  rintro _ ⟨⟨_, ⟨k, s, t, φ, e, hst, rfl⟩⟩, rfl⟩
  have hst' (i : Fin k) : step s i ≤ step t i := add_le_add_right (hst i) h
  have he : translate (cylindricalIntervalStepsInclusion
      ⟨cylindricalIntervalIntegrandLp s t φ e, cylindricalIntervalIntegrandLp_mem_steps hst φ e⟩) =
      cylindricalIntervalStepsInclusion
        ⟨cylindricalIntervalIntegrandLp (step s) (step t) φ e,
          cylindricalIntervalIntegrandLp_mem_steps hst' φ e⟩ :=
    Subtype.ext (hStep s t φ e)
  rw [he, hW.cylindricalIntegration_apply_intervals hst',
    hW'.cylindricalIntegration_apply_intervals hst]
  apply Lp.ext
  filter_upwards [(hW.memLp_two_integral_sq_cylindricalIntervalIntegral hst' φ e).1.coeFn_toLp,
    (hW'.memLp_two_integral_sq_cylindricalIntervalIntegral hst φ e).1.coeFn_toLp] with ω ha hb
  change (hW.cylindricalIntervalIntegralLp hst' φ e) ω = _ at ha
  change (hW'.cylindricalIntervalIntegralLp hst φ e) ω = _ at hb
  rw [ha, hb]
  simp only [Function.comp_apply, cylindricalIntervalIntegral, testedWienerPath, step,
    NNReal.coe_add, LinearMap.sub_apply, inner_sub_left, sub_sub_sub_cancel_right]

end Translation

private theorem connection_cutoff_endpoint (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ T : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hT : T ∈ Ioc 0 (1 / 128))
    {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn} (hB : IsInitialClassFlow S (kappaOf ϰ) T A₀ B)
    {q : Kernel Conn} (hq : IsCovHeatKernelCurv S S.bracket T B q) (p : Kernel V)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (U : Ω → ℝ → TestDual Conn)
    (hU : ∀ᵐ ω ∂P, ∃ Z, IsLinearLimit ϰ T χ ρ q p (W ω) (U ω) Z) :
    ∃ Λ : C(Torus2, Conn) →L[ℝ] Lp ℝ 2 P,
      (∀ φ : C(Torus2, Conn), ∃ j : cylindricalIntervalClosure Conn,
        (j : Lp Conn 2 RowMeasure) =ᵐ[RowMeasure] spatialTestedRow q T ⇑φ ∧
        Λ φ = hW.noiseConn.cylindricalIntegration j) ∧
      ∀ (φ : testFunctions) (i : Fin (Module.finrank ℝ Conn)),
        (fun ω => inner ℝ (stdOrthonormalBasis ℝ Conn i) (U ω T φ)) =ᵐ[P]
          (Λ (testComponentEmbedding (stdOrthonormalBasis ℝ Conn i) φ) : Ω → ℝ) := by
  -- The joint identification can use any genuine Higgs kernel in the connection projection.
  obtain ⟨p', hp'⟩ := (existsUnique_isCovHeatKernel S hT.1 hB.1.2.1).1
  have hp : IsCovHeatKernel (higgsAct S) T B p' := hp'
  have hExist := Proofs.ae_cutoffLinearSum_closed_negHolderLimit S hW hκ hκ₁ hT.1 hT.2
    hB hq hp hχ hρ
  have hReplace : ∀ᵐ ω ∂P, ∃ (F : ℝ → TestDual Conn) (H : ℝ → TestDual V),
      IsLinearLimit ϰ T χ ρ q p' (W ω) F H ∧ U ω T = F T := by
    filter_upwards [hU, hExist] with ω ⟨Z, hUZ⟩
      ⟨a, b, F, H, hStarts, hRep, hF, hF₀, hH, hH₀, hAlim, hBlim⟩
    have hOther : IsLinearLimit ϰ T χ ρ q p' (W ω) F H :=
      ⟨hF, hF₀, hH, hH₀, a, b,
        fun m => ⟨(hStarts m).2.1, (hStarts m).2.2.2, (hStarts m).1,
          (hStarts m).2.2.1, hRep m⟩, hAlim, hBlim⟩
    exact ⟨U ω, H, isLinearLimit_replace_higgs hUZ hOther, rfl⟩
  obtain ⟨Λ, hRow, hTest⟩ :=
    roughJump_cutoff_endpoint_internal S hW hκ hκ₁ hT hB hq hp hχ hρ
      (fun ω => U ω T) hReplace
  refine ⟨Λ, fun φ => ?_, hTest⟩
  obtain ⟨G, hG⟩ := hB.exists_norm_isCovHeatKernelCurv_le_uniform hκ₁ hq
  have hm : MemLp (spatialTestedRow q T ⇑φ) 2 RowMeasure :=
    memLp_two_covariantSpatialTestedRow le_rfl hq.1 φ.continuous
      (fun r hr y => norm_integral_adjoint_covariantHeatKernel_apply_le (sub_pos.mpr hr.2)
        G.coe_nonneg y (fun x => q r y T x) φ (hG r T hr.1 hr.2 le_rfl y))
  obtain ⟨j, hj, hjΛ⟩ := hRow φ hm
  exact ⟨j, hj ▸ hm.coeFn_toLp, hjΛ⟩

private theorem continuous_curvature_kernel_spatial {S : YMHSetting n 𝔤 V} {T s t : ℝ}
    {B : ℝ → Torus2 → Conn} {q : Kernel Conn} (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    Continuous (fun z : Torus2 × Torus2 => q s z.1 t z.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact hq.1.continuousOn.comp_continuous
    (continuous_const.prodMk (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    (fun _ => ⟨hs, hst, ht⟩)

private theorem spatial_kernel_adjoint_integral_comp
    {S : YMHSetting n 𝔤 V} {T h r : ℝ} {B : ℝ → Torus2 → Conn}
    {q : Kernel Conn} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hr : 0 < r) (hrh : r < h) (hhT : h < T) (y : Torus2) (φ : C(Torus2, Conn)) :
    (∫ x, (q r y T x).adjoint (φ x)) =
      ∫ z, (q r y h z).adjoint (∫ x, (q h z T x).adjoint (φ x)) := by
  let L (z : Torus2) := (q r y h z).adjoint
  have hL : Continuous L := (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp
    ((continuous_curvature_kernel_spatial hq hr hrh hhT.le).comp
      (continuous_const.prodMk continuous_id))
  have hH : Continuous (fun z : Torus2 × Torus2 => (q h z.1 T z.2).adjoint (φ z.2)) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp
      (continuous_curvature_kernel_spatial hq (hr.trans hrh) hhT le_rfl)).clm_apply
        (φ.continuous.comp continuous_snd)
  have hF : Continuous (fun p : Torus2 × Torus2 => L p.1 ((q h p.1 T p.2).adjoint (φ p.2))) :=
    (hL.comp continuous_fst).clm_apply hH
  calc
    _ = ∫ x, ∫ z, L z ((q h z T x).adjoint (φ x)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        Proofs.isCovHeatKernelCurv_bracket_adjoint_comp_apply S hB hq hr hrh hhT le_rfl y x (φ x)
    _ = ∫ z, ∫ x, L z ((q h z T x).adjoint (φ x)) := by
      apply integral_integral_swap
      rw [← Measure.volume_eq_prod]
      exact (hF.comp continuous_swap).integrable_of_hasCompactSupport (.of_compactSpace _)
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => (L z).integral_comp_comm ?_
      exact (hH.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (.of_compactSpace _)

section TestedTransfer

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem exists_measurable_spatial_scalar_version {f : Ω → C(Torus2, ℝ)}
    (hf : ∀ x, AEStronglyMeasurable (fun ω => f ω x) P) :
    ∃ F : Torus2 × Ω → ℝ, Measurable F ∧ ∀ᵐ ω ∂P, ∀ x, F (x, ω) = f ω x := by
  classical
  let d : ℕ → Torus2 := TopologicalSpace.denseSeq Torus2
  let g (k : ℕ) : Ω → ℝ := (hf (d k)).mk (fun ω => f ω (d k))
  have hAE : ∀ᵐ ω ∂P, ∀ k, f ω (d k) = g k ω :=
    ae_all_iff.2 fun k => (hf (d k)).ae_eq_mk
  obtain ⟨N, hSN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hAE)
  let F (ω : Ω) : C(Torus2, ℝ) := if ω ∈ N then 0 else f ω
  have hd (k : ℕ) : Measurable (fun ω => F ω (d k)) := by
    have hEq : (fun ω => F ω (d k)) = fun ω => if ω ∈ N then 0 else g k ω := by
      funext ω
      by_cases hω : ω ∈ N
      · simp [F, hω]
      · have hGood : ∀ k, f ω (d k) = g k ω := by
          by_contra hn
          exact hω (hSN hn)
        simp [F, hω, hGood k]
    rw [hEq]
    exact Measurable.ite hNm measurable_const (hf (d k)).measurable_mk
  have hPoint (x : Torus2) : Measurable fun ω => F ω x := by
    have hDense : DenseRange d := TopologicalSpace.denseRange_denseSeq Torus2
    obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.1 (hDense x)
    choose j hj using ha
    apply measurable_of_tendsto_metrizable (f := fun k ω => F ω (a k))
    · intro k
      rw [← hj k]
      exact hd (j k)
    · exact tendsto_pi_nhds.2 fun ω => ((F ω).continuous.tendsto x).comp hlim
  refine ⟨fun p => F p.2 p.1,
    measurable_uncurry_of_continuous_of_measurable (fun ω => (F ω).continuous) hPoint, ?_⟩
  have hGood : ∀ᵐ ω ∂P, ω ∉ N := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hN0
  exact hGood.mono fun ω hω x => by simp [F, hω]

omit [IsProbabilityMeasure P] in
private theorem tested_pairKernel_coordinate
    {H : Torus2 → Conn →L[ℝ] Conn} (hH : ContDiff ℝ (⊤ : ℕ∞) (H ∘ torusProj))
    (Λ : C(Torus2, Conn) →L[ℝ] Lp ℝ 2 P) (u : Ω → TestDual Conn)
    (hTest : ∀ (φ : testFunctions) (i : Fin (Module.finrank ℝ Conn)),
      (fun ω => inner ℝ (stdOrthonormalBasis ℝ Conn i) (u ω φ)) =ᵐ[P]
        (Λ (testComponentEmbedding (stdOrthonormalBasis ℝ Conn i) φ) : Ω → ℝ))
    (j : Fin (Module.finrank ℝ Conn)) (A : C(Torus2, Conn))
    (hA : ⇑A = fun y => (H y).adjoint (stdOrthonormalBasis ℝ Conn j)) :
    (fun ω => inner ℝ (stdOrthonormalBasis ℝ Conn j) (pairKernel (u ω) H)) =ᵐ[P]
      (Λ A : Ω → ℝ) := by
  let e := stdOrthonormalBasis ℝ Conn
  let θ (i : Fin (Module.finrank ℝ Conn)) := pairKernelMatrixTest H hH i j
  let B i := testComponentEmbedding (e i) (θ i)
  have he : (∑ i, B i) = A := ContinuousMap.coe_injective
    ((coe_sum_testComponentEmbedding_kernelEntry H (pairKernelMatrixTest H hH)
      (fun _ _ => rfl) j).trans hA.symm)
  filter_upwards [ae_all_iff.2 fun i => hTest (θ i) i,
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => Λ (B i))] with ω hω hsum
  rw [inner_pairKernel_eq_sum_matrixTests _ _ hH]
  calc
    _ = ∑ i, (Λ (B i) : Ω → ℝ) ω := Finset.sum_congr rfl fun i _ =>
      (real_inner_comm _ _).trans (hω i)
    _ = (Λ A : Ω → ℝ) ω := by
      rw [← he, map_sum]
      exact hsum.symm

private theorem tested_midpoint_propagation
    {H : Torus2 × Torus2 → Conn →L[ℝ] Conn} (hH : Continuous H)
    (hHs : ∀ x, ContDiff ℝ (⊤ : ℕ∞) ((fun y => H (y, x)) ∘ torusProj))
    (Λ : C(Torus2, Conn) →L[ℝ] Lp ℝ 2 P) (u : Ω → TestDual Conn)
    (hTest : ∀ (φ : testFunctions) (i : Fin (Module.finrank ℝ Conn)),
      (fun ω => inner ℝ (stdOrthonormalBasis ℝ Conn i) (u ω φ)) =ᵐ[P]
        (Λ (testComponentEmbedding (stdOrthonormalBasis ℝ Conn i) φ) : Ω → ℝ))
    (v : Ω → C(Torus2, Conn))
    (hv : ∀ᵐ ω ∂P, ∀ x, v ω x = pairKernel (u ω) (fun y => H (y, x)))
    (φ : testFunctions) (j : Fin (Module.finrank ℝ Conn)) :
    ∃ ψ : C(Torus2, Conn),
      (∀ y, ψ y = ∫ x, (H (y, x)).adjoint
        (testComponentEmbedding (stdOrthonormalBasis ℝ Conn j) φ x)) ∧
      (fun ω => inner ℝ (stdOrthonormalBasis ℝ Conn j) (torusContinuousTestDual (v ω) φ)) =ᵐ[P]
        (Λ ψ : Ω → ℝ) := by
  let : CompleteSpace Conn := FiniteDimensional.complete ℝ Conn
  let e := stdOrthonormalBasis ℝ Conn j
  let ξ := testComponentEmbedding e φ
  have hAdj : Continuous (fun p : Torus2 × Torus2 => (H p).adjoint) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hH
  let A (x : Torus2) : C(Torus2, Conn) := ⟨fun y => (H (y, x)).adjoint e,
    (hAdj.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const⟩
  have hAc : Continuous A := ContinuousMap.continuous_of_continuous_uncurry _
    ((hAdj.comp continuous_swap).clm_apply continuous_const)
  let B (x : Torus2) : C(Torus2, Conn) := (φ : Torus2 → ℝ) x • A x
  have hBc : Continuous B := (continuous_testFunction φ).smul hAc
  have hBi : Integrable B := hBc.integrable_of_hasCompactSupport (.of_compactSpace _)
  let ψ := ∫ x, B x
  have hψ (y : Torus2) : ψ y = ∫ x, (H (y, x)).adjoint (ξ x) := by
    rw [ContinuousMap.integral_apply hBi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [B, A, ξ, testComponentEmbedding_apply, map_smul]
    rfl
  let f (ω : Ω) : C(Torus2, ℝ) :=
    ⟨fun x => inner ℝ (ξ x) (v ω x), ξ.continuous.inner (v ω).continuous⟩
  have hPoint (x : Torus2) : (fun ω => f ω x) =ᵐ[P] (Λ (B x) : Ω → ℝ) := by
    have hK := tested_pairKernel_coordinate (hHs x) Λ u hTest j (A x) rfl
    have hSmul := Lp.coeFn_smul ((φ : Torus2 → ℝ) x) (Λ (A x))
    filter_upwards [hv, hK, hSmul] with ω hvω hω hs
    change _ = (Λ ((φ : Torus2 → ℝ) x • A x) : Ω → ℝ) ω
    rw [map_smul, hs]
    change inner ℝ (ξ x) (v ω x) = _
    rw [testComponentEmbedding_apply, real_inner_smul_left, hvω x]
    exact congrArg (fun z : ℝ => (φ : Torus2 → ℝ) x * z) hω
  obtain ⟨F, hFm, hF⟩ := exists_measurable_spatial_scalar_version
    (fun x => (Lp.aestronglyMeasurable (Λ (B x))).congr (hPoint x).symm)
  have hΛi : Integrable (fun x => Λ (B x)) :=
    (Λ.continuous.comp hBc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hFRow (x : Torus2) : (fun ω => F (x, ω)) =ᵐ[P] (Λ (B x) : Ω → ℝ) := by
    filter_upwards [hF, hPoint x] with ω hω he
    exact (hω x).trans he
  obtain ⟨_, hInt⟩ := integrable_and_ae_integral_eq_integral_Lp_two_of_joint hΛi hFm
    (ae_of_all _ hFRow)
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hF, hInt] with ω hFω hIntω
  have hI : Integrable (fun x => (φ : Torus2 → ℝ) x • v ω x) :=
    ((continuous_testFunction φ).smul (v ω).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  change (innerSL ℝ e) (∫ x, (φ : Torus2 → ℝ) x • v ω x) = _
  rw [← (innerSL ℝ e).integral_comp_comm hI, ← Λ.integral_comp_comm hBi, ← hIntω]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change inner ℝ e ((φ : Torus2 → ℝ) x • v ω x) = F (x, ω)
  rw [hFω x]
  change inner ℝ e ((φ : Torus2 → ℝ) x • v ω x) = inner ℝ (ξ x) (v ω x)
  rw [testComponentEmbedding_apply, real_inner_smul_left, real_inner_smul_right]

end TestedTransfer

private theorem spatialTestedRow_split_midpoint
    {S : YMHSetting n 𝔤 V} {T h : ℝ} {d : Prepared S}
    (hh : 0 < h) (hhT : h < T) (hB : IsYMFlowOn S (Ioc 0 T) d.B)
    (hq : IsCovHeatKernelCurv S S.bracket T d.B d.q)
    (φ ψ : C(Torus2, Conn)) (hψ : ∀ y, ψ y = ∫ x, (d.q h y T x).adjoint (φ x)) :
    spatialTestedRow d.q T ⇑φ =ᵐ[RowMeasure] fun z =>
      spatialTestedRow d.q h ⇑ψ z +
        spatialTestedRow (modWindowQ d h) (T - h) ⇑φ (z.1 - h, z.2) := by
  have hNull : ∀ᵐ z : ℝ × Torus2 ∂RowMeasure, z.1 ≠ h := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume h)
  filter_upwards [hNull] with z hz
  have hEnd : h + (T - h) = T := by ring
  have hShift : (z.1 - h, z.2) ∈ Ioo (0 : ℝ) (T - h) ×ˢ (univ : Set Torus2) ↔
      h < z.1 ∧ z.1 < T := by
    simp only [mem_prod, mem_Ioo, mem_univ, and_true, sub_pos, sub_lt_sub_iff_right]
  by_cases hLong : z.1 ∈ Ioo 0 T
  · have hLong' : z ∈ Ioo 0 T ×ˢ (univ : Set Torus2) := ⟨hLong, mem_univ _⟩
    by_cases hLeft : z.1 < h
    · have hp : z ∈ Ioo 0 h ×ˢ (univ : Set Torus2) := ⟨⟨hLong.1, hLeft⟩, mem_univ _⟩
      have hs : (z.1 - h, z.2) ∉ Ioo 0 (T - h) ×ˢ (univ : Set Torus2) :=
        fun he => hLeft.not_gt (hShift.mp he).1
      simp only [spatialTestedRow, indicator_of_mem hLong', indicator_of_mem hp,
        indicator_of_notMem hs, add_zero]
      simpa only [hψ] using
        spatial_kernel_adjoint_integral_comp hB hq hLong.1 hLeft hhT z.2 φ
    · have hr : h < z.1 := lt_of_le_of_ne (le_of_not_gt hLeft) (Ne.symm hz)
      have hp : z ∉ Ioo 0 h ×ˢ (univ : Set Torus2) := fun he => hLeft he.1.2
      have hs := hShift.mpr ⟨hr, hLong.2⟩
      simp only [spatialTestedRow, indicator_of_mem hLong', indicator_of_notMem hp,
        indicator_of_mem hs, zero_add, modWindowQ, add_sub_cancel, hEnd]
  · have hLong' : z ∉ Ioo 0 T ×ˢ (univ : Set Torus2) := fun he => hLong he.1
    have hp : z ∉ Ioo 0 h ×ˢ (univ : Set Torus2) :=
      fun he => hLong ⟨he.1.1, he.1.2.trans hhT⟩
    have hs : (z.1 - h, z.2) ∉ Ioo 0 (T - h) ×ˢ (univ : Set Torus2) :=
      fun he => hLong ⟨hh.trans (hShift.mp he).1, (hShift.mp he).2⟩
    simp only [spatialTestedRow, indicator_of_notMem hLong', indicator_of_notMem hp,
      indicator_of_notMem hs, add_zero]

/-- Internal (#98; TeX L14169–14258). The cutoff-limit convolution splits at a positive midpoint
into the propagated first half and the restarted second half. -/
theorem transferIdentity_internal (S : YMHSetting n 𝔤 V) :
    ∀ χ ∈ dyadicCutoffClass, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ T₀ > (0 : ℝ), ∀ ρ ∈ mollifierClass, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ)
      (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)), IsCylindricalWiener 𝓕 P W →
      ∀ {T h : ℝ} {d : Prepared S}, T ≤ T₀ → 0 < h → h < T →
      IsInitialClassFlow S (kappaOf ϰ) T d.A₀ d.B → IsCovHeatKernelCurv S S.bracket T d.B d.q →
      ∀ (U : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Z : Ω → ℝ → TestDual V)
        (Uhalf : Ω → ℝ → TestDual (OneFormVal 𝔤)) (v : Ω → C(Torus2, OneFormVal 𝔤)),
        (∀ᵐ ω ∂P, ModWindowData S ϰ T h χ ρ d (W ω) (U ω) (Z ω) (Uhalf ω) (v ω)) →
        ∀ᵐ ω ∂P, U ω T = torusContinuousTestDual (v ω) + Uhalf ω (T - h) := by
  intro χ hχ
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ϰ hϰ
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le hϰ.2 (by decide)
  refine ⟨1 / 128, by norm_num, ?_⟩
  intro ρ hρ Ω mΩ P hProb 𝓕 W hW T h d hT hh hhT hI hq U Z Uhalf v hData
  let : CompleteSpace Conn := FiniteDimensional.complete ℝ Conn
  let b := T - h
  have hb : 0 < b := sub_pos.mpr hhT
  have hTb : b ≤ T := sub_le_self T hh.le
  have hEnd : h + b = T := by dsimp [b]; ring
  have hFlow := hI.1.2.1
  let B' (r : ℝ) := d.B (h + r)
  have hClosed : IsYMFlowOn S (Icc 0 b) B' :=
    (hFlow.comp_const_add h).mono fun r hr =>
      show h + r ∈ Ioc 0 T from
        ⟨add_pos_of_pos_of_nonneg hh hr.1, by linarith [hr.2]⟩
  obtain ⟨A', _, hI'⟩ := hClosed.exists_isInitialClassFlow_of_Icc hκ hb
    (hTb.trans (hT.trans (by norm_num)))
  have hq' : IsCovHeatKernelCurv S S.bracket b B' (modWindowQ d h) :=
    IsCovHeatKernelCurv.comp_const_add S S.bracket hh.le hq
  let a : ℝ≥0 := ⟨h, hh.le⟩
  obtain ⟨𝓕', _, hW'⟩ := roughJump_wiener_shift_internal hW a
  let W' (ω : Ω) := modWindowNoise (W ω) h
  have hShiftW : IsCylindricalWiener 𝓕' P W' := hW'
  let Wc (ω : Ω) (r : ℝ) := noiseConn (W ω r)
  have hShiftWc : IsCylindricalWiener 𝓕' P (fun ω r => Wc ω ((a : ℝ) + r) - Wc ω a) := by
    convert hShiftW.noiseConn using 1
    funext ω r
    apply LinearMap.ext
    intro φ
    rfl
  have hFull : ∀ᵐ ω ∂P, ∃ Z', IsLinearLimit ϰ T χ ρ d.q d.p (W ω) (U ω) Z' :=
    hData.mono fun ω hω => ⟨Z ω, hω.1⟩
  have hLeft : ∀ᵐ ω ∂P, ∃ Z', IsLinearLimit ϰ h χ ρ d.q d.p (W ω) (U ω) Z' :=
    hFull.mono fun _ ⟨Z', hZ'⟩ =>
      ⟨Z', isLinearLimit_restrict_internal S hh hhT.le hT hχ d.q d.p hZ'⟩
  have hRight : ∀ᵐ ω ∂P, ∃ Z',
      IsLinearLimit ϰ b χ ρ (modWindowQ d h) (modWindowP d h) (W' ω) (Uhalf ω) Z' :=
    hData.mono fun _ hω => (hω.2.2 hh).1
  obtain ⟨ΛT, hΛT, hTestT⟩ := connection_cutoff_endpoint S hW hκ hκ₁
    ⟨hh.trans hhT, hT⟩ hI hq d.p hχ hρ U hFull
  obtain ⟨Λh, hΛh, hTesth⟩ := connection_cutoff_endpoint S hW hκ hκ₁
    ⟨hh, hhT.le.trans hT⟩ (hI.mono_horizon hh hhT.le)
    (IsCovHeatKernelCurv.mono_horizon S S.bracket hhT.le hq) d.p hχ hρ U hLeft
  obtain ⟨Λb, hΛb, hTestb⟩ := connection_cutoff_endpoint S hShiftW hκ hκ₁
    ⟨hb, hTb.trans hT⟩ hI' hq' (modWindowP d h) hχ hρ Uhalf hRight
  let H (p : Torus2 × Torus2) := d.q h p.1 T p.2
  have hH : Continuous H := continuous_curvature_kernel_spatial hq hh hhT le_rfl
  have hHs (x : Torus2) : ContDiff ℝ (⊤ : ℕ∞) ((fun y => H (y, x)) ∘ torusProj) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    rw [← contDiffOn_univ]
    exact hq.1.comp (contDiff_const.prodMk (contDiff_id.prodMk
      (contDiff_const.prodMk contDiff_const))).contDiffOn (fun _ _ => ⟨hh, hhT, le_rfl⟩)
  have hvPair : ∀ᵐ ω ∂P, ∀ x, v ω x = pairKernel (U ω h) (fun y => H (y, x)) := by
    filter_upwards [hData] with ω hω
    obtain ⟨f, hf, hfEq⟩ := (hω.2.2 hh).2
    intro x
    have hx := lollipop_propagation_eq_pairKernel hClosed hq hh hEnd.le hκ
      (hκ₁.le.trans (by norm_num)) hf ⟨hb, le_rfl⟩ x
    have hfEnd : f b = ⇑(v ω) := hfEq
    simpa only [hfEnd, hEnd, H] using hx
  let e := stdOrthonormalBasis ℝ Conn
  have hTest (φ : testFunctions) (j : Fin (Module.finrank ℝ Conn)) :
      ∀ᵐ ω ∂P, inner ℝ (e j) (U ω T φ) =
        inner ℝ (e j) (torusContinuousTestDual (v ω) φ) + inner ℝ (e j) (Uhalf ω b φ) := by
    let ξ := testComponentEmbedding (e j) φ
    obtain ⟨ψ, hψ, hVTest⟩ := tested_midpoint_propagation hH hHs Λh
      (fun ω => U ω h) hTesth v hvPair φ j
    obtain ⟨JT, hJT, hTTest⟩ := hΛT ξ
    obtain ⟨Jh, hJh, hhTest⟩ := hΛh ψ
    obtain ⟨Jb, hJb, hbTest⟩ := hΛb ξ
    obtain ⟨J', hJ', hWTest⟩ := cylindricalIntegration_translate hW.noiseConn a hShiftWc Jb hJb
    have hRows := spatialTestedRow_split_midpoint hh hhT hFlow hq ξ ψ hψ
    have hSum : JT = Jh + J' := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [hJT, hJh, hJ', hRows,
        Lp.coeFn_add (Jh : Lp Conn 2 RowMeasure) (J' : Lp Conn 2 RowMeasure)]
        with x h₁ h₂ h₃ h₄ h₅
      change (JT : Lp Conn 2 RowMeasure) x = ((Jh : Lp Conn 2 RowMeasure) + J') x
      rw [h₁, h₅, Pi.add_apply, h₂, h₃]
      exact h₄
    have hLp : ΛT ξ = Λh ψ + Λb ξ := by
      rw [hTTest, hhTest, hbTest, hSum, map_add]
      exact congrArg (hW.noiseConn.cylindricalIntegration Jh + ·) hWTest
    filter_upwards [hTestT φ j, hVTest, hTestb φ j, Lp.coeFn_add (Λh ψ) (Λb ξ)]
      with ω h₁ h₂ h₃ h₄
    change inner ℝ (e j) (U ω T φ) = (ΛT ξ : Ω → ℝ) ω at h₁
    rw [h₁, hLp, h₄, Pi.add_apply, ← h₂, ← h₃]
  have hVector (φ : testFunctions) : ∀ᵐ ω ∂P,
      U ω T φ = (torusContinuousTestDual (v ω) + Uhalf ω b) φ := by
    filter_upwards [ae_all_iff.2 (hTest φ)] with ω hω
    apply e.repr.injective
    ext j
    simpa only [OrthonormalBasis.repr_apply_apply, LinearMap.add_apply, inner_add_right] using hω j
  -- The countable Fourier tests give one event on which the distributions agree.
  filter_upwards [hData, ae_all_iff.2 (fun k => hVector (trigCos k)),
    ae_all_iff.2 (fun k => hVector (trigSin k))] with ω hω hCos hSin
  have hUdist := (hω.1.1.1 T ⟨(hh.trans hhT).le, le_rfl⟩).1
  obtain ⟨_, hHalf⟩ := (hω.2.2 hh).1
  have hHdist := (hHalf.1.1 b ⟨hb.le, le_rfl⟩).1
  have hVdist := (isRepresentedBy_torusContinuousTestDual (v ω)).isDistribution
    (integrable_of_continuous_torus (v ω).continuous)
  apply sub_eq_zero.mp
  exact (hUdist.sub (hVdist.add hHdist)).eq_zero_of_forall_trig_apply_zero
    (fun k => by rw [LinearMap.sub_apply, hCos k, sub_self])
    (fun k => by rw [LinearMap.sub_apply, hSin k, sub_self])

end YangMillsGlobal

end
