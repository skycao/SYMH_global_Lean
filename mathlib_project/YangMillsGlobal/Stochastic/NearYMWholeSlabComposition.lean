/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase
public import YangMillsGlobal.Stochastic.CylindricalCutoffResponse
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv

import Mathlib.MeasureTheory.Group.Integral
import YangMillsGlobal.Frozen.Renorm.MollifierClassNonempty
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Stochastic.CylindricalKernelMovingTerminalTorus
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.NearYMDecayExpectation
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.SlabFieldChaos
import YangMillsGlobal.Stochastic.TestedFieldIdentification
import YangMillsGlobal.YMFlow.FlatHeat.TorusJet

/-! # Same-noise composition through the tested midpoint -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kern" => ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn

/-- Internal (#98; TeX L14787–14798). The midpoint distribution on the same
Wiener space, identified on each scalar test and each orthonormal component. -/
@[expose] def NearYMWholeSlabTestedMidpoint
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Conn}
    (hW : IsCylindricalWiener 𝓕 P W) (q : Kern) (b : ℝ) (Ψ : Ω → TestDual Conn) : Prop :=
  ∀ (φ : testFunctions) (i : Fin (Module.finrank ℝ Conn)),
    let e := stdOrthonormalBasis ℝ Conn
    ∃ G : cylindricalIntervalClosure Conn,
      (G : Lp Conn 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        spatialTestedRow q b (testComponentEmbedding (e i) φ) ∧
      (fun ω => inner ℝ (e i) (Ψ ω φ)) =ᵐ[P]
        (hW.cylindricalIntegration G : Ω → ℝ)

private theorem nearYMWholeSlab_fixedLagBounds (S : YMHSetting n 𝔤 V)
    {T m t : ℝ} {B : ℝ → Torus2 → Conn} {q : Kern}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hm : 0 < m) (hmt : m < t) (ht : t ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ z x, ‖q m z t x‖ ≤ C) ∧
      (∀ z x x', ‖q m z t x - q m z t x'‖ ≤ (2 * C) * dist x x') := by
  let : NormedAddCommGroup (Conn →L[ℝ] Conn) := ContinuousLinearMap.toNormedAddCommGroup
  let E := Fin 2 → ℝ
  let Q (p : E × E) := q m (torusProj p.1) t (torusProj p.2)
  have hQ : ContDiff ℝ 1 Q := (hq.1.of_le (by simp)).comp_contDiff
    (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
    (fun _ => ⟨hm, hmt, ht⟩)
  have hSlice (z : Torus2) : ContDiff ℝ 1 (q m z t ∘ torusProj) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective z
    exact hQ.comp (contDiff_const.prodMk (contDiff_id : ContDiff ℝ 1 (id : E → E)))
  have hCont := Proofs.continuous_fundamentalSol_spatial_pair_lp hq hm hmt ht
  have hPartial (j : Fin 2) : Continuous (fun p : Torus2 × Torus2 =>
      torusPartial j (q m p.1 t) p.2) := by
    apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    refine ((hQ.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := ((0, Pi.single j 1) : E × E)))).congr ?_
    intro p
    have hLine : HasFDerivAt (fun v : E => (p.1, v))
        ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) p.2 :=
      (hasFDerivAt_const (c := p.1) p.2).prodMk (hasFDerivAt_id p.2)
    have h := (hQ.differentiable (by simp) p).hasFDerivAt.comp p.2 hLine
    change HasFDerivAt (q m (torusProj p.1) t ∘ torusProj) _ p.2 at h
    change fderiv ℝ Q p (0, Pi.single j 1) =
      torusPartial j (q m (torusProj p.1) t) (torusProj p.2)
    rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
    rfl
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hCont.continuousOn
  have hPartialBound (j : Fin 2) : ∃ D : ℝ, ∀ p : Torus2 × Torus2,
      ‖torusPartial j (q m p.1 t) p.2‖ ≤ D := by
    obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn (hPartial j).continuousOn
    exact ⟨D, fun p => hD p (mem_univ _)⟩
  choose D hD using hPartialBound
  let C := max (max A 0) (max (D 0) (D 1))
  have hC : 0 ≤ C := (le_max_right A 0).trans (le_max_left _ _)
  have hValue (z x : Torus2) : ‖q m z t x‖ ≤ C :=
    (hA (z, x) (mem_univ _)).trans ((le_max_left A 0).trans (le_max_left _ _))
  refine ⟨C, hC, hValue, fun z x x' => ?_⟩
  have hJet := norm_torusFirstJet_le (hSlice z) hC (hValue z) (fun x j => by
    refine (hD j (z, x)).trans ?_
    fin_cases j
    · exact (le_max_left (D 0) (D 1)).trans (le_max_right _ _)
    · exact (le_max_right (D 0) (D 1)).trans (le_max_right _ _))
  let J := torusFirstJet (q m z t) (hSlice z)
  have hLip := (lipschitzWith_torusC1Value J).dist_le_mul x x'
  rw [torusC1ValueCLM_apply] at hLip
  change dist (q m z t x) (q m z t x') ≤ ‖J‖ * dist x x' at hLip
  rw [dist_eq_norm (q m z t x) (q m z t x')] at hLip
  exact hLip.trans (mul_le_mul_of_nonneg_right hJet dist_nonneg)

private theorem nearYMWholeSlab_kernelBounds (S : YMHSetting n 𝔤 V)
    {T b t : ℝ} {B : ℝ → Torus2 → Conn} {q : Kern}
    (hB : IsYMFlowOn S (Icc 0 T) B) (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hb : 0 < b) (hbt : b < t) (ht : t ≤ T) :
    ∃ C D : ℝ, (∀ x s, s ∈ Ioc 0 b → ∀ y, ‖q s y t x‖ ≤ C) ∧
      (∀ x x' s, s ∈ Ioc 0 b → ∀ y, ‖q s y t x - q s y t x'‖ ≤ D * dist x x') := by
  let : NormedAddCommGroup (Conn →L[ℝ] Conn) := ContinuousLinearMap.toNormedAddCommGroup
  -- The outgoing slice has a fixed positive lag, and the incoming factor has a uniform L¹ bound.
  obtain ⟨m, hbm, hmt⟩ := exists_between hbt
  have hm := hb.trans hbm
  have hmT := hmt.le.trans ht
  obtain ⟨C, hC, hValue, hLip⟩ := nearYMWholeSlab_fixedLagBounds S hq hm hmt ht
  let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
    (∫ r in (0 : ℝ)..m, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
  have hBi := isYMFlowOn_Ioc_of_Icc S hB
  have hIntegrate (s : ℝ) (hs : s ∈ Ioc 0 b) (y : Torus2)
      (F : Torus2 → Conn →L[ℝ] Conn) (L : ℝ) (hL : 0 ≤ L) (hF : ∀ z, ‖F z‖ ≤ L) :
      ‖∫ z, (F z).comp (q s y m z)‖ ≤ L * G := by
    have hsm := hs.2.trans_lt hbm
    have hGap := sub_pos.mpr hsm
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (intervalIntegral_iSup_curvature_norm_mono_left S hs.1.le hsm
        ((hB.1.of_le (by simp)).mono (prod_mono (Icc_subset_Icc_right hmT) Subset.rfl)))
      (by positivity : 0 ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖))
    have hHeat : Continuous (fun z : Torus2 => torusHeatKernel (m - s) (z - y)) :=
      (continuous_torusHeatKernel hGap).comp (continuous_id.sub continuous_const)
    calc
      _ ≤ ∫ z : Torus2, (L * G) * torusHeatKernel (m - s) (z - y) := by
        apply norm_integral_le_of_norm_le ((hHeat.const_mul _).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        refine ae_of_all _ fun z => (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [mul_assoc]
        apply mul_le_mul (hF z) _ (norm_nonneg _) hL
        exact (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel
          S hBi hq hs.1 hsm hmT y z).trans
          (mul_le_mul_of_nonneg_right hExp (torusHeatKernel_pos hGap _).le)
      _ = _ := by
        rw [integral_const_mul, integral_sub_right_eq_self, integral_torusHeatKernel hGap, mul_one]
  refine ⟨C * G, (2 * C) * G, ?_, ?_⟩
  · intro x s hs y
    rw [Proofs.isCovHeatKernelCurv_bracket_comp S hBi hq hs.1 (hs.2.trans_lt hbm) hmt ht]
    exact hIntegrate s hs y _ C hC (fun z => hValue z x)
  · intro x x' s hs y
    have hsm := hs.2.trans_lt hbm
    have hIn : Continuous (fun z : Torus2 => q s y m z) :=
      (Proofs.continuous_fundamentalSol_spatial_pair_lp hq hs.1 hsm hmT).comp
        (continuous_const.prodMk continuous_id)
    have hOut (x : Torus2) : Continuous (fun z : Torus2 => q m z t x) :=
      (Proofs.continuous_fundamentalSol_spatial_pair_lp hq hm hmt ht).comp
        (continuous_id.prodMk continuous_const)
    let F (x z : Torus2) : Conn →L[ℝ] Conn := (q m z t x).comp (q s y m z)
    have hInt (x : Torus2) : Integrable (F x) (volume : Measure Torus2) := by
      have hF : Continuous (F x) := (hOut x).clm_comp hIn
      exact hF.integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [Proofs.isCovHeatKernelCurv_bracket_comp S hBi hq hs.1 hsm hmt ht y]
    rw [← integral_sub (hInt x) (hInt x')]
    simp only [F, ← ContinuousLinearMap.sub_comp]
    exact (hIntegrate s hs y _ ((2 * C) * dist x x') (by positivity)
      (fun z => hLip z x x')).trans_eq (by ring)

/-- Internal (#98; TeX L12983 and L14787–14798). The prescribed outgoing
propagation of the tested midpoint distribution equals the direct same-noise
kernel field at each spatial point, and simultaneously for continuous versions. -/
theorem nearYMWholeSlab_midpointPropagation_eq (S : YMHSetting n 𝔤 V) :
    ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
      [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Conn}
      (hW : IsCylindricalWiener 𝓕 P W),
      ∀ {κ T t : ℝ} {b : ℝ≥0} {B : ℝ → Torus2 → Conn} {q : Kern},
        0 < κ → κ ≤ 2 → 0 < b → (b : ℝ) < t → t ≤ T → T ≤ 1 →
        IsYMFlowOn S (Icc 0 T) B → IsCovHeatKernelCurv S S.bracket T B q →
        ∃ Z : Torus2 × Ω → Conn, StronglyMeasurable Z ∧
          MemLp Z 2 ((volume : Measure Torus2).prod P) ∧
          (∀ ω, Continuous fun x => Z (x, ω)) ∧
          (∀ x : Torus2, ∀ᵐ ω ∂P, Tendsto
            (fun r => noisePathIntegral (W ω) (fun s y => q s y t x) r b)
            (𝓝[>] (0 : ℝ)) (𝓝 (Z (x, ω)))) ∧
          ∀ {Ψ : Ω → TestDual Conn} {v : Ω → ℝ → Torus2 → Conn},
            NearYMWholeSlabTestedMidpoint hW q b Ψ →
            (∀ᵐ ω ∂P, IsCovHeatPropagationCurv S S.bracket κ (T - b)
              (fun r => B ((b : ℝ) + r)) (Ψ ω) (v ω)) →
            ∀ᵐ ω ∂P, ∀ x : Torus2, v ω (t - b) x = Z (x, ω) := by
  intro Ω mΩ 𝓕 P hP W hW κ T t b B q hκ hκ₂ hb hbt ht hT hB hq
  have hb₀ : (0 : ℝ) < b := NNReal.coe_pos.mpr hb
  have hbT := hbt.le.trans ht
  let K (x : Torus2) (s : ℝ) (y : Torus2) := q s y t x
  have hSmooth (x : Torus2) : KernelSmoothOnTailsFrom (K x) 0 b := by
    obtain ⟨ξ, hξ⟩ := torusProj_surjective x
    intro r hr
    refine ⟨Ioo 0 t, isOpen_Ioo, fun s hs => ⟨hr.1.trans_le hs.1, hs.2.trans_lt hbt⟩, ?_⟩
    let f (p : ℝ × (Fin 2 → ℝ)) :
        ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (p.1, p.2, t, ξ)
    have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
      contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_const))
    have hMaps : MapsTo f (Ioo 0 t ×ˢ (univ : Set (Fin 2 → ℝ)))
        {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T} :=
      fun _ hp => ⟨hp.1.1, hp.1.2, ht⟩
    simpa only [K, f, hξ, Function.comp_def] using hq.1.comp hf.contDiffOn hMaps
  obtain ⟨C, D, hBound, hLip⟩ := nearYMWholeSlab_kernelBounds S hB hq hb₀ hbt ht
  obtain ⟨Z, hZ, hZc, hZlim⟩ := hW.exists_continuous_slabField
    le_rfl hb₀ hSmooth hBound hLip
  refine ⟨Z, hZ, hW.memLp_slabField le_rfl hb₀ hSmooth hBound hZ.aestronglyMeasurable hZlim,
    hZc, hZlim, ?_⟩
  intro Ψ v hΨ hv
  let : MeasurableSpace Conn := borel Conn
  let : BorelSpace Conn := ⟨rfl⟩
  -- The uncut tested operator and the prescribed data represent the same scalar L² classes.
  obtain ⟨_, _, hInitial⟩ := hB.exists_isInitialClassFlow_of_Icc
    (κ := 1 / 2) (by norm_num) (hb₀.trans_le hbT) hT
  obtain ⟨ρ, hρ⟩ := mollifierClass_nonempty
  obtain ⟨_, Λ₀, _, _, _, hΛ₀, _, _⟩ := hInitial.exists_testedCutoffCurvatureResponse_clm
    (by norm_num) hb hbT hq hρ hW
  let e := stdOrthonormalBasis ℝ Conn
  have hTest (φ : testFunctions) (i : Fin (Module.finrank ℝ Conn)) :
      (fun ω => inner ℝ (e i) (Ψ ω φ)) =ᵐ[P]
        (Λ₀ (testComponentEmbedding (e i) φ) : Ω → ℝ) := by
    obtain ⟨G, hG, hTest⟩ := hΨ φ i
    have hRow := (Lp.memLp (G : Lp Conn 2 (volume : Measure (ℝ × Torus2)))).ae_eq hG
    obtain ⟨J, hJ, hΛ⟩ := hΛ₀ (testComponentEmbedding (e i) φ) hRow
    have hJG : J = G := Subtype.ext (Lp.ext (by
      rw [hJ]
      exact hRow.coeFn_toLp.trans hG.symm))
    rwa [hΛ, hJG]
  have hLag : t - (b : ℝ) ∈ Ioc 0 (T - (b : ℝ)) :=
    ⟨sub_pos.mpr hbt, sub_le_sub_right ht _⟩
  have hShift : IsYMFlowOn S (Icc 0 (T - (b : ℝ))) (fun r => B ((b : ℝ) + r)) :=
    (hB.comp_const_add b).mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hPoint (x : Torus2) : ∀ᵐ ω ∂P, v ω (t - b) x = Z (x, ω) := by
    have hK : ContDiff ℝ (⊤ : ℕ∞) ((fun y => q b y t x) ∘ torusProj) := by
      obtain ⟨ξ, rfl⟩ := torusProj_surjective x
      exact hq.1.comp_contDiff
        (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const (c := (t, ξ)))))
        (fun _ => ⟨hb₀, hbt, ht⟩)
    let hRow (j : Fin (Module.finrank ℝ Conn)) :=
      memLp_cylindricalKernelRowOn_of_norm_le (hSmooth x) (hBound x) j
    let F (j : Fin (Module.finrank ℝ Conn)) :=
      cylindricalKernelInputFrom le_rfl hb₀ (hSmooth x) (hRow j)
    have hF (j : Fin (Module.finrank ℝ Conn)) :
        (F j : Lp Conn 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          spatialTestedRow q b (fun y => (q b y t x).adjoint (e j)) :=
      (hRow j).coeFn_toLp.trans
        (spatialTestedRow_adjoint_terminalSlice_ae_eq_rowOn S (isYMFlowOn_Ioc_of_Icc S hB)
          hq hbt ht x j).symm
    have hPair := hW.ae_pairKernel_eq_sum_cylindricalIntegration_of_tested hK hΛ₀ hTest F hF
    have hDirect := hW.ae_eq_vectorIntegralFrom_of_pathwise_tendsto
      le_rfl hb₀ (hSmooth x) hRow (hZlim x)
    filter_upwards [hv, hPair, hDirect] with ω hProp hPairω hDirectω
    have hEq := lollipop_propagation_eq_pairKernel hShift hq hb₀ (by linarith) hκ hκ₂ hProp hLag x
    rw [show (b : ℝ) + (t - b) = t by ring] at hEq
    exact hEq.trans (hPairω.trans hDirectω.symm)
  obtain ⟨A, hAc, hDense⟩ := TopologicalSpace.exists_countable_dense Torus2
  have : Countable A := hAc.to_subtype
  filter_upwards [hv, ae_all_iff.2 (fun x : A => hPoint x)] with ω hProp hEq
  have hContinuous : Continuous (v ω (t - b)) :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hProp.1.1 hLag).continuous
  exact congrFun (Continuous.ext_on hDense hContinuous (hZc ω) (fun x hx => hEq ⟨x, hx⟩))

end YangMillsGlobal

end
