/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalHiggsCutoffLimitIdentification
public import YangMillsGlobal.Stochastic.CylindricalKernelLollipopRows

import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Stochastic.CylindricalKernelGaussianBounds
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase
import YangMillsGlobal.Stochastic.CylindricalTestedKernelRows
import YangMillsGlobal.Stochastic.RefinedExpectations

/-! # The outgoing Higgs lollipop on its original Wiener window -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

section Pairing

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

/-- The exact uncut scalar tests identify pairing with a smooth matrix
kernel on the same original Wiener space. The vector input consists of
the tested adjoint rows of the matrix kernel. -/
theorem IsCylindricalWiener.exists_pairKernel_eq_cylindricalVectorIntegral_of_uncutTests
    (hW : IsCylindricalWiener 𝓕 P W)
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T b : ℝ} (hbT : b ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hq : IsFundamentalSolOn L T q)
    {G : Torus2 → E →L[ℝ] E} (hG : ContDiff ℝ (⊤ : ℕ∞) (G ∘ torusProj))
    {Ψ : Ω → TestDual E}
    (hΨ : ∀ (φ : testFunctions) (v : E), ∃ J : cylindricalIntervalClosure E,
      (J : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        covariantSpatialTestedRow q b ⇑(testComponentEmbedding v φ) ∧
      (fun ω => inner ℝ v (Ψ ω φ)) =ᵐ[P] (hW.cylindricalIntegration J : Ω → ℝ)) :
    ∃ F : Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E,
      (∀ j, (F j : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        covariantSpatialTestedRow q b (fun y => (G y).adjoint (stdOrthonormalBasis ℝ E j))) ∧
      (fun ω => pairKernel (Ψ ω) G) =ᵐ[P] hW.cylindricalVectorIntegral F := by
  classical
  let e := stdOrthonormalBasis ℝ E
  let φ (i j : Fin (Module.finrank ℝ E)) : testFunctions := pairKernelMatrixTest G hG i j
  let ψ (i j : Fin (Module.finrank ℝ E)) := testComponentEmbedding (e i) (φ i j)
  choose J hJ hTest using fun i j => hΨ (φ i j) (e i)
  let F (j : Fin (Module.finrank ℝ E)) : cylindricalIntervalClosure E := ∑ i, J i j
  refine ⟨F, ?_, ?_⟩
  · intro j
    let μ : Measure (ℝ × Torus2) := volume
    have hCoe : (F j : Lp E 2 μ) = ∑ i, (J i j : Lp E 2 μ) :=
      map_sum (cylindricalIntervalClosure E).subtype ..
    rw [hCoe]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => (J i j : Lp E 2 μ)),
      ae_all_iff.2 fun i => hJ i j] with z hs hJz
    refine hs.trans ((Finset.sum_congr rfl (fun i _ => hJz i)).trans ?_)
    by_cases hz : z ∈ Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)
    · have hz' : z.1 ∈ Ioo (0 : ℝ) b := hz.1
      have hEmb : (fun y => (G y).adjoint (e j)) = ⇑(∑ i, ψ i j) :=
        (coe_sum_testComponentEmbedding_kernelEntry G φ (fun _ _ => rfl) j).symm
      change (∑ i, covariantSpatialTestedRow q b ⇑(ψ i j) z) =
        covariantSpatialTestedRow q b (fun y => (G y).adjoint (e j)) z
      rw [hEmb]
      simp only [covariantSpatialTestedRow, indicator_of_mem hz, ContinuousMap.coe_sum,
        Finset.sum_apply, map_sum]
      have hqc : Continuous (fun y : Torus2 => q z.1 z.2 b y) :=
        (Proofs.continuous_fundamentalSol_spatial_pair_lp hq hz'.1 hz'.2 hbT).comp
          (continuous_const.prodMk continuous_id)
      have hint (i : Fin (Module.finrank ℝ E)) :
          Integrable (fun y : Torus2 => (q z.1 z.2 b y).adjoint (ψ i j y)) :=
        (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hqc).clm_apply
          (ψ i j).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      exact (integral_finsetSum _ (fun i _ => hint i)).symm
    · simp only [covariantSpatialTestedRow, indicator_of_notMem hz, Finset.sum_const_zero]
  · have hSumLp (j : Fin (Module.finrank ℝ E)) :
        (hW.cylindricalIntegration (F j) : Ω → ℝ) =ᵐ[P]
          fun ω => ∑ i, hW.cylindricalIntegration (J i j) ω := by
      dsimp only [F]
      rw [map_sum]
      exact Lp.coeFn_fun_finsetSum _ _
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (hTest i), ae_all_iff.2 hSumLp]
      with ω hTestω hSumω
    rw [pairKernel_eq_sum_matrixTests (Ψ ω) G hG, Finset.sum_comm]
    change _ = ∑ j, (hW.cylindricalIntegration (F j) : Ω → ℝ) ω • e j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul, hSumω j]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (real_inner_comm _ _).trans (hTestω i j)

end Pairing

section Higgs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The adjoint composition of the Higgs kernel recovers the exact outgoing
row on the earlier noise window. The upper slice has zero source-time measure. -/
theorem covariantSpatialTestedRow_adjoint_higgsTerminalSlice_ae_eq_rowOn
    (S : YMHSetting n 𝔤 V) {T b τ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    (hbτ : b < τ) (hτT : τ ≤ T) (x : Torus2) (j : Fin (Module.finrank ℝ V)) :
    covariantSpatialTestedRow K b
        (fun z => (K b z τ x).adjoint (stdOrthonormalBasis ℝ V j))
      =ᵐ[volume] cylindricalKernelRowOn (fun s y => K s y τ x) j 0 b := by
  have hne : ∀ᵐ p ∂(volume : Measure (ℝ × Torus2)), p.1 ≠ b :=
    Measure.quasiMeasurePreserving_fst.ae ((volume : Measure ℝ).ae_ne b)
  filter_upwards [hne] with z hz
  by_cases h : z.1 ∈ Ioo (0 : ℝ) b
  · have hA : z ∈ Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2) := ⟨h, mem_univ _⟩
    have hD : z ∈ (Prod.fst ⁻¹' Ioc (0 : ℝ) b : Set (ℝ × Torus2)) := Ioo_subset_Ioc_self h
    rw [covariantSpatialTestedRow, indicator_of_mem hA, cylindricalKernelRowOn,
      indicator_of_mem hD, cylindricalKernelRow_eq_adjoint]
    exact (Proofs.isCovHeatKernel_adjoint_comp_apply _ S.inner_rhoStar_left hK h.1 h.2 hbτ hτT
      (hB.1.mono fun p hp => ⟨⟨h.1.trans (h.2.trans_le hp.1.1), hp.1.2⟩, hp.2⟩)
      z.2 x _).symm
  · have hA : z ∉ Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2) := fun hz' => h hz'.1
    have hD : z ∉ (Prod.fst ⁻¹' Ioc (0 : ℝ) b : Set (ℝ × Torus2)) := fun hz' =>
      h ⟨hz'.1, lt_of_le_of_ne hz'.2 hz⟩
    rw [covariantSpatialTestedRow, indicator_of_notMem hA, cylindricalKernelRowOn,
      indicator_of_notMem hD]

/-- Pairing the actual uncut Higgs field with its outgoing kernel gives
the vector integral of the terminal row over the original noise window. -/
theorem exists_higgsLollipop_outgoing_sameWiener
    (S : YMHSetting n 𝔤 V) {T b τ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    (hb : 0 < b) (hbτ : b < τ) (hτT : τ ≤ T) (x : Torus2)
    (hW : IsCylindricalWiener 𝓕 P w) {Ψ : Ω → TestDual V}
    (hΨ : ∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
      (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        covariantSpatialTestedRow K b ⇑(testComponentEmbedding v φ) ∧
      (fun ω => inner ℝ v (Ψ ω φ)) =ᵐ[P]
        (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) :
    ∃ F : Fin (Module.finrank ℝ V) → cylindricalIntervalClosure V,
      (∀ j, (F j : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun s y => K s y τ x) j 0 b) ∧
      (fun ω => pairKernel (Ψ ω) (fun y => K b y τ x)) =ᵐ[P]
        hW.noiseHiggs.cylindricalVectorIntegral F := by
  have hG : ContDiff ℝ (⊤ : ℕ∞) (fun y => K b (torusProj y) τ x) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    rw [← contDiffOn_univ]
    exact hK.1.comp (contDiff_const.prodMk (contDiff_id.prodMk
      (contDiff_const.prodMk contDiff_const))).contDiffOn
      (fun _ _ => ⟨hb, hbτ, hτT⟩)
  obtain ⟨F, hF, hPair⟩ :=
    hW.noiseHiggs.exists_pairKernel_eq_cylindricalVectorIntegral_of_uncutTests
      (hbτ.le.trans hτT) (show IsFundamentalSolOn _ T K from hK)
      (G := fun y => K b y τ x) hG hΨ
  exact ⟨F, fun j => (hF j).trans
    (covariantSpatialTestedRow_adjoint_higgsTerminalSlice_ae_eq_rowOn S hB hK hbτ hτT x j), hPair⟩

private theorem norm_sq_higgsLollipop_rowOn_le_log
    {C : ℝ} (hC : 0 ≤ C)
    (hDiag : ∀ r : ℝ, 0 < r → r ≤ 2 → torusHeatKernel (2 * r) 0 ≤ C / r)
    (S : YMHSetting n 𝔤 V) {T a b τ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbτ : b < τ) (hτT : τ ≤ T) (hτ₂ : τ ≤ 2)
    (x : Torus2) (j : Fin (Module.finrank ℝ V)) {F : cylindricalIntervalClosure V}
    (hF : (F : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (fun s y => K s y τ x) j a b) :
    ‖F‖ ^ 2 ≤ C * Real.log ((τ - a) / (τ - b)) := by
  have hInt (s : ℝ) (hs : s ∈ Ioc a b) :
      Integrable (fun y : Torus2 => ‖K s y τ x‖ ^ 2) := by
    have hm := Proofs.memLp_fundamentalSol_row (show IsFundamentalSolOn _ T K from hK)
      (ha.trans_lt hs.1) (hs.2.trans_lt hbτ) hτT x
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hBslice (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) T) : ContDiff ℝ 1 (B r ∘ torusProj) := by
    have hh : ContDiff ℝ 1 (fun x : Fin 2 → ℝ => (r, x)) := contDiff_const.prodMk contDiff_id
    exact contDiffOn_univ.mp ((hB.1.of_le (by simp)).comp hh.contDiffOn
      (fun _ _ => ⟨hr, mem_univ _⟩))
  have hMass (s : ℝ) (hs : s ∈ Ioc a b) :
      (∫ y : Torus2, ‖K s y τ x‖ ^ 2) ≤ C * (τ - s)⁻¹ := by
    have hs₀ : 0 < s := ha.trans_lt hs.1
    have hsτ : s < τ := hs.2.trans_lt hbτ
    have hδ : 0 < τ - s := sub_pos.2 hsτ
    have hHeat : Continuous (fun y : Torus2 => torusHeatKernel (τ - s) (x - y) ^ 2) :=
      ((continuous_torusHeatKernel hδ).comp (continuous_const.sub continuous_id)).pow 2
    calc
      _ ≤ ∫ y, torusHeatKernel (τ - s) (x - y) ^ 2 := by
        refine integral_mono (hInt s hs)
          (hHeat.integrable_of_hasCompactSupport (.of_compactSpace _)) fun y => ?_
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        exact Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew
          _ S.inner_rhoStar_left hK hs₀ hsτ hτT
          (fun r hr => hBslice r ⟨hs₀.trans hr.1, hr.2.le.trans hτT⟩) y x
      _ = _ := Proofs.integral_torusHeatKernel_sub_sq hδ x
      _ ≤ C / (τ - s) := hDiag _ hδ ((sub_le_self _ hs₀.le).trans hτ₂)
      _ = _ := div_eq_mul_inv _ _
  have hLog : 0 ≤ Real.log ((τ - a) / (τ - b)) :=
    Real.log_nonneg ((one_le_div (sub_pos.2 hbτ)).2 (sub_le_sub_left hab τ))
  exact norm_sq_lagBandClosure_le_of_lintegral hF (mul_nonneg hC hLog)
    (lintegral_enorm_sq_cylindricalKernelRowOn_le_log
      (fun s y => K s y τ x) j hab hbτ hC hInt hMass)

private theorem sum_fin_le_card_mul {d : ℕ} {f : Fin d → ℝ} {M : ℝ}
    (hf : ∀ j, f j ≤ M) : (∑ j, f j) ≤ (d : ℝ) * M := by
  exact (Finset.sum_le_sum fun j _ => hf j).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- The outgoing Higgs pairing on a continuous flow has the fixed-point
Gaussian moment with the logarithmic row mass (TeX L10819–10853). -/
theorem exists_const_eLpNorm_higgsLollipop_outgoing_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : YMHSetting n 𝔤 V) {T b τ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Ioc 0 T) B →
        ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K →
          0 < b → b < τ → τ ≤ T → τ ≤ 2 →
          ∀ (x : Torus2) (hW : IsCylindricalWiener 𝓕 P w) {Ψ : Ω → TestDual V},
          (∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
            (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
              covariantSpatialTestedRow K b ⇑(testComponentEmbedding v φ) ∧
            (fun ω => inner ℝ v (Ψ ω φ)) =ᵐ[P]
              (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) →
          ∀ p : ℝ, 2 ≤ p →
            eLpNorm (fun ω => pairKernel (Ψ ω) (fun y => K b y τ x)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (Real.sqrt ((p + 2) * (Module.finrank ℝ V : ℝ) *
                (C * Real.log (τ / (τ - b))))) := by
  obtain ⟨C, hC, hDiag⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  refine ⟨C, hC, ?_⟩
  intro S T b τ B hB K hK hb hbτ hτT hτ₂ x hW Ψ hΨ p hp
  obtain ⟨F, hF, hPair⟩ := exists_higgsLollipop_outgoing_sameWiener S hB hK hb hbτ hτT x hW hΨ
  have hSq (j : Fin (Module.finrank ℝ V)) : ‖F j‖ ^ 2 ≤ C * Real.log (τ / (τ - b)) := by
    simpa only [sub_zero] using
      norm_sq_higgsLollipop_rowOn_le_log hC.le hDiag S hB hK le_rfl hb.le hbτ hτT hτ₂ x j (hF j)
  have hTrace : (∑ j, ‖F j - 0‖ ^ 2) ≤ (Module.finrank ℝ V : ℝ) * (C * Real.log (τ / (τ - b))) := by
    simpa only [sub_zero] using sum_fin_le_card_mul hSq
  have hZero : (fun ω => hW.noiseHiggs.cylindricalVectorIntegral F ω -
      hW.noiseHiggs.cylindricalVectorIntegral (fun _ => 0) ω) =ᵐ[P]
        hW.noiseHiggs.cylindricalVectorIntegral F := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω
    have h₀ : hW.noiseHiggs.cylindricalVectorIntegral (fun _ => 0) ω = 0 := by
      simp only [IsCylindricalWiener.cylindricalVectorIntegral, map_zero, hω, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero]
    rw [h₀, sub_zero]
  rw [eLpNorm_congr_ae (hPair.trans hZero.symm)]
  refine (hW.noiseHiggs.eLpNorm_sub_cylindricalVectorIntegral_le_trace_add_two F _ hp).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hTrace (by linarith only [hp])

/-- At common terminal time the outgoing Higgs increment comes from just the
intervening source window, giving the time increment used at TeX L11643–11654. -/
theorem exists_const_eLpNorm_sub_higgsLollipop_sameTerminal_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : YMHSetting n 𝔤 V) {T b₁ b₂ τ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Ioc 0 T) B →
        ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K →
          0 < b₁ → b₁ ≤ b₂ → b₂ < τ → τ ≤ T → τ ≤ 2 →
          ∀ (x : Torus2) (hW : IsCylindricalWiener 𝓕 P w) {Ψ : ℝ → Ω → TestDual V},
          (∀ b ∈ ({b₁, b₂} : Set ℝ), ∀ (φ : testFunctions) (v : V),
            ∃ J : cylindricalIntervalClosure V,
              (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
                covariantSpatialTestedRow K b ⇑(testComponentEmbedding v φ) ∧
              (fun ω => inner ℝ v (Ψ b ω φ)) =ᵐ[P]
                (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) →
          ∀ p : ℝ, 2 ≤ p →
            eLpNorm (fun ω => pairKernel (Ψ b₂ ω) (fun y => K b₂ y τ x) -
              pairKernel (Ψ b₁ ω) (fun y => K b₁ y τ x)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (Real.sqrt ((p + 2) * (Module.finrank ℝ V : ℝ) *
                (C * ((b₂ - b₁) / (τ - b₂))))) := by
  obtain ⟨C, hC, hDiag⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  refine ⟨C, hC, ?_⟩
  intro S T b₁ b₂ τ B hB K hK hb₁ hb₁₂ hb₂τ hτT hτ₂ x hW Ψ hΨ p hp
  obtain ⟨F₁, hF₁, hPair₁⟩ := exists_higgsLollipop_outgoing_sameWiener
    S hB hK hb₁ (hb₁₂.trans_lt hb₂τ) hτT x hW (hΨ b₁ (by simp))
  obtain ⟨F₂, hF₂, hPair₂⟩ := exists_higgsLollipop_outgoing_sameWiener
    S hB hK (hb₁.trans_le hb₁₂) hb₂τ hτT x hW (hΨ b₂ (by simp))
  have hSq (j : Fin (Module.finrank ℝ V)) :
      ‖F₂ j - F₁ j‖ ^ 2 ≤ C * ((b₂ - b₁) / (τ - b₂)) := by
    have hRow : ((F₂ j - F₁ j : cylindricalIntervalClosure V) :
          Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun s y => K s y τ x) j b₁ b₂ := by
      rw [Submodule.coe_sub]
      exact ae_sub_cylindricalKernelRowOn_of_le _ j hb₁.le hb₁₂ _ _ (hF₂ j) (hF₁ j)
    exact (norm_sq_higgsLollipop_rowOn_le_log hC.le hDiag S hB hK
      hb₁.le hb₁₂ hb₂τ hτT hτ₂ x j hRow).trans
      (mul_le_mul_of_nonneg_left (log_terminalLag_le_length_div hb₁₂ hb₂τ) hC.le)
  calc
    _ = eLpNorm (fun ω => hW.noiseHiggs.cylindricalVectorIntegral F₂ ω -
        hW.noiseHiggs.cylindricalVectorIntegral F₁ ω) (ENNReal.ofReal p) P :=
      eLpNorm_congr_ae (hPair₂.sub hPair₁)
    _ ≤ _ := ?_
  refine (hW.noiseHiggs.eLpNorm_sub_cylindricalVectorIntegral_le_trace_add_two F₂ F₁ hp).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (sum_fin_le_card_mul hSq) (by linarith only [hp])

end Higgs

end YangMillsGlobal

end
