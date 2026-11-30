/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts
public import YangMillsGlobal.Frozen.Section5.DeterministicIterationCurvatureDerivativeBound
public import YangMillsGlobal.Frozen.SYMHEps.PairKernel
public import YangMillsGlobal.Stochastic.DerivativeCurvatureBandMoments
public import YangMillsGlobal.Stochastic.LollipopDifference
public import YangMillsGlobal.YMFlow.RoughBackgroundSameWitnessCurvature

import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.Analysis.InnerProductSpace.Trace
import YangMillsGlobal.Deterministic.DecreaseEnergy
import YangMillsGlobal.Deterministic.IterationCurvatureDerivative
import YangMillsGlobal.Deterministic.IterationSystemBounds
import YangMillsGlobal.Frozen.Section5.DeterministicSystemUniqueness
import YangMillsGlobal.Frozen.Section11.CloseYMConnection
import YangMillsGlobal.Frozen.Section11.TauSmallness
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.OrdinaryCertificate
import YangMillsGlobal.Global.OrdinaryForecastMajorant
import YangMillsGlobal.Global.OrdinaryRoughJumpThree
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.CylindricalLollipopSpatialGradient
import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
import YangMillsGlobal.Stochastic.JumpCurlSplit
import YangMillsGlobal.Stochastic.NearYMDecay
import YangMillsGlobal.Stochastic.NoiseProjectionWick
import YangMillsGlobal.Stochastic.NearYMWholeSlabDecay
import YangMillsGlobal.Stochastic.NearYMDecayExpectation
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.SlabFieldChaos
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Near-Yang–Mills bounds for the modified iteration -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified
variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#98; TeX L14139–14145). Activity supplies the half-window length,
the small decrease inequality, and the strict bounds by both cutoffs. -/
theorem activeHalfDelay_spec_internal {Cchange Dec : ℝ} {T : ℝ≥0}
    (h : halfDelay ε δ Cchange Dec T ≠ 0) :
    (halfDelay ε δ Cchange Dec T : ℝ) = (T : ℝ) / 2 ∧
      Dec ≤ (16 * Cchange + 1) * (T : ℝ)⁻¹ ∧ (T : ℝ) < min δ ε := by
  unfold halfDelay at h ⊢
  split at h
  · rename_i hBounds
    exact ⟨by rw [ite_eq_left hBounds]; simp, hBounds⟩
  · exact (h rfl).elim

/-- Internal (#98; TeX L14760–14771). On the active strict-subcap branch, the
smooth restart has the curvature-only horizon and the terminal curvature lower bound. -/
theorem activeStrictSubcap_curvature_internal (S : YMHSetting n 𝔤 V) (k : Coefficients)
    (hε : 0 < ε) (hChange : 0 ≤ k.Cchange) (hγ₀ : 2 < γ₀) (hγ₀' : γ₀ < 5 / 2)
    (hγ₁ : 0 ≤ k.γ₁) (hc₄ : 0 ≤ k.c₄) (hcᵣ : 0 < k.cᵣ) :
    ∃ δ₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀,
    ∀ (D : ModifiedData S ϰ a ε δ γ₀) (b : RestartState S ϰ a ε δ γ₀),
      let T : ℝ := stateCap S ϰ a ε δ γ₀ b
      let d := D.base.plan b
      IsSmoothYMFlowFrom S b.val.1.Aplus d.Bplus →
      plannedHalf D k b ≠ 0 → T < (b.val.2 : ℝ)⁻¹ →
      T = (min (timeScale1 S ε δ (rOf ϰ) γ₀ b.val.1.Aplus 0)
        (timeScale2 S ε b.val.1.Aplus)).toReal ∧
      c * |Real.log T| / T ≤ curvatureL2 S (d.Bplus T) := by
  obtain ⟨δ₀, hδ₀, c, hc, hClose⟩ := close_YM_connection S
    (r := rOf ϰ) hε hChange hγ₀ hγ₀' hγ₁ hc₄ hcᵣ
  refine ⟨δ₀, hδ₀, c, hc, ?_⟩
  intro δ hδ D b T d hFlow hActive hStrict
  have hHalf := activeHalfDelay_spec_internal hActive
  have hH : Continuous b.val.1.Hplus :=
    continuous_of_continuous_comp_torusProj b.property.2.2.1.continuous
  obtain ⟨hScale, hLower⟩ := hClose hδ.1 hδ.2 b.property.1 hFlow hH hStrict hHalf.2.1
  have hFin : timeScale1 S ε δ (rOf ϰ) γ₀ b.val.1.Aplus b.val.1.Hplus ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ (rOf ϰ) γ₀ _ _)
  have hCap₂ : ENNReal.ofReal T ≤ timeScale2 S ε b.val.1.Aplus := by
    dsimp only [T, stateCap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact ne_top_of_le_ne_top hFin ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨?_, hLower hHalf.2.2⟩
  change ENNReal.ofReal T = _ at hScale
  rw [min_eq_left (hScale.symm ▸ hCap₂), ← hScale, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]

/-- Internal (#98; TeX L14764–14771). The active decrease bounds the smooth
spacetime dissipation with the coefficient required for the whole-slab decay. -/
theorem activeHalfDelay_dissipation_internal (D : ModifiedData S ϰ a ε δ γ₀)
    (k : Coefficients) (b : RestartState S ϰ a ε δ γ₀)
    (hChange : 0 ≤ k.Cchange) (hc₄ : 0 ≤ k.c₄) (hcᵣ : 0 ≤ k.cᵣ)
    (hActive : plannedHalf D k b ≠ 0) :
    let T : ℝ := stateCap S ϰ a ε δ γ₀ b
    nearYMWholeSlab_dissipation S (D.base.plan b).Bplus 0 T ≤
      Real.sqrt (16 * k.Cchange + 1) / Real.sqrt T := by
  intro T
  let d := D.base.plan b
  let I := ∫ s in Ioc 0 T, ∫ x : Torus2, ‖covDivCurvature S (d.Bplus s) x‖ ^ 2
  have hI : 0 ≤ I := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hDec : 2 * I ≤ decrease D k b T := by
    unfold decrease deterministicDecrease
    dsimp only
    have hR : 0 ≤ (if 1 ≤ (eLpNorm b.val.1.Hplus (ENNReal.ofReal (rOf ϰ)) volume).toReal
        then k.cᵣ * (eLpNorm b.val.1.Hplus (ENNReal.ofReal (rOf ϰ)) volume).toReal ^ (3 + 2 : ℝ) * T
        else 0) := by
      split <;> positivity [NNReal.coe_nonneg (stateCap S ϰ a ε δ γ₀ b)]
    have hQ : 0 ≤ (if 1 ≤ (eLpNorm b.val.1.Hplus 4 volume).toReal then
        max (k.γ₁ * (eLpNorm (D.large b T) 4 volume).toReal ^ (k.γ₁ - 4) *
          higgsFourDissipation S T (d.B + d.C) (D.large b))
          (k.c₄ * (eLpNorm b.val.1.Hplus 4 volume).toReal ^ (k.γ₁ + 2) * T) else 0) := by
      split
      · exact le_trans (by positivity [NNReal.coe_nonneg (stateCap S ϰ a ε δ γ₀ b)])
          (le_max_right _ _)
      · exact le_rfl
    change 2 * I ≤ _
    linarith only [hR, hQ]
  have hBound := hDec.trans (activeHalfDelay_spec_internal hActive).2.1
  change Real.sqrt I ≤ _
  rw [← Real.sqrt_div (by positivity : 0 ≤ 16 * k.Cchange + 1), div_eq_mul_inv]
  exact Real.sqrt_le_sqrt (by linarith only [hBound, hI])

/-- Internal (#98; TeX L14768–14798). The smooth member of the first-half comparison
uses D on the closed slab, with its coefficient and logarithmic exponent fixed before δ. -/
theorem nearYM_smoothWholeSlab_internal (S : YMHSetting n 𝔤 V) :
    wholeSlabDecayGoal S :=
  wholeSlabDecay_internal S

/-- Internal (#98; TeX L14768–14798). A smooth restart at the curvature-only cap
satisfies the smooth loss-factor bound used in the whole-slab estimate. -/
theorem nearYM_activeSmoothLoss_internal (S : YMHSetting n 𝔤 V)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ∃ ε₁ > (0 : ℝ),
    ∀ {ε δ r γ₀ T : ℝ} {A : Torus2 → OneFormVal 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤},
      ε ∈ Ioc 0 ε₁ → 0 < δ → IsSmoothYMFlowFrom S A B →
      T = (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal →
      lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) := by
  filter_upwards [(tau_smallness S).2 C₀ hC₀] with ϰ ⟨ε₁, hε₁, hLoss⟩
  exact ⟨ε₁, hε₁, fun hε hδ hFlow hT => hT.symm ▸ hLoss hε hδ hFlow⟩

local notation "Conn" => OneFormVal 𝔤
local notation "Kern" => (ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn)

/-- Internal (#98; TeX L14773–14812). The selected rough transfer is the
positive-lag kernel pairing of the planned connection at the midpoint. -/
theorem nearYM_transfer_eq_midpointPairing_internal {D : ModifiedData S ϰ a ε δ γ₀}
    {k : Coefficients} {χ ρ : ℝ → ℝ} {i : Input S ϰ a ε δ γ₀} {w : ℝ → TestDual Noise}
    (hκ : 0 < kappaOf ϰ) (hκ₂ : kappaOf ϰ ≤ 2) (hActive : plannedHalf D k i.1 ≠ 0)
    (hWin : WindowData D k χ ρ i w) :
    let T : ℝ := stateCap S ϰ a ε δ γ₀ i.1
    let d := D.base.plan i.1
    0 < T → IsYMFlowOn S (Ioc 0 T) d.B → IsCovHeatKernelCurv S S.bracket T d.B d.q →
    ∀ y, D.transfer i y = pairKernel (D.fullA i (T / 2)) (fun x => d.q (T / 2) x T y) := by
  intro T d hT hB hq y
  have hHalf : (plannedHalf D k i.1 : ℝ) = T / 2 := (activeHalfDelay_spec_internal hActive).1
  unfold WindowData at hWin
  rw [hHalf] at hWin
  obtain ⟨_, v, hv, hV⟩ := hWin.2.2 (half_pos hT)
  have hh : T - T / 2 = T / 2 := by ring
  rw [hh] at hv hV
  have hShift : IsYMFlowOn S (Icc 0 (T / 2)) (fun s => d.B (T / 2 + s)) :=
    (IsYMFlowOn.comp_const_add hB (T / 2)).mono fun s hs =>
      show T / 2 + s ∈ Ioc (0 : ℝ) T from ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hAdd : T / 2 + T / 2 = T := by ring
  have hPair := lollipop_propagation_eq_pairKernel hShift hq (half_pos hT) hAdd.le
    hκ hκ₂ hv ⟨half_pos hT, le_rfl⟩ y
  rw [hAdd, hV] at hPair
  exact hPair

/-- Internal (#98; TeX L14773–14812). For a fixed rough slab, the midpoint
kernel pairing is the first-half convolution of the same connection noise. -/
theorem nearYM_roughMidpoint_pairing_sameNoise_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) {ϰ T : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hT : T ∈ Ioc (0 : ℝ) (1 / 128))
    {B : ℝ → Torus2 → Conn} {A₀ : TestDual Conn} (hI : IsInitialClassFlow S (kappaOf ϰ) T A₀ B)
    {q : Kern} (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} (hp : IsCovHeatKernel (higgsAct S) T B p)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (Utest : Ω → TestDual Conn)
    (hU : ∀ᵐ sample ∂P, ∃ (F : ℝ → TestDual Conn) (H : ℝ → TestDual V),
      IsLinearLimit ϰ T χ ρ q p (W sample) F H ∧ Utest sample = F (T / 2)) :
    ∃ Y : Torus2 × Ω → Conn, StronglyMeasurable Y ∧
      MemLp Y 2 ((volume : Measure Torus2).prod P) ∧
      (∀ x, ∀ᵐ sample ∂P, Tendsto
        (fun r => noisePathIntegral (noiseConn ∘ W sample) (fun s y => q s y T x) r (T / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (Y (x, sample)))) ∧
      ∀ x, ∀ᵐ sample ∂P, pairKernel (Utest sample) (fun y => q (T / 2) y T x) = Y (x, sample) := by
  let b : ℝ≥0 := ⟨T / 2, (half_pos hT.1).le⟩
  have hb : (0 : ℝ) < b := half_pos hT.1
  have hbT : (b : ℝ) < T := half_lt_self hT.1
  have hbSmall : (b : ℝ) ∈ Ioc (0 : ℝ) (1 / 128) := ⟨hb, hbT.le.trans hT.2⟩
  have hFlow : IsYMFlowOn S (Ioc 0 T) B := hI.1.2.1
  have hIb := hI.mono_horizon hb hbT.le
  have hqb := IsCovHeatKernelCurv.mono_horizon S S.bracket hbT.le hq
  have hpb : IsCovHeatKernel (higgsAct S) b B p := IsFundamentalSolOn.mono_horizon hbT.le hp
  have hUb : ∀ᵐ sample ∂P, ∃ (F : ℝ → TestDual Conn) (H : ℝ → TestDual V),
      IsLinearLimit ϰ b χ ρ q p (W sample) F H ∧ Utest sample = F b := by
    filter_upwards [hU] with sample ⟨F, H, hLim, hTest⟩
    exact ⟨F, H, isLinearLimit_restrict_internal S hb hbT.le hT.2 hχ q p hLim, hTest⟩
  obtain ⟨Λ, hΛ, hTest⟩ := roughJump_cutoff_endpoint_internal S hW hκ hκ₁ hbSmall
    hIb hqb hpb hχ hρ Utest hUb
  let K (x : Torus2) (s : ℝ) (y : Torus2) := q s y T x
  have hSmooth (x : Torus2) : KernelSmoothOnTailsFrom (K x) 0 b := by
    obtain ⟨ξ, hξ⟩ := torusProj_surjective x
    intro r hr
    refine ⟨Ioo 0 T, isOpen_Ioo, fun s hs => ⟨hr.1.trans_le hs.1, hs.2.trans_lt hbT⟩, ?_⟩
    let f (z : ℝ × (Fin 2 → ℝ)) := (z.1, z.2, T, ξ)
    have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
      contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_const))
    have hMaps : MapsTo f (Ioo 0 T ×ˢ (univ : Set (Fin 2 → ℝ)))
        {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T} := fun _ hz => ⟨hz.1.1, hz.1.2, le_rfl⟩
    simpa only [K, f, hξ, Function.comp_def] using hq.1.comp hf.contDiffOn hMaps
  obtain ⟨_, hInt, _⟩ := hI.exists_integral_curvatureSup_le hκ₁
  obtain ⟨C, hC, hHeat⟩ := exists_torusHeatKernel_le_div_of_le_one
  let A := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let N (t : ℝ) := ⨆ y : Torus2, ‖curvature S (B t) y 0 1‖
  let M := Real.exp (A * (∫ t in (0 : ℝ)..T, N t)) * (C / (T - b))
  have hBound (x : Torus2) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (b : ℝ)) (y : Torus2) :
      ‖K x s y‖ ≤ M := by
    have hsT := hs.2.trans_lt hbT
    have hLag := sub_pos.mpr hsT
    have hLag₁ : T - s ≤ 1 := by linarith only [hs.1, hT.2]
    have hMono : (∫ r in s..T, N r) ≤ ∫ r in (0 : ℝ)..T, N r :=
      intervalIntegral.integral_mono_interval hs.1.le hsT.le le_rfl
        (ae_of_all _ fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hInt
    refine (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel
      S hFlow hq hs.1 hsT le_rfl y x).trans ?_
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hMono (by positivity)))
      ((hHeat hLag hLag₁ (x - y)).trans
        (div_le_div_of_nonneg_left (zero_le_one.trans hC) (sub_pos.mpr hbT)
          (sub_le_sub_left hs.2 T))) (torusHeatKernel_pos hLag _).le (Real.exp_pos _).le
  have hCont (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (b : ℝ)) (y : Torus2) :
      Continuous (fun x => K x s y) :=
    (Proofs.continuous_fundamentalSol_spatial_pair_lp hq hs.1 (hs.2.trans_lt hbT) le_rfl).comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨Y, hY, hPath⟩ := hW.noiseConn.exists_stronglyMeasurable_slabField
    le_rfl hb hSmooth hBound hCont
  refine ⟨Y, hY, hW.noiseConn.memLp_slabField le_rfl hb hSmooth hBound hY.aestronglyMeasurable
    hPath, hPath, fun x => ?_⟩
  have hK : ContDiff ℝ (⊤ : ℕ∞) ((fun y => q b y T x) ∘ torusProj) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    exact hq.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const (c := (T, ξ)))))
      (fun _ => ⟨hb, hbT, le_rfl⟩)
  let hRow (j : Fin (Module.finrank ℝ Conn)) :=
    memLp_cylindricalKernelRowOn_of_norm_le (hSmooth x) (hBound x) j
  let F (j : Fin (Module.finrank ℝ Conn)) :=
    cylindricalKernelInputFrom le_rfl hb (hSmooth x) (hRow j)
  have hF (j : Fin (Module.finrank ℝ Conn)) :
      (F j : Lp Conn 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        spatialTestedRow q b (fun y => (q b y T x).adjoint (stdOrthonormalBasis ℝ Conn j)) :=
    (hRow j).coeFn_toLp.trans
      (spatialTestedRow_adjoint_terminalSlice_ae_eq_rowOn S hFlow hq hbT le_rfl x j).symm
  have hPair := hW.noiseConn.ae_pairKernel_eq_sum_cylindricalIntegration_of_tested hK hΛ hTest F hF
  have hDirect := hW.noiseConn.ae_eq_vectorIntegralFrom_of_pathwise_tendsto
    le_rfl hb (hSmooth x) hRow (hPath x)
  filter_upwards [hPair, hDirect] with sample hPair hDirect
  exact hPair.trans hDirect.symm

/-- Internal (#98; TeX L14773–14812). On a frozen incoming state, the
selected continuous transfer itself represents the first-half convolution. -/
theorem nearYM_fixedTransfer_sameNoise_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) {D : ModifiedData S ϰ a ε δ γ₀}
    {k : Coefficients} {b : RestartState S ϰ a ε δ γ₀}
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hActive : plannedHalf D k b ≠ 0)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    {i : Ω → Input S ϰ a ε δ γ₀} (hi : ∀ sample, (i sample).1 = b)
    (hWin : ∀ᵐ sample ∂P, WindowData D k χ ρ (i sample) (W sample))
    (hV : Measurable[mΩ, borel C(Torus2, Conn)] (D.transfer ∘ i)) :
    let T : ℝ := stateCap S ϰ a ε δ γ₀ b
    let d := D.base.plan b
    T ∈ Ioc (0 : ℝ) (1 / 128) → IsInitialClassFlow S (kappaOf ϰ) T d.A₀ d.B →
    IsCovHeatKernelCurv S S.bracket T d.B d.q → IsCovHeatKernel (higgsAct S) T d.B d.p →
    let Y (z : Torus2 × Ω) := D.transfer (i z.2) z.1
    StronglyMeasurable Y ∧ MemLp Y 2 ((volume : Measure Torus2).prod P) ∧
      (∀ sample, Continuous (fun x => Y (x, sample))) ∧
      ∀ x, ∀ᵐ sample ∂P, Tendsto
        (fun r => noisePathIntegral (noiseConn ∘ W sample) (fun s y => d.q s y T x) r (T / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (Y (x, sample))) := by
  intro T d hT hI hq hp Y
  let : MeasurableSpace Conn := borel Conn
  let : BorelSpace Conn := ⟨rfl⟩
  let : MeasurableSpace C(Torus2, Conn) := borel _
  let : BorelSpace C(Torus2, Conn) := ⟨rfl⟩
  let U (sample : Ω) := D.fullA (i sample) (T / 2)
  have hU : ∀ᵐ sample ∂P, ∃ (F : ℝ → TestDual Conn) (H : ℝ → TestDual V),
      IsLinearLimit ϰ T χ ρ d.q d.p (W sample) F H ∧ U sample = F (T / 2) := by
    filter_upwards [hWin] with sample hWindow
    unfold WindowData at hWindow
    have h := hWindow.1
    rw [hi sample] at h
    exact ⟨_, _, h, rfl⟩
  obtain ⟨Z, hZ, hZ₂, hPath, hPair⟩ := nearYM_roughMidpoint_pairing_sameNoise_internal S hW
    hκ hκ₁ hT hI hq hp hχ hρ U hU
  have hY : StronglyMeasurable Y := by
    have hEval : Continuous (fun z : C(Torus2, Conn) × Torus2 => z.1 z.2) := continuous_eval
    exact (hEval.measurable.comp
      ((hV.comp measurable_snd).prodMk measurable_fst)).stronglyMeasurable
  have hYZ (x : Torus2) : ∀ᵐ sample ∂P, Y (x, sample) = Z (x, sample) := by
    filter_upwards [hWin, hPair x] with sample hWindow hx
    have hActive' : plannedHalf D k (i sample).1 ≠ 0 := by rw [hi sample]; exact hActive
    have h := nearYM_transfer_eq_midpointPairing_internal hκ (hκ₁.le.trans (by norm_num))
      hActive' hWindow
    dsimp only at h
    rw [hi sample] at h
    exact (h hT.1 hI.1.2.1 hq x).trans hx
  have hProd : Y =ᵐ[(volume : Measure Torus2).prod P] Z :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hY.measurable hZ.measurable)).2
      (ae_of_all _ hYZ)
  refine ⟨hY, hZ₂.ae_eq hProd.symm, fun sample => (D.transfer (i sample)).continuous, fun x => ?_⟩
  filter_upwards [hPath x, hYZ x] with sample hpath heq
  exact heq.symm ▸ hpath

private theorem nearYM_adjointOneForm_inv (S : YMHSetting n 𝔤 V) (g : S.G) (v : Conn) :
    Proofs.adjointOneFormOperator S g⁻¹ (Proofs.adjointOneFormOperator S g v) = v := by
  apply PiLp.ext
  intro i
  simp only [Proofs.adjointOneFormOperator_apply, ← S.matrixAdjointOperator_mul, inv_mul_cancel]
  apply S.ι_injective
  rw [S.iota_matrixAdjointOperator, inv_one]
  change S.matrixOf 1 * S.ι (v i) * S.matrixOf 1 = _
  rw [S.matrixOf_one, one_mul, mul_one]

/-- Internal (#98; TeX L14805–14812). Source gauge rotation preserves the
finite covariance trace of an adjoint one-form kernel on each frozen slab. -/
theorem nearYM_sourceGauge_trace_internal (S : YMHSetting n 𝔤 V) (g : S.G)
    (Q A : Conn →L[ℝ] Conn) :
    let e := stdOrthonormalBasis ℝ Conn
    (∑ j, inner ℝ (Q (Proofs.adjointOneFormOperator S g (e j)))
      (A (Q (Proofs.adjointOneFormOperator S g (e j))))) =
    ∑ j, inner ℝ (Q (e j)) (A (Q (e j))) := by
  intro e
  let G := Proofs.adjointOneFormOperator S g
  let G' := Proofs.adjointOneFormOperator S g⁻¹
  have hLeft : Function.LeftInverse G' G := nearYM_adjointOneForm_inv S g
  have hRight : Function.RightInverse G' G := by
    intro v
    simpa only [G, G', inv_inv] using nearYM_adjointOneForm_inv S g⁻¹ v
  let giso : Conn ≃ₗᵢ[ℝ] Conn :=
    { toLinearEquiv := LinearEquiv.ofLinearMap G.toLinearMap G'.toLinearMap
        (LinearMap.ext hRight) (LinearMap.ext hLeft)
      norm_map' := Proofs.adjointOneFormOperator_norm_eq S g }
  let M := Q.adjoint.comp (A.comp Q)
  have hInner (v : Conn) : inner ℝ (Q v) (A (Q v)) = inner ℝ v (M v) :=
    (ContinuousLinearMap.adjoint_inner_right Q v (A (Q v))).symm
  simp_rw [hInner]
  change (∑ j, inner ℝ ((e.map giso) j) (M.toLinearMap ((e.map giso) j))) =
    ∑ j, inner ℝ (e j) (M.toLinearMap (e j))
  exact (LinearMap.trace_eq_sum_inner M.toLinearMap (e.map giso)).symm.trans
    (LinearMap.trace_eq_sum_inner M.toLinearMap e)

/-- Internal (#98; TeX L14802–14809). Rotating the terminal curvature and
pulling the transfer back by the inverse terminal gauge preserve the pairing. -/
theorem nearYM_terminalGauge_pairing_internal (S : YMHSetting n 𝔤 V) (g : S.G)
    (F : 𝔤) (v : Conn) :
    inner ℝ (S.matrixAdjointOperator g F) (S.bracket (v 0) (v 1)) =
      inner ℝ F (S.bracket (Proofs.adjointOneFormOperator S g⁻¹ v 0)
        (Proofs.adjointOneFormOperator S g⁻¹ v 1)) := by
  let u := Proofs.adjointOneFormOperator S g⁻¹ v
  have hv : Proofs.adjointOneFormOperator S g u = v := by
    simpa only [u, inv_inv] using nearYM_adjointOneForm_inv S g⁻¹ v
  conv_lhs =>
    rw [← hv]
    simp only [Proofs.adjointOneFormOperator_apply]
    rw [← S.matrixAdjointOperator_bracket]
  exact inner_matrixAdjointOperator S g _ _

/-- Internal (#98; TeX L14805–14812). The quadratic expectation of a
jointly measurable first-half field is its deterministic covariance trace. -/
theorem nearYM_slab_quadraticTrace_internal
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Conn}
    (hW : IsCylindricalWiener 𝓕 P W) {b : ℝ≥0} (hb : (0 : ℝ) < b)
    {K : Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    (hSmooth : ∀ x, KernelSmoothOnTailsFrom (K x) 0 b)
    {C : ℝ} (hBound : ∀ x s, s ∈ Ioc (0 : ℝ) (b : ℝ) → ∀ y, ‖K x s y‖ ≤ C)
    {Z : Torus2 × Ω → Conn} (hZ : StronglyMeasurable Z)
    (hPath : ∀ x, ∀ᵐ sample ∂P, Tendsto
      (fun r => noisePathIntegral (W sample) (K x) r b) (𝓝[>] (0 : ℝ)) (𝓝 (Z (x, sample))))
    {A : Torus2 → Conn →L[ℝ] Conn} (hA : Continuous A) :
    let cost sample := ∫ x : Torus2, inner ℝ (Z (x, sample)) (A x (Z (x, sample)))
    Integrable cost P ∧ (∫ sample, cost sample ∂P) =
      ∫ x : Torus2, ∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ),
        ∑ j, inner ℝ (K x z.1 z.2 (stdOrthonormalBasis ℝ Conn j))
          (A x (K x z.1 z.2 (stdOrthonormalBasis ℝ Conn j))) := by
  intro cost
  let : NormedAddCommGroup (Conn →L[ℝ] Conn) := ContinuousLinearMap.toNormedAddCommGroup
  let Q (z : Torus2 × Ω) := inner ℝ (Z z) (A z.1 (Z z))
  let e := stdOrthonormalBasis ℝ Conn
  have hZ₂ := hW.memLp_slabField le_rfl hb hSmooth hBound hZ.aestronglyMeasurable hPath
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  have hEval : Continuous (fun z : (Conn →L[ℝ] Conn) × Conn => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hQm : StronglyMeasurable Q := hZ.inner (hEval.comp_stronglyMeasurable
    ((hA.stronglyMeasurable.comp_measurable measurable_fst).prodMk hZ))
  have hQ : Integrable Q ((volume : Measure Torus2).prod P) := by
    apply (hZ₂.norm.integrable_sq.const_mul M).mono' hQm.aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    calc
      ‖Q z‖ ≤ ‖Z z‖ * ‖A z.1 (Z z)‖ := norm_inner_le_norm _ _
      _ ≤ ‖Z z‖ * (M * ‖Z z‖) := mul_le_mul_of_nonneg_left
        (((A z.1).le_opNorm (Z z)).trans
          (mul_le_mul_of_nonneg_right (hM z.1 (mem_univ _)) (norm_nonneg _))) (norm_nonneg _)
      _ = M * ‖Z z‖ ^ 2 := by ring
  refine ⟨hQ.integral_prod_right, ?_⟩
  change (∫ sample, ∫ x, Q (x, sample) ∂volume ∂P) = _
  rw [← integral_integral_swap hQ]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  let hRow (j : Fin (Module.finrank ℝ Conn)) :=
    memLp_cylindricalKernelRowOn_of_norm_le (hSmooth x) (hBound x) j
  let F (j : Fin (Module.finrank ℝ Conn)) :=
    cylindricalKernelInputFrom le_rfl hb (hSmooth x) (hRow j)
  have hEq : (fun sample => Z (x, sample)) =ᵐ[P] hW.cylindricalVectorIntegral F :=
    hW.ae_eq_vectorIntegralFrom_of_pathwise_tendsto le_rfl hb (hSmooth x) hRow (hPath x)
  exact (integral_congr_ae (hEq.fun_comp (fun z => inner ℝ z (A x z)))).trans
    (hW.integral_inner_clm_kernelVectorIntegral (K x) 0 b F
      (fun j => (hRow j).coeFn_toLp) (A x))

/-- Internal (#98; TeX L14807–14812). On the fixed incoming slab, the
quadratic mean is invariant under the pointwise source gauge rotation. -/
theorem nearYM_sourceGauge_mean_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Conn}
    (hW : IsCylindricalWiener 𝓕 P W) {b : ℝ≥0} (hb : (0 : ℝ) < b)
    (g : ℝ → Torus2 → S.G) {K J : Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    (hJ : ∀ x s, s ∈ Ioc (0 : ℝ) (b : ℝ) → ∀ y,
      J x s y = (K x s y).comp (Proofs.adjointOneFormOperator S (g s y)))
    (hKs : ∀ x, KernelSmoothOnTailsFrom (K x) 0 b)
    (hJs : ∀ x, KernelSmoothOnTailsFrom (J x) 0 b)
    {C : ℝ} (hKb : ∀ x s, s ∈ Ioc (0 : ℝ) (b : ℝ) → ∀ y, ‖K x s y‖ ≤ C)
    {Z Y : Torus2 × Ω → Conn} (hZ : StronglyMeasurable Z) (hY : StronglyMeasurable Y)
    (hZlim : ∀ x, ∀ᵐ sample ∂P, Tendsto
      (fun r => noisePathIntegral (W sample) (K x) r b) (𝓝[>] (0 : ℝ)) (𝓝 (Z (x, sample))))
    (hYlim : ∀ x, ∀ᵐ sample ∂P, Tendsto
      (fun r => noisePathIntegral (W sample) (J x) r b) (𝓝[>] (0 : ℝ)) (𝓝 (Y (x, sample))))
    {A : Torus2 → Conn →L[ℝ] Conn} (hA : Continuous A) :
    (∫ sample, (∫ x : Torus2, inner ℝ (Y (x, sample)) (A x (Y (x, sample)))) ∂P) =
      ∫ sample, (∫ x : Torus2, inner ℝ (Z (x, sample)) (A x (Z (x, sample)))) ∂P := by
  have hC : 0 ≤ C := (norm_nonneg (K 0 b 0)).trans (hKb 0 b ⟨hb, le_rfl⟩ 0)
  have hJb (x : Torus2) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (b : ℝ)) (y : Torus2) :
      ‖J x s y‖ ≤ C := by
    rw [hJ x s hs y]
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro v
    change ‖K x s y (Proofs.adjointOneFormOperator S (g s y) v)‖ ≤ C * ‖v‖
    have h := (K x s y).le_opNorm (Proofs.adjointOneFormOperator S (g s y) v)
    rw [Proofs.adjointOneFormOperator_norm_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hKb x s hs y) (norm_nonneg _))
  rw [(nearYM_slab_quadraticTrace_internal hW hb hJs hJb hY hYlim hA).2,
    (nearYM_slab_quadraticTrace_internal hW hb hKs hKb hZ hZlim hA).2]
  apply integral_congr_ae
  refine ae_of_all _ fun x => integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with z hz
  simp only [hJ x z.1 hz z.2, ContinuousLinearMap.comp_apply]
  exact nearYM_sourceGauge_trace_internal S (g z.1 z.2) (K x z.1 z.2) (A x)

/-- Internal (#98; TeX L14802–14812). Rotating the forcing on the frozen
slab preserves the signed mean in the terminally rotated curvature pairing. -/
theorem nearYM_sourceGauge_bracketMean_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Conn}
    (hW : IsCylindricalWiener 𝓕 P W) {b : ℝ≥0} (hb : (0 : ℝ) < b)
    (g : ℝ → Torus2 → S.G) (gT : Torus2 → S.G) (B : Torus2 → Conn)
    (hF : Continuous (curvature S B))
    (hG : Continuous (fun x => Proofs.adjointOneFormOperator S (gT x)⁻¹))
    {K J : Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    (hJ : ∀ x s, s ∈ Ioc (0 : ℝ) (b : ℝ) → ∀ y,
      J x s y = (K x s y).comp (Proofs.adjointOneFormOperator S (g s y)))
    (hKs : ∀ x, KernelSmoothOnTailsFrom (K x) 0 b)
    (hJs : ∀ x, KernelSmoothOnTailsFrom (J x) 0 b)
    {C : ℝ} (hKb : ∀ x s, s ∈ Ioc (0 : ℝ) (b : ℝ) → ∀ y, ‖K x s y‖ ≤ C)
    {Z Y : Torus2 × Ω → Conn} (hZ : StronglyMeasurable Z) (hY : StronglyMeasurable Y)
    (hZlim : ∀ x, ∀ᵐ sample ∂P, Tendsto
      (fun r => noisePathIntegral (W sample) (K x) r b) (𝓝[>] (0 : ℝ)) (𝓝 (Z (x, sample))))
    (hYlim : ∀ x, ∀ᵐ sample ∂P, Tendsto
      (fun r => noisePathIntegral (W sample) (J x) r b) (𝓝[>] (0 : ℝ)) (𝓝 (Y (x, sample)))) :
    let F x := S.matrixAdjointOperator (gT x) (curvature S B x 0 1)
    (∫ sample, (∫ x : Torus2, inner ℝ (F x) (S.bracket (Y (x, sample) 0) (Y (x, sample) 1))) ∂P) =
      ∫ sample, (∫ x : Torus2,
        inner ℝ (F x) (S.bracket (Z (x, sample) 0) (Z (x, sample) 1))) ∂P := by
  intro F
  let G (x : Torus2) := Proofs.adjointOneFormOperator S (gT x)⁻¹
  let L (x : Torus2) := Proofs.curvatureHeatAction S.bracket (curvature S B x)
  let A (x : Torus2) := (-(1 / 2) : ℝ) • (G x).adjoint.comp ((L x).comp (G x))
  have hL : Continuous L := (Proofs.curvatureHeatAction S.bracket).continuous.comp hF
  have hAdj : Continuous (fun x => (G x).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp hG
  have hA : Continuous A := by
    change Continuous (fun x => (-(1 / 2) : ℝ) • (G x).adjoint.comp ((L x).comp (G x)))
    exact (hAdj.clm_comp (hL.clm_comp hG)).const_smul (-(1 / 2) : ℝ)
  have hPair (x : Torus2) (v : Conn) :
      inner ℝ (F x) (S.bracket (v 0) (v 1)) = inner ℝ v (A x v) := by
    rw [nearYM_terminalGauge_pairing_internal S (gT x)]
    change inner ℝ (curvature S B x 0 1) (S.bracket (G x v 0) (G x v 1)) = _
    rw [inner_bracket_eq_neg_half_inner_rotBlock, ← curvAct_eq_rotBlock S S.bracket B x]
    simp only [A, L, smul_apply, ContinuousLinearMap.comp_apply,
      real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    rfl
  simp_rw [hPair]
  exact nearYM_sourceGauge_mean_internal S hW hb g hJ hKs hJs hKb hZ hY hZlim hYlim hA

/-- Internal (#98; TeX L14805–14812). The comparison convolution is the difference
of the rotated rough and smooth convolutions driven by the same Wiener process. -/
theorem nearYM_rotatedDifference_sameNoise_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Conn}
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℝ} (hT : 0 < T)
    (g : ℝ → Torus2 → S.G) (qB qs : Kern)
    {Q : Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    (hQ : ∀ x s, s ∈ Ioc (0 : ℝ) (T / 2) → ∀ y,
      Q x s y = (qB s y T x).comp (Proofs.adjointOneFormOperator S (g s y)))
    (hQr : ∀ x, KernelSmoothOnTailsFrom (Q x) 0 (T / 2).toNNReal)
    (hQs : ∀ x, KernelSmoothOnTailsFrom (fun s y => qs s y T x) 0 (T / 2).toNNReal)
    {Y X D : Torus2 × Ω → Conn}
    (hD : StronglyMeasurable D)
    (hYlim : ∀ x, ∀ᵐ sample ∂P, Tendsto
      (fun r => noisePathIntegral (W sample) (Q x) r (T / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (Y (x, sample))))
    (hXlim : ∀ x, ∀ᵐ sample ∂P, Tendsto
      (fun r => noisePathIntegral (W sample) (fun s y => qs s y T x) r (T / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (X (x, sample))))
    (hDlim : ∀ x, ∀ᵐ sample ∂P, Tendsto
      (fun r => noisePathIntegral (W sample) (rotatedKernelDifference S g qB qs T x) r (T / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (D (x, sample)))) :
    let Z (z : Torus2 × Ω) := Proofs.adjointOneFormOperator S (g T z.1)⁻¹ (Y z) - X z
    StronglyMeasurable Z → D =ᵐ[(volume : Measure Torus2).prod P] Z := by
  intro Z hZ
  let : MeasurableSpace Conn := borel Conn
  let : BorelSpace Conn := ⟨rfl⟩
  let b : ℝ≥0 := (T / 2).toNNReal
  have hbEq : (b : ℝ) = T / 2 := Real.coe_toNNReal _ (half_pos hT).le
  have hb : (0 : ℝ) < (b : ℝ) := hbEq.symm ▸ half_pos hT
  have hPoint (x : Torus2) : ∀ᵐ sample ∂P, D (x, sample) = Z (x, sample) := by
    let K (i : Fin 2) : ℝ → Torus2 → Conn →L[ℝ] Conn :=
      ![Q x, fun s y => qs s y T x] i
    let Λ (i : Fin 2) : Conn →L[ℝ] Conn :=
      ![Proofs.adjointOneFormOperator S (g T x)⁻¹, -ContinuousLinearMap.id ℝ Conn] i
    let L (i : Fin 2) (sample : Ω) : Conn := ![Y (x, sample), X (x, sample)] i
    have hSmooth (i : Fin 2) : KernelSmoothOnTailsFrom (K i) 0 b := by
      fin_cases i
      · exact hQr x
      · exact hQs x
    have hJ (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (b : ℝ)) (y : Torus2) :
        rotatedKernelDifference S g qB qs T x s y = ∑ i, (Λ i).comp (K i s y) := by
      rw [hbEq] at hs
      simp only [Fin.sum_univ_two, Λ, K, Matrix.cons_val_zero, Matrix.cons_val_one,
        ContinuousLinearMap.neg_comp, ContinuousLinearMap.id_comp, hQ x s hs y,
        rotatedKernelDifference, sub_eq_add_neg]
    have hL (i : Fin 2) : ∀ᵐ sample ∂P, Tendsto
        (fun r => noisePathIntegral (W sample) (K i) r b) (𝓝[>] (0 : ℝ))
        (𝓝 (L i sample)) := by
      fin_cases i
      · rw [hbEq]
        exact hYlim x
      · rw [hbEq]
        exact hXlim x
    filter_upwards [hDlim x,
      hW.ae_tendsto_noisePathIntegral_slab_sum_clm le_rfl hb Λ hSmooth hJ hL] with sample hD' hSum
    rw [hbEq] at hSum
    have hEq := tendsto_nhds_unique hD' hSum
    simpa only [Fin.sum_univ_two, Λ, L, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_apply, ContinuousLinearMap.id_apply, Z, sub_eq_add_neg] using hEq
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hD.measurable hZ.measurable)).2
    (ae_of_all _ hPoint)

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#98; TeX L14800–14831). On a common noise space, the quadratic
mean changes by at most the product of the difference's and the fields' `L²` norms.
The curvature replacement costs its supremum error times the rough second moment. -/
theorem nearYM_quadraticMean_comparison_internal
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U Z : X → Conn} (hU : MemLp U 2 μ) (hZ : MemLp Z 2 μ)
    {A B : X → Conn →L[ℝ] Conn} (hA : StronglyMeasurable A) (hB : StronglyMeasurable B)
    {M E : ℝ} (hM : 0 ≤ M) (hNorm : ∀ x, ‖A x‖ ≤ M)
    (hDiff : ∀ x, ‖B x - A x‖ ≤ E) :
    let Q := fun x => inner ℝ (U x) (B x (U x))
    let Q' := fun x => inner ℝ (Z x) (A x (Z x))
    Integrable Q μ ∧ Integrable Q' μ ∧
      (∫ x, Q x ∂μ) ≤ (∫ x, Q' x ∂μ) + E * (∫ x, ‖U x‖ ^ 2 ∂μ) +
        M * (Real.sqrt (∫ x, ‖U x - Z x‖ ^ 2 ∂μ) *
          Real.sqrt (∫ x, (‖U x‖ + ‖Z x‖) ^ 2 ∂μ)) := by
  intro Q Q'
  have hInner (X Y : Conn) (L : Conn →L[ℝ] Conn) :
      ‖inner ℝ X (L Y)‖ ≤ ‖L‖ * (‖X‖ * ‖Y‖) := by
    rw [show ‖L‖ * (‖X‖ * ‖Y‖) = ‖X‖ * (‖L‖ * ‖Y‖) by ring]
    exact (norm_inner_le_norm X (L Y)).trans
      (mul_le_mul_of_nonneg_left (L.le_opNorm Y) (norm_nonneg _))
  let F (x : X) := ‖U x - Z x‖
  let G (x : X) := ‖U x‖ + ‖Z x‖
  have hF : MemLp F 2 μ := (hU.sub hZ).norm
  have hG : MemLp G 2 μ := hU.norm.add hZ.norm
  have hP : Integrable (fun x => F x * G x) μ := hF.integrable_mul hG
  have hU₂ := hU.norm.integrable_sq
  have hQuad {L : X → Conn →L[ℝ] Conn} {K : ℝ} (hL : StronglyMeasurable L)
      (hK : ∀ x, ‖L x‖ ≤ K) {V : X → Conn} (hV : MemLp V 2 μ) :
      Integrable (fun x => inner ℝ (V x) (L x (V x))) μ := by
    have hEval : Continuous (fun p : (Conn →L[ℝ] Conn) × Conn => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    apply (hV.norm.integrable_sq.const_mul K).mono'
    · exact hV.aestronglyMeasurable.inner (hEval.comp_aestronglyMeasurable
        (hL.aestronglyMeasurable.prodMk hV.aestronglyMeasurable))
    · exact ae_of_all _ fun x => (hInner (V x) (V x) (L x)).trans (by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hK x) (by positivity))
  have hQ := hQuad hB (fun x => (norm_le_norm_sub_add (B x) (A x)).trans
    (add_le_add (hDiff x) (hNorm x))) hU
  have hQ' := hQuad hA hNorm hZ
  have hDom (x : X) : Q x ≤ Q' x + E * ‖U x‖ ^ 2 + M * (F x * G x) := by
    have hEq : Q x - Q' x = inner ℝ (U x) ((B x - A x) (U x)) +
        inner ℝ (U x - Z x) (A x (U x)) + inner ℝ (Z x) (A x (U x - Z x)) := by
      simp only [Q, Q', sub_apply, inner_sub_right, inner_sub_left, map_sub]
      ring
    rw [← sub_le_sub_iff_right (Q' x), hEq]
    have hLe (u v : Conn) (L : Conn →L[ℝ] Conn) {c : ℝ} (hc : ‖L‖ ≤ c) :
        inner ℝ u (L v) ≤ c * (‖u‖ * ‖v‖) :=
      (le_abs_self _).trans ((hInner u v L).trans
        (mul_le_mul_of_nonneg_right hc (by positivity)))
    have h₁ := hLe (U x) (U x) (B x - A x) (hDiff x)
    have h₂ := hLe (U x - Z x) (U x) (A x) (hNorm x)
    have h₃ := hLe (Z x) (U x - Z x) (A x) (hNorm x)
    dsimp only [F, G]
    linarith only [h₁, h₂, h₃]
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun x => norm_nonneg (U x - Z x))
    (ae_of_all _ fun x => add_nonneg (norm_nonneg (U x)) (norm_nonneg (Z x)))
    (by simpa using hF) (by simpa using hG)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  refine ⟨hQ, hQ', (integral_mono hQ ((hQ'.add (hU₂.const_mul E)).add (hP.const_mul M))
    hDom).trans ?_⟩
  change (∫ x, Q' x + E * ‖U x‖ ^ 2 + M * (F x * G x) ∂μ) ≤ _
  rw [show (∫ x, Q' x + E * ‖U x‖ ^ 2 + M * (F x * G x) ∂μ) =
      (∫ x, Q' x + E * ‖U x‖ ^ 2 ∂μ) + (∫ x, M * (F x * G x) ∂μ) from
    integral_add (hQ'.add (hU₂.const_mul E)) (hP.const_mul M),
    integral_add hQ' (hU₂.const_mul E), integral_const_mul, integral_const_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hCS hM) _

/-- Internal (#98; TeX L14768–14798). The smooth first-half term has the negative
logarithmic mean on active strict-subcap, with its constants chosen before δ. -/
theorem nearYM_activeSmoothDecay_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ∃ ε₁ > (0 : ℝ), ∀ {a ε γ₀ : ℝ}, ε ∈ Ioc 0 ε₁ → 2 < γ₀ → γ₀ < 5 / 2 →
      ∀ k : Coefficients, 0 ≤ k.γ₁ → 0 ≤ k.c₄ → 0 < k.cᵣ → 0 ≤ k.Cchange →
      ∃ b η δ₀ : ℝ, 0 < b ∧ 0 < η ∧ 0 < δ₀ ∧
      ∀ δ ∈ Ioc 0 δ₀, ∀ (D : ModifiedData S ϰ a ε δ γ₀)
        (q : RestartState S ϰ a ε δ γ₀),
      let T : ℝ := stateCap S ϰ a ε δ γ₀ q
      let B := (D.base.plan q).Bplus
      IsSmoothYMFlowFrom S q.val.1.Aplus B → plannedHalf D k q ≠ 0 → T < (q.val.2 : ℝ)⁻¹ →
      lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) ∧
      ∀ Q : Kern, IsCovHeatKernelCurv S S.bracket T B Q →
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Conn), IsCylindricalWiener 𝓕 P W →
      ∃ Z : Torus2 × Ω → Conn, StronglyMeasurable Z ∧ MemLp Z 2 ((volume : Measure Torus2).prod P) ∧
        (∀ y : Torus2, ∀ᵐ x ∂P, Tendsto
          (fun r => noisePathIntegral (W x) (fun s z => Q s z T y) r (T / 2))
            (𝓝[>] (0 : ℝ)) (𝓝 (Z (y, x)))) ∧
        let cost x := ∫ y : Torus2, inner ℝ (curvature S (B T) y 0 1)
          (S.bracket (Z (y, x) 0) (Z (y, x) 1))
        Integrable cost P ∧ (∫ x, cost x ∂P) ≤ -b * |Real.log T| ^ (1 + η) / T := by
  have hD := nearYM_smoothWholeSlab_internal S
  unfold wholeSlabDecayGoal at hD
  filter_upwards [hD, eventually_ge_atTop (0 : ℝ)] with C₀ hD hC₀
  filter_upwards [hD, nearYM_activeSmoothLoss_internal S C₀ hC₀] with ϰ hD hLoss
  obtain ⟨ε₁, hε₁, hLoss⟩ := hLoss
  refine ⟨ε₁, hε₁, ?_⟩
  intro a ε γ₀ hε hγ hγ' k hγ₁ hc₄ hcᵣ hC
  obtain ⟨δ₁, hδ₁, c, hc, hClose⟩ :=
    activeStrictSubcap_curvature_internal (ϰ := ϰ) (a := a) S k hε.1 hC hγ hγ' hγ₁ hc₄ hcᵣ
  let C₁ := Real.sqrt (16 * k.Cchange + 1)
  have hC₁ : 0 < C₁ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨b, η, T₀, hb, hη, hT₀, hD⟩ := hD C₁ c hC₁ hc
  let d₀ := min δ₁ T₀ / 2
  refine ⟨b, η, d₀, hb, hη, half_pos (lt_min hδ₁ hT₀), ?_⟩
  intro δ hδ D q T B hFlow hActive hStrict
  have hδ' : δ < min δ₁ T₀ := hδ.2.trans_lt (half_lt_self (lt_min hδ₁ hT₀))
  have hDelay := activeHalfDelay_spec_internal hActive
  have hT : 0 < T := by
    by_contra! hn
    have hz : T = 0 := le_antisymm hn (NNReal.coe_nonneg _)
    apply hActive
    apply NNReal.coe_injective
    have hHalf : (plannedHalf D k q : ℝ) = T / 2 := hDelay.1
    rw [hz, zero_div] at hHalf
    exact hHalf
  have hSmall : T < T₀ := hDelay.2.2.trans_le (min_le_left _ _) |>.trans
    (hδ'.trans_le (min_le_right _ _))
  obtain ⟨hScale, hCurv⟩ := hClose δ ⟨hδ.1, hδ'.trans_le (min_le_left _ _)⟩
    D q hFlow hActive hStrict
  have hLoss' := hLoss hε hδ.1 hFlow hScale
  refine ⟨hLoss', ?_⟩
  intro Q hQ Ω mΩ P hP 𝓕 W hW
  have hDiss := activeHalfDelay_dissipation_internal D k q hC hc₄ hcᵣ.le hActive
  obtain ⟨Z, hZ, hL₂, hPath, _, hCost⟩ := hD P 𝓕 W hW T ⟨hT, hSmall⟩ B Q
    (IsYMFlowOn.mono hFlow.1 Icc_subset_Ici_self) hQ hLoss' hDiss hCurv
  exact ⟨Z, hZ, hL₂, hPath, hCost⟩

private theorem nearYM_rough_smallness (S : YMHSetting n 𝔤 V) {C₀ T κ C a : ℝ}
    {B : ℝ → Torus2 → Conn} (hc : 0 < C) (hGain : 0 < (1 - κ) / 2 - 3 * a)
    (hT : 0 < T) (hSmall : T ≤ C ^ (((1 - κ) / 2 - 3 * a)⁻¹))
    (hGr : gronwallPertLoss S C₀ T B 100 ≤ ENNReal.ofReal (T ^ (-a))) :
    gronwallPertLoss S C₀ T B 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * T ^ (-2 * a)) ≤
      ENNReal.ofReal C := by
  let e := (1 - κ) / 2 - 3 * a
  have hE : T ^ e ≤ C := by
    refine (Real.rpow_le_rpow hT.le hSmall hGain.le).trans_eq ?_
    rw [← Real.rpow_mul hc.le, inv_mul_cancel₀ hGain.ne', Real.rpow_one]
  calc
    _ ≤ ENNReal.ofReal (T ^ (-a)) * ENNReal.ofReal (T ^ ((1 - κ) / 2) * T ^ (-2 * a)) :=
      mul_le_mul' ((gronwallPertLoss_mono_k S C₀ T B (by decide)).trans hGr) le_rfl
    _ = ENNReal.ofReal (T ^ e) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT, ← Real.rpow_add hT]
      congr 2
      dsimp [e]
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal hE

/-- Internal (#98; TeX L14820–14823). The terminal curvature comparison on the
actual preparation uses the same rough witness as the modified iteration. -/
theorem nearYM_terminalCurvature_comparison_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {ϰ a γ₀ Krough : ℝ},
      0 < kappaOf ϰ → kappaOf ϰ < 1 / 2 → 0 ≤ a →
      0 < (1 - kappaOf ϰ) / 2 - 3 * a → 0 ≤ Krough →
      ∃ e > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {T : ℝ} {z : Split 𝔤 V} {d : Prepared S}, T ∈ Ioc 0 1 → T ≤ e →
      IsYMFlowOn S (Icc 0 T) d.Bplus → PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
      HasIterationWitness S C₀ ϰ a Krough T z d →
      eLpNorm (fun y => curvature01 S d.B T y -
        S.matrixAdjointOperator (d.g T y) (curvature01 S d.Bplus T y)) ⊤ volume ≤
        ENNReal.ofReal (C * T ^ (-1 / 2 - kappaOf ϰ / 2 - 2 * a)) := by
  filter_upwards [sameWitnessCurvature_internal S] with C₀ hComp
  intro ϰ a γ₀ Krough hκ hκ' ha hGain hR
  obtain ⟨c, D, hc, hD, hComp⟩ := hComp hκ hκ' hR
  refine ⟨c ^ (((1 - kappaOf ϰ) / 2 - 3 * a)⁻¹), Real.rpow_pos_of_pos hc _,
    2 * D, by positivity, ?_⟩
  intro T z d hT hSmall hFlow hSlab hWitness
  obtain ⟨U, L, hW, _⟩ := hWitness
  obtain ⟨_, _, _, _, hGr, hJet, _⟩ := hSlab
  have hK : 1 ≤ T ^ (-2 * a) := by
    rw [← Real.rpow_zero T]
    exact Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 (by linarith only [ha])
  have hG := nearYM_rough_smallness S hc hGain hT.1 hSmall hGr
  have h := hComp hT hK hFlow hJet hG hW T ⟨hT.1, le_rfl⟩
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hHalf : 1 ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_zero T]
    exact Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 (by norm_num)
  calc
    _ ≤ D * T ^ (-2 * a) * T ^ (-(kappaOf ϰ / 2)) * (T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hHalf _)
        (mul_nonneg (mul_nonneg hD.le (Real.rpow_nonneg hT.1.le _)) (Real.rpow_nonneg hT.1.le _))
    _ = 2 * D * T ^ (-1 / 2 - kappaOf ϰ / 2 - 2 * a) := by
      rw [show (-1 / 2 - kappaOf ϰ / 2 - 2 * a : ℝ) = -2 * a + -(kappaOf ϰ / 2) + -(1 / 2)
        by ring, Real.rpow_add hT.1, Real.rpow_add hT.1]
      ring

/-- Internal (#98; TeX L14803–14812). With the prepared rough witness and both
loss-factor bounds, the rotated lollipop difference has squared mass of order `T ^ (1/4)`. -/
theorem nearYM_lollipopComparison_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {ϰ a γ₀ Krough : ℝ},
      0 < kappaOf ϰ → kappaOf ϰ < 1 / 2 → 0 ≤ a →
      1 / 4 ≤ (1 - kappaOf ϰ) / 2 - 2 * a - 3 * deltaLossOf ϰ →
      0 < (1 - kappaOf ϰ) / 2 - 3 * a → 0 ≤ Krough →
      ∃ e > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {T : ℝ} {z : Split 𝔤 V} {d : Prepared S} {qs : Kern}, T ∈ Ioc 0 1 → T ≤ e →
      IsYMFlowOn S (Icc 0 T) d.Bplus → PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
      HasIterationWitness S C₀ ϰ a Krough T z d →
      IsCovHeatKernelCurv S S.bracket T d.B d.q → IsCovHeatKernelCurv S S.bracket T d.Bplus qs →
      lossFactor S C₀ ϰ T d.Bplus ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Conn), IsCylindricalWiener 𝓕 P W →
      ∃ Z : Torus2 × Ω → Conn, StronglyMeasurable Z ∧
        (∀ y : Torus2, ∀ᵐ x ∂P, Tendsto
          (fun r => noisePathIntegral (W x) (rotatedKernelDifference S d.g d.q qs T y) r (T / 2))
          (𝓝[>] (0 : ℝ)) (𝓝 (Z (y, x)))) ∧
        (∫⁻ p, ‖Z p‖ₑ ^ (2 : ℕ) ∂((volume : Measure Torus2).prod P)) ≤
          ENNReal.ofReal (C * T ^ (1 / 4 : ℝ)) := by
  filter_upwards [lollipopDifference_internal S] with C₀ hDiff
  intro ϰ a γ₀ Krough hκ hκ' ha hExponent hGain hR
  obtain ⟨c, D, hc, hD, hDiff⟩ := hDiff hκ hκ' hR
  refine ⟨c ^ (((1 - kappaOf ϰ) / 2 - 3 * a)⁻¹), Real.rpow_pos_of_pos hc _,
    2 * D, by positivity, ?_⟩
  intro T z d qs hT hSmall hFlow hSlab hWitness hq hqs hSmoothLoss Ω mΩ P hP 𝓕 W hW
  obtain ⟨U, L, hWitness, _⟩ := hWitness
  obtain ⟨_, hRoughLoss, _, _, hGr, hJet, _⟩ := hSlab
  have hK : 1 ≤ T ^ (-2 * a) := by
    rw [← Real.rpow_zero T]
    exact Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 (by linarith only [ha])
  have hG := nearYM_rough_smallness S hc hGain hT.1 hSmall hGr
  obtain ⟨Z, hZ, hLim, hMass⟩ := hDiff hT hK hFlow hJet hG hWitness hq hqs P 𝓕 W hW
  refine ⟨Z, hZ, hLim, hMass.trans ?_⟩
  let α := deltaLossOf ϰ
  let N := ENNReal.ofReal (T ^ (-α))
  have hGrSmooth : gronwallPertLoss S C₀ T d.Bplus 1 ≤ N :=
    ((gronwallPertLoss_mono_k S C₀ T d.Bplus (by decide)).trans
      (AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T d.Bplus)).trans hSmoothLoss
  have hGrRough : gronwallPertLoss S C₀ T d.B 1 ≤ N :=
    ((gronwallPertLoss_mono_k S C₀ T d.B (by decide)).trans
      (AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T d.B)).trans hRoughLoss
  calc
    _ ≤ ENNReal.ofReal D * N ^ (2 : ℕ) * (N + N) *
        ENNReal.ofReal (T ^ ((1 - kappaOf ϰ) / 2) * T ^ (-2 * a)) := by gcongr
    _ = ENNReal.ofReal (2 * D * T ^ ((1 - kappaOf ϰ) / 2 - 2 * a - 3 * α)) := by
      have hN : 0 ≤ T ^ (-α) := Real.rpow_nonneg hT.1.le _
      dsimp only [N]
      rw [← ENNReal.ofReal_pow hN, ← ENNReal.ofReal_add hN hN,
        ← ENNReal.ofReal_mul hD.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (1 - kappaOf ϰ) / 2 - 2 * a - 3 * α =
        (-α + -α + -α) + ((1 - kappaOf ϰ) / 2 + -2 * a) by ring]
      simp only [Real.rpow_add hT.1]
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 hExponent) (by positivity))

/-- Internal (#98; TeX L14836–14845). The deterministic terminal derivative bound
holds for the prepared carrier. The auxiliary Higgs flow enters its upper bound only
through the nonnegative square root of the fourth-norm drop. -/
theorem nearYM_preparedCurvatureDerivative_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ∀ {γ₀ γ₁ a Krough : ℝ}, Proofs.IterationParameterBounds γ₀ γ₁ a ϰ → 0 < Krough →
      ∃ e ∈ Ioc (0 : ℝ) (1 / 128), ∃ K > (0 : ℝ),
      ∀ {T : ℝ} {z : Split 𝔤 V} {d : Prepared S}, T ∈ Ioc 0 e →
      IsPrepared S ϰ T.toNNReal z d → PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
      HasIterationWitness S C₀ ϰ a Krough T z d →
      ∃ h : ℝ → Torus2 → V,
        deterministicIterationCurvatureDerivativeBound S (rOf ϰ) γ₀ γ₁ a K T T d.Bplus
          (d.B + d.C) (fun y => S.ρ (d.g 0 y) (z.Hplus y)) h := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    Proofs.exists_iterationSystemBounds_of_background_internal S] with C₀ hC₀ hSystem
  filter_upwards [hSystem, deterministicSystemSol_eqOn_of_continuityNorm_lt_top S]
    with ϰ hSystem hUnique
  intro γ₀ γ₁ a Krough hParams hR
  obtain ⟨KB, hKB, hBackground⟩ :=
    Proofs.exists_iterationBackgroundBounds_of_admissible_witness_internal S hC₀ hParams hR
  obtain ⟨e, he, Ksys, hKsys, hSystem⟩ := hSystem hParams hKB
  obtain ⟨K, hK, hDerivative⟩ :=
    Proofs.iterationCurvatureDerivativeBound_of_path_internal S hC₀ hParams hR hKsys
  refine ⟨e, he, K, hK, ?_⟩
  intro T z d hT hPrep hSlab hWitness
  have hSmall : T ∈ Ioc (0 : ℝ) (1 / 128) := ⟨hT.1, hT.2.trans he.2⟩
  obtain ⟨U, L, hW, hHeat⟩ := hWitness
  obtain ⟨_, _, hSplit, _, hLoss, hJet, hReg, hRough, _⟩ := hSlab
  unfold IsPrepared at hPrep
  rw [Real.coe_toNNReal _ hT.1.le] at hPrep
  obtain ⟨_, _, _, _, hFlow, _, _, _, _, _, _, _, hSol, hCfin, hHfin, _⟩ := hPrep
  have hFlow₀ : IsSmoothYMFlowFrom S (d.Bplus 0) d.Bplus := ⟨hFlow.1, rfl⟩
  have hL : IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) T d.Bplus z.Aminus L := by
    obtain ⟨_, _, _, _, _, _, _, _, hL, _⟩ := hW
    exact hL
  have hDatum := IsPropagationFrom.mem_negHolderSpace_of_nonneg_horizon hL hT.1.le
  have hBg := hBackground hSmall hFlow₀ hDatum hLoss hJet ⟨hW, hHeat⟩
  obtain ⟨C, H, h, Rlin, Plin, hPath⟩ := hSystem hT hLoss hBg hSplit hReg hRough
  have hBound := hDerivative hSmall hFlow₀ hDatum hLoss hJet ⟨hW, hHeat⟩ hSplit hPath
    T ⟨hT.1, le_rfl⟩
  obtain ⟨A₀, hA₀⟩ := hBg.background
  obtain ⟨hSystemNew, _, _, hCnew, hHnew, _⟩ := hPath
  have hEq := (hUnique hT.1 (hSmall.2.trans (by norm_num)) hA₀ hSystemNew hSol hCnew hCfin
    hHnew hHfin T ⟨hT.1, le_rfl⟩).1
  refine ⟨h, ?_⟩
  unfold deterministicIterationCurvatureDerivativeBound at hBound ⊢
  simpa only [Pi.add_apply, hEq] using hBound

/-- Internal (#98; TeX L14832–14849). Combining the terminal curvature derivative
budget with the pairing prefactor bounds the absolute cross term at scale `T^(-1+κ)`. -/
theorem nearYM_curvatureCurl_scale_internal
    {T κ α d g K C X D F : ℝ}
    (hT : T ∈ Ioc (0 : ℝ) 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hD : D ≤ T ^ (-1 / 2 : ℝ)) (hF : F ≤ T ^ (-g))
    (h₁ : -1 + κ ≤ -1 / 2 - 3 * α) (h₂ : -1 + κ ≤ -1 + d - α)
    (h₃ : -1 + κ ≤ d - α - g)
    (hX : X ≤ C * T ^ (1 / 2 - α) *
      (K * T ^ (-1 / 2 : ℝ) * T ^ (-2 * α) * D +
        K * T ^ (-3 / 2 + d) + K * T ^ (-1 / 2 + d) * F)) :
    X ≤ (3 * C * K) * T ^ (-1 + κ) := by
  have hT₀ : 0 ≤ T := hT.1.le
  have hMono {u v : ℝ} (h : u ≤ v) : T ^ v ≤ T ^ u :=
    Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 h
  calc
    X ≤ C * T ^ (1 / 2 - α) *
        (K * T ^ (-1 / 2 : ℝ) * T ^ (-2 * α) * T ^ (-1 / 2 : ℝ) +
          K * T ^ (-3 / 2 + d) + K * T ^ (-1 / 2 + d) * T ^ (-g)) :=
      hX.trans (by gcongr)
    _ = C * K * (T ^ (-1 / 2 - 3 * α) + T ^ (-1 + d - α) + T ^ (d - α - g)) := by
      rw [show (-1 / 2 - 3 * α : ℝ) = (1 / 2 - α) + (-1 / 2 + (-2 * α + -1 / 2)) by ring,
        show (-1 + d - α : ℝ) = (1 / 2 - α) + (-3 / 2 + d) by ring,
        show (d - α - g : ℝ) = (1 / 2 - α) + ((-1 / 2 + d) + -g) by ring]
      simp only [Real.rpow_add hT.1]
      ring
    _ ≤ C * K * (T ^ (-1 + κ) + T ^ (-1 + κ) + T ^ (-1 + κ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hMono h₁) (hMono h₂)) (hMono h₃))
        (mul_nonneg hC hK)
    _ = _ := by ring

/-- Internal (#98; TeX L14851–14884). The change of carrier in the curl square
is controlled by the base curl and a zeroth-order product. -/
theorem nearYM_curlSquare_carrier_internal (S : YMHSetting n 𝔤 V)
    (B C v : Torus2 → Conn) (x : Torus2) :
    ‖covariantCurl S (B + C) v x‖ ^ 2 ≤
      2 * ‖covariantCurl S B v x‖ ^ 2 +
        8 * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 * ‖C x‖ ^ 2 * ‖v x‖ ^ 2 := by
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let J := covariantCurl S B v x
  let K := S.bracket (C x 0) (v x 1) - S.bracket (C x 1) (v x 0)
  have hEq : covariantCurl S (B + C) v x = J + K := by
    have h := covariantCurl_sub_covariantCurl_eq S B (B + C) v x
    simp only [Pi.add_apply, PiLp.add_apply, add_sub_cancel_left] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hOp (i j : Fin 2) : ‖S.bracket (C x i) (v x j)‖ ≤ β * ‖C x‖ * ‖v x‖ :=
    (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans
      (by gcongr <;> exact PiLp.norm_apply_le _ _)
  have hK : ‖K‖ ≤ 2 * β * ‖C x‖ * ‖v x‖ := by
    calc
      _ ≤ ‖S.bracket (C x 0) (v x 1)‖ + ‖S.bracket (C x 1) (v x 0)‖ := norm_sub_le _ _
      _ ≤ β * ‖C x‖ * ‖v x‖ + β * ‖C x‖ * ‖v x‖ := add_le_add (hOp _ _) (hOp _ _)
      _ = _ := by ring
  rw [hEq]
  calc
    _ ≤ (‖J‖ + ‖K‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ 2 * ‖J‖ ^ 2 + 2 * ‖K‖ ^ 2 := by nlinarith only [sq_nonneg (‖J‖ - ‖K‖)]
    _ ≤ 2 * ‖J‖ ^ 2 + 2 * (2 * β * ‖C x‖ * ‖v x‖) ^ 2 := by gcongr
    _ = _ := by dsimp only [β]; ring

/-- Internal (#98; TeX L14851–14884). The second-moment bound for the transfer and
the smooth correction's supremum bound preserve the `T⁻¹` curl-square scale. -/
theorem nearYM_curlSquare_scale_internal {T g h C B V X : ℝ}
    (hT : T ∈ Ioc (0 : ℝ) 1) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hPow : g + h ≤ 1)
    (hX : X ≤ B * T⁻¹ + C * T ^ (-g) * (V * T ^ (-h))) :
    X ≤ (B + C * V) * T⁻¹ := by
  refine hX.trans ?_
  rw [show C * T ^ (-g) * (V * T ^ (-h)) = C * V * (T ^ (-g) * T ^ (-h)) by ring,
    ← Real.rpow_add hT.1, add_mul]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC hV)) _
  rw [← Real.rpow_neg_one T]
  exact Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 (by linarith only [hPow])

/-- Internal (#98; TeX L14857–14868). The terminal gradient estimate controls
the early forcing in the uncentered curl-square trace by its time length. -/
theorem nearYM_early_terminalGradientEnergy_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {T h : ℝ} {B : ℝ → Torus2 → Conn} {q : Kern},
        T ∈ Ioc (0 : ℝ) 1 → h ∈ Icc (0 : ℝ) (T / 2) →
        IsYMFlowOn S (Ioc 0 T) B → IsCovHeatKernelCurv S S.bracket T B q →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ → ∀ (j : Fin 2) (x : Torus2),
          (∫⁻ s in Ioc 0 h, ENNReal.ofReal
            (∫ y, ‖curvatureTerminalGradientKernel S B q j s y T x‖ ^ 2)) ≤
            ENNReal.ofReal (C * M.toReal * h * T⁻¹ ^ 2) := by
  filter_upwards [eventually_exists_integral_norm_sq_lollipop_terminalGradient_le S]
    with C₀ ⟨_, C, hC, hGrad⟩
  refine ⟨4 * C, by positivity, ?_⟩
  intro T h B q hT hh hB hq M hM j x
  let K := 4 * C * M.toReal * T⁻¹ ^ 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hPoint (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) h) :
      (∫ y, ‖curvatureTerminalGradientKernel S B q j s y T x‖ ^ 2) ≤ K := by
    have hs₂ := hs.2.trans hh.2
    have hsT := hs₂.trans_lt (half_lt_self hT.1)
    have hLag : (T - s)⁻¹ ≤ 2 * T⁻¹ := by
      calc
        _ ≤ (T / 2)⁻¹ := (inv_le_inv₀ (sub_pos.mpr hsT) (half_pos hT.1)).2 (by linarith)
        _ = _ := by rw [inv_div, div_eq_mul_inv]
    refine (hGrad hB hq hM hs.1 hsT le_rfl (by linarith [hT.2, hs.1]) j x).trans ?_
    calc
      _ ≤ C * M.toReal * (2 * T⁻¹) ^ 2 := by gcongr
      _ = K := by dsimp only [K]; ring
  calc
    _ ≤ ∫⁻ _ in Ioc (0 : ℝ) h, ENNReal.ofReal K :=
      setLIntegral_mono' measurableSet_Ioc fun s hs => ENNReal.ofReal_le_ofReal (hPoint s hs)
    _ = ENNReal.ofReal (4 * C * M.toReal * h * T⁻¹ ^ 2) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul hK]
      congr 1
      dsimp only [K]
      ring

/-- Internal (#98; TeX L14857–14868). Under the prepared loss bound the initial
strip of length `T ^ (3/2)` contributes at most the required inverse-step scale. -/
theorem nearYM_early_terminalGradientScale_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {T ϰ : ℝ} {B : ℝ → Torus2 → Conn} {q : Kern},
        T ∈ Ioc (0 : ℝ) (1 / 4) → deltaLossOf ϰ ≤ 1 / 2 →
        IsYMFlowOn S (Ioc 0 T) B → IsCovHeatKernelCurv S S.bracket T B q →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        ∀ (j : Fin 2) (x : Torus2),
          (∫⁻ s in Ioc 0 (T ^ (3 / 2 : ℝ)), ENNReal.ofReal
            (∫ y, ‖curvatureTerminalGradientKernel S B q j s y T x‖ ^ 2)) ≤
            ENNReal.ofReal (C * T⁻¹) := by
  filter_upwards [nearYM_early_terminalGradientEnergy_internal S] with C₀ ⟨C, hC, hEarly⟩
  refine ⟨C, hC, ?_⟩
  intro T ϰ B q hT hα hB hq hLoss j x
  have hT₁ : T ≤ 1 := hT.2.trans (by norm_num)
  have hh : T ^ (3 / 2 : ℝ) ∈ Icc (0 : ℝ) (T / 2) := by
    refine ⟨Real.rpow_nonneg hT.1.le _, ?_⟩
    have hsqrt : Real.sqrt T ≤ 1 / 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by
      rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
      exact hT.2⟩
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hT.1, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left hsqrt hT.1.le).trans_eq (by ring)
  have hM := ((gronwallPertLoss_mono_k S C₀ T B (by decide : 2 ≤ 10)).trans
    (AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B)).trans hLoss
  have hMr := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hM).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hT.1.le _))
  refine (hEarly ⟨hT.1, hT₁⟩ hh hB hq (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM) j x).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ C * T ^ (-deltaLossOf ϰ) * T ^ (3 / 2 : ℝ) * T⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMr hC.le) (Real.rpow_nonneg hT.1.le _)) (sq_nonneg _)
    _ = C * T ^ (-1 / 2 - deltaLossOf ϰ) := by
      rw [show (-1 / 2 - deltaLossOf ϰ : ℝ) = ((-deltaLossOf ϰ + 3 / 2) + (-1 + -1))
        by ring, Real.rpow_add hT.1, Real.rpow_add hT.1, Real.rpow_add hT.1,
        Real.rpow_neg_one, pow_two]
      ring
    _ ≤ C * T⁻¹ := by
      rw [← Real.rpow_neg_one T]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hT.1 hT₁ (by linarith)) hC.le

/-- Internal (#98; TeX L14832–14849). A fixed-slab test moment for the
covariant curvature derivative gives the unsigned curvature–curl estimate. -/
theorem nearYM_curvatureCurl_fixedSlab_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Torus2 → Conn} (hA : ContDiff ℝ 2 (A ∘ torusProj))
    {v : Ω → Torus2 → Conn} (hv : ∀ᵐ x ∂P, ContDiff ℝ 1 (v x ∘ torusProj))
    {T κ M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (hTest : MemLp (fun x => ∫ y, inner ℝ (covDivCurvature S A y) (v x y)) 2 P)
    (hBound : eLpNorm (fun x => ∫ y, inner ℝ (covDivCurvature S A y) (v x y)) 2 P ≤
      ENNReal.ofReal (M * T ^ (-1 + κ))) :
    let Y x := 2 * ∫ y, inner ℝ (curvature S A y 0 1) (covariantCurl S A (v x) y)
    Integrable Y P ∧ (∫ x, |Y x| ∂P) ≤ 2 * M * T ^ (-1 + κ) := by
  intro Y
  have h := forecastCurl_cross_of_test_moment_internal S (hA.of_le (by simp))
    (contDiff_curvature S (m := 1) hA 0 1) hv
    (mul_nonneg hM (Real.rpow_nonneg hT.le _)) hTest hBound
  simpa only [mul_assoc] using h

/-- Internal (#98; TeX L14851–14884). On a fixed slab the rough curl-square
and transfer-square moments yield the corrected-carrier curl-square estimate. -/
theorem nearYM_curlSquare_fixedSlab_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B C : Torus2 → Conn} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hC : ContDiff ℝ 1 (C ∘ torusProj))
    {v : Ω → Torus2 → Conn} (hv : ∀ᵐ x ∂P, ContDiff ℝ 1 (v x ∘ torusProj))
    {T g h M₀ M₁ M₂ : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) (hM₂ : 0 ≤ M₂)
    (hPowers : 2 * g + h ≤ 1) (hSize : ∀ y, ‖C y‖ ≤ M₀ * T ^ (-g)) :
    let U x := ∫ y, ‖v x y‖ ^ 2
    let J x := ∫ y, ‖covariantCurl S B (v x) y‖ ^ 2
    let J' x := ∫ y, ‖covariantCurl S (B + C) (v x) y‖ ^ 2
    AEMeasurable J' P → Integrable J P → Integrable U P →
    (∫ x, J x ∂P) ≤ M₁ * T⁻¹ → (∫ x, U x ∂P) ≤ M₂ * T ^ (-h) →
    Integrable J' P ∧ (∫ x, J' x ∂P) ≤
      (2 * M₁ + (8 * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 * M₀ ^ 2) * M₂) * T⁻¹ := by
  intro U J J' hMeas hJ hU hMeanJ hMeanU
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let K := 8 * β ^ 2 * M₀ ^ 2
  let coef := K * T ^ (-(2 * g))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcoef : 0 ≤ coef := mul_nonneg hK (Real.rpow_nonneg hT.1.le _)
  have hDom : J' ≤ᵐ[P] fun x => 2 * J x + coef * U x := by
    filter_upwards [hv] with x hx
    have hVcont := continuous_of_continuous_comp_torusProj hx.continuous
    have hCurl (A : Torus2 → Conn) (hA : ContDiff ℝ 1 (A ∘ torusProj)) :
        Continuous (covariantCurl S A (v x)) := by
      let proj (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
      exact (continuous_covD_bracket S hA ((proj 1).contDiff.comp hx) 0).sub
        (continuous_covD_bracket S hA ((proj 0).contDiff.comp hx) 1)
    have hInt {f : Torus2 → ℝ} (hf : Continuous f) : Integrable f :=
      hf.integrable_of_hasCompactSupport (.of_compactSpace _)
    let p y := 2 * ‖covariantCurl S B (v x) y‖ ^ 2
    let q y := coef * ‖v x y‖ ^ 2
    have hp : Integrable p := hInt ((hCurl B hB).norm.pow 2 |>.const_mul 2)
    have hq : Integrable q := hInt ((hVcont.norm.pow 2).const_mul coef)
    calc
      J' x ≤ ∫ y, p y + q y := by
        apply integral_mono (hInt ((hCurl (B + C) (hB.add hC)).norm.pow 2)) (hp.add hq)
        intro y
        refine (nearYM_curlSquare_carrier_internal S B C (v x) y).trans ?_
        have hSizeSq := pow_le_pow_left₀ (norm_nonneg _) (hSize y) 2
        have hWeight : (T ^ (-g)) ^ (2 : ℕ) = T ^ (-(2 * g)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT.1.le]
          congr 1
          push_cast
          ring
        rw [mul_pow, hWeight] at hSizeSq
        dsimp only [Pi.add_apply, p, q, coef, K, β]
        calc
          _ ≤ 2 * ‖covariantCurl S B (v x) y‖ ^ 2 +
              8 * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 *
                (M₀ ^ 2 * T ^ (-(2 * g))) * ‖v x y‖ ^ 2 := by gcongr
          _ = _ := by ring
      _ = _ := by rw [integral_add hp hq, integral_const_mul, integral_const_mul]
  have hDomInt : Integrable (fun x => 2 * J x + coef * U x) P :=
    (hJ.const_mul _).add (hU.const_mul _)
  have hNonneg (x : Ω) : 0 ≤ J' x := integral_nonneg fun _ => sq_nonneg _
  have hInt : Integrable J' P := hDomInt.mono' hMeas.aestronglyMeasurable
    (hDom.mono fun x hx => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hNonneg x)] using hx)
  refine ⟨hInt, nearYM_curlSquare_scale_internal hT hK hM₂ hPowers ?_⟩
  calc
    _ ≤ ∫ x, 2 * J x + coef * U x ∂P := integral_mono_ae hInt hDomInt hDom
    _ = 2 * (∫ x, J x ∂P) + coef * ∫ x, U x ∂P := by
      rw [integral_add (hJ.const_mul _) (hU.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ (2 * M₁) * T⁻¹ + coef * (M₂ * T ^ (-h)) := by
      rw [show (2 * M₁) * T⁻¹ = 2 * (M₁ * T⁻¹) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left hMeanJ (by norm_num))
        (mul_le_mul_of_nonneg_left hMeanU hcoef)

/-- Internal (#98; TeX L14812–14819). The shortening tail absorbs every fixed
negative power of the planned duration uniformly on `(0, 1]`. -/
theorem nearYM_shortening_power_internal {c ℓ p : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) (hp : 0 ≤ p) :
    ∃ C > (0 : ℝ), ∀ T ∈ Ioc (0 : ℝ) 1,
      T ^ (-p) * (c⁻¹ * Real.exp (-c * T ^ (-ℓ))) ≤ C := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / ℓ) c hc).eventually
      (gt_mem_nhds zero_lt_one))
  let A := max 1 M ^ (p / ℓ)
  refine ⟨c⁻¹ * A, mul_pos (inv_pos.mpr hc) (Real.rpow_pos_of_pos
    (zero_lt_one.trans_le (le_max_left _ _)) _), ?_⟩
  intro T hT
  let z := T ^ (-ℓ)
  have hz : 1 ≤ z := by
    rw [← Real.rpow_zero T]
    exact Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 (neg_nonpos.mpr hℓ.le)
  have heq : T ^ (-p) = z ^ (p / ℓ) := by
    dsimp only [z]
    rw [← Real.rpow_mul hT.1.le, show -ℓ * (p / ℓ) = -p by field_simp]
  have hA : z ^ (p / ℓ) * Real.exp (-c * z) ≤ A := by
    by_cases hLarge : M ≤ z
    · exact (hM z hLarge).le.trans (Real.one_le_rpow (le_max_left _ _) (div_nonneg hp hℓ.le))
    · calc
        _ ≤ z ^ (p / ℓ) * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (zero_le_one.trans hz)))
          (Real.rpow_nonneg (zero_le_one.trans hz) _)
        _ ≤ A := by
          rw [mul_one]
          exact Real.rpow_le_rpow (zero_le_one.trans hz) ((not_le.mp hLarge).le.trans
            (le_max_right _ _)) (div_nonneg hp hℓ.le)
  rw [heq, show T ^ (-ℓ) = z from rfl,
    show z ^ (p / ℓ) * (c⁻¹ * Real.exp (-c * z)) = c⁻¹ * (z ^ (p / ℓ) * Real.exp (-c * z)) by ring]
  exact mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hc.le)

/-- Internal (#98; TeX L14746–14752). Lower-order errors of size `T⁻¹`
can be absorbed while keeping half of the fixed logarithmic coefficient. -/
theorem nearYM_logarithmic_absorption_internal {b η A : ℝ}
    (hb : 0 < b) (hη : 0 < 1 + η) (hA : 0 ≤ A) :
    ∃ C ≥ (0 : ℝ), ∀ T ∈ Ioc (0 : ℝ) 1,
      -b * |Real.log T| ^ (1 + η) / T + A * T⁻¹ ≤
        -(b / 2) * |Real.log T| ^ (1 + η) / T + C := by
  let L := (2 * A / b) ^ ((1 + η)⁻¹)
  have hL : 0 ≤ L := Real.rpow_nonneg (by positivity) _
  have hLpow : L ^ (1 + η) = 2 * A / b := by
    dsimp only [L]
    rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * A / b), inv_mul_cancel₀ hη.ne', Real.rpow_one]
  refine ⟨A * Real.exp L, by positivity, fun T hT => ?_⟩
  have hlog : Real.log T ≤ 0 := Real.log_nonpos hT.1.le hT.2
  have hLead : 0 ≤ b * |Real.log T| ^ (1 + η) / T :=
    div_nonneg (mul_nonneg hb.le (Real.rpow_nonneg (abs_nonneg _) _)) hT.1.le
  by_cases hcut : L ≤ |Real.log T|
  · have hPow := Real.rpow_le_rpow hL hcut hη.le
    rw [hLpow, div_le_iff₀ hb] at hPow
    have h := mul_le_mul_of_nonneg_right hPow (inv_nonneg.mpr hT.1.le)
    simp only [div_eq_mul_inv, neg_mul] at hLead ⊢
    linarith only [h, hLead, show 0 ≤ A * Real.exp L by positivity]
  · have hInv : T⁻¹ ≤ Real.exp L := by
      calc
        T⁻¹ = Real.exp (-Real.log T) := by rw [Real.exp_neg, Real.exp_log hT.1]
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by
          simpa only [abs_of_nonpos hlog] using (lt_of_not_ge hcut).le)
    have h := mul_le_mul_of_nonneg_left hInv hA
    simp only [div_eq_mul_inv, neg_mul] at hLead ⊢
    linarith only [h, hLead]

section Completion

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
  {χ ρ : ℝ → ℝ} {b₀ : RestartState S ϰ a ε δ γ₀}

/-- Internal (#98; TeX L14812–14819). C3 gives the conditional probability bound
for the complement of the completion mask at the incoming history. -/
theorem nearYM_shortening_tail_internal {W : Ω → ℝ → TestDual Noise}
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    {c : ℝ} (m : ℕ)
    (hLife : LifetimeAtConclusion χ ρ c P W (R.t m) (R.stop m) (R.state m)
      (D.base.plan ∘ R.state m) (D.base.continuation ∘ R.state m)) :
    condLExp (R.G m) P ((R.whole D W (m + 1))ᶜ.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
      fun x => ENNReal.ofReal (c⁻¹ * Real.exp (-c * R.T (m + 1) x ^ (-lambda1Of ϰ))) := by
  let T := R.T (m + 1)
  let τ := R.τNN D W (m + 1)
  let τlife x := ordinaryLifetime S ϰ (R.TNN (m + 1) x) χ ρ (D.base.plan (R.state m x))
    (D.base.continuation (R.state m x)) (shiftNoise W (R.t m) x)
  have hTmeas : Measurable[R.G m, borel ℝ] T := (hRun.2.2.2.1 m).2.1.coe_nnreal_real
  have h := hLife.2.2.2.2 (fun x => (T x)⁻¹) hTmeas.inv (ae_of_all P fun _ => le_rfl)
  let J := {x | τlife x < Real.toNNReal ((T x)⁻¹)⁻¹}
  have heq : (R.whole D W (m + 1))ᶜ.indicator (1 : Ω → ℝ≥0∞) =ᵐ[P] J.indicator 1 := by
    filter_upwards [hRun.2.2.2.2 m] with x hx
    have hT : Real.toNNReal ((T x)⁻¹)⁻¹ = R.TNN (m + 1) x := by
      rw [inv_inv]
      apply NNReal.coe_injective
      exact Real.coe_toNNReal _ (NNReal.coe_nonneg _)
    have hm : x ∈ (R.whole D W (m + 1))ᶜ ↔ x ∈ J := by
      change τ x ≠ R.TNN (m + 1) x ↔ τlife x < _
      have hτ : τ x = τlife x := hx.2.2.1
      rw [hT, ← hτ]
      exact hx.2.1.lt_iff_ne.symm
    by_cases hJ : x ∈ J
    · rw [indicator_of_mem hJ, indicator_of_mem (hm.mpr hJ)]
    · rw [indicator_of_notMem hJ, indicator_of_notMem (fun h => hJ (hm.mp h))]
  refine (condLExp_congr_ae (mΩ := R.G m) heq).le.trans ?_
  change condLExp (R.G m) P (J.indicator 1) ≤ᵐ[P]
    (fun x => ENNReal.ofReal (c⁻¹ * Real.exp (-c * (T x)⁻¹ ^ lambda1Of ϰ))) at h
  filter_upwards [h] with x hx
  have hNonneg : 0 ≤ T x := NNReal.coe_nonneg _
  rw [Real.inv_rpow hNonneg, ← Real.rpow_neg hNonneg] at hx
  exact hx

/-- Internal (#98; TeX L14812–14819). A crude conditional second moment and the
C3 tail give a bounded conditional absolute loss when completion is imposed. -/
theorem nearYM_completion_loss_internal {G : MeasurableSpace Ω} (hm : G ≤ mΩ)
    [SigmaFinite (P.trim hm)] {s : Set Ω} (hs : MeasurableSet[mΩ] s)
    {Y T : Ω → ℝ} (hY : AEMeasurable Y P) (hT : Measurable[G, borel ℝ] T)
    (hTpos : ∀ x, T x ∈ Ioc (0 : ℝ) 1) {c ℓ M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hUniform : ∀ t ∈ Ioc (0 : ℝ) 1, t ^ (-4 : ℝ) * (c⁻¹ * Real.exp (-c * t ^ (-ℓ))) ≤ C)
    (hTail : condLExp G P (s.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
      fun x => ENNReal.ofReal (c⁻¹ * Real.exp (-c * T x ^ (-ℓ))))
    (hSq : condLExp G P (absMomentIntegrand 2 Y) ≤ᵐ[P]
      fun x => ENNReal.ofReal (M * T x ^ (-4 : ℝ))) :
    condLExp G P (s.indicator (absMomentIntegrand 1 Y)) ≤ᵐ[P]
      fun _ => ENNReal.ofReal (C + M) := by
  let f := s.indicator (1 : Ω → ℝ≥0∞)
  let w x := ENNReal.ofReal (T x ^ (-4 : ℝ))
  let u x := ENNReal.ofReal (T x ^ (4 : ℝ))
  let q := absMomentIntegrand 2 Y
  have hw : Measurable[G] w := ENNReal.measurable_ofReal.comp (hT.pow_const _)
  have hu : Measurable[G] u := ENNReal.measurable_ofReal.comp (hT.pow_const _)
  have hf : AEMeasurable f P := (measurable_const.indicator hs).aemeasurable
  have hq : AEMeasurable q P := (ENNReal.measurable_ofReal.comp_aemeasurable
    (continuous_abs.measurable.comp_aemeasurable hY)).pow_const _
  have hle : s.indicator (absMomentIntegrand 1 Y) ≤
      fun x => w x * f x + u x * q x := by
    intro x
    change s.indicator (absMomentIntegrand 1 Y) x ≤ w x * f x + u x * q x
    have ht := (hTpos x).1
    by_cases hx : x ∈ s
    · have hWeight : T x ^ (4 : ℝ) * T x ^ (-4 : ℝ) = 1 := by
        rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
      rw [indicator_of_mem hx, show f x = 1 from indicator_of_mem hx _, mul_one]
      simp only [absMomentIntegrand, ENNReal.rpow_one, ENNReal.rpow_two, q, w, u]
      rw [← ENNReal.ofReal_pow (abs_nonneg _) (n := 2),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
        ← ENNReal.ofReal_add (Real.rpow_nonneg ht.le _) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rcases le_total |Y x| (T x ^ (-4 : ℝ)) with h | h
      · exact h.trans (le_add_of_nonneg_right (by positivity))
      · have h' := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht.le (4 : ℝ))
        rw [hWeight] at h'
        calc
          |Y x| = |Y x| * 1 := by rw [mul_one]
          _ ≤ |Y x| * (T x ^ (4 : ℝ) * |Y x|) :=
            mul_le_mul_of_nonneg_left h' (abs_nonneg _)
          _ ≤ T x ^ (-4 : ℝ) + T x ^ (4 : ℝ) * |Y x| ^ 2 := by
            have he : |Y x| * (T x ^ (4 : ℝ) * |Y x|) = T x ^ (4 : ℝ) * |Y x| ^ 2 := by ring
            rw [he]
            exact le_add_of_nonneg_left (Real.rpow_nonneg ht.le _)
    · rw [indicator_of_notMem hx]
      exact zero_le
  have hAdd := condLExp_add_left (P := P) (mΩ := G) (fun x => u x * q x)
    (((hw.mono hm le_rfl).aemeasurable).mul hf)
  have hwOut := condLExp_mul_of_measurable_left hm hw hf
  have huOut := condLExp_mul_of_measurable_left hm hu hq
  have hCond := condLExp_mono (mΩ := G) (P := P) (ae_of_all P hle)
  filter_upwards [hCond, hAdd, hwOut, huOut, hTail, hSq] with x hx hAdd hwOut huOut hTail hSq
  refine hx.trans ?_
  change condLExp G P (w * f + fun x => u x * q x) x ≤ _
  rw [hAdd, Pi.add_apply]
  change condLExp G P (fun x => w x * f x) x + condLExp G P (fun x => u x * q x) x ≤ _
  rw [hwOut, huOut]
  calc
    _ ≤ w x * ENNReal.ofReal (c⁻¹ * Real.exp (-c * T x ^ (-ℓ))) +
        u x * ENNReal.ofReal (M * T x ^ (-4 : ℝ)) :=
      add_le_add (mul_le_mul_right hTail _) (mul_le_mul_right hSq _)
    _ ≤ ENNReal.ofReal C + ENNReal.ofReal M := by
      dsimp only [w, u]
      simp_rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hTpos x).1.le _)]
      refine add_le_add (ENNReal.ofReal_le_ofReal (hUniform _ (hTpos x))) ?_
      rw [show T x ^ (4 : ℝ) * (M * T x ^ (-4 : ℝ)) =
        M * (T x ^ (4 : ℝ) * T x ^ (-4 : ℝ)) by ring,
        ← Real.rpow_add (hTpos x).1, add_neg_cancel, Real.rpow_zero, mul_one]
    _ = _ := (ENNReal.ofReal_add hC hM).symm

private theorem condExp_eq_signedMean {G : MeasurableSpace Ω} {Y : Ω → ℝ}
    (hY : Integrable Y P) : MeasureTheory.condExp G P Y =ᵐ[P] @signedMean Ω mΩ P G Y := by
  let U x := max (Y x) 0
  let V x := max (-Y x) 0
  have hU : Integrable U P := hY.pos_part
  have hV : Integrable V P := hY.neg_part
  have he : Y = U - V := funext fun x => (max_zero_sub_max_neg_zero_eq_self (Y x)).symm
  have hU' := condLExp_ofReal G hU (ae_of_all P fun x => le_max_right (Y x) 0)
  have hV' := condLExp_ofReal G hV (ae_of_all P fun x => le_max_right (-Y x) 0)
  have hUp : 0 ≤ᵐ[P] MeasureTheory.condExp G P U :=
    condExp_nonneg (ae_of_all P fun x => le_max_right (Y x) 0)
  have hVp : 0 ≤ᵐ[P] MeasureTheory.condExp G P V :=
    condExp_nonneg (ae_of_all P fun x => le_max_right (-Y x) 0)
  have hParts := condExp_sub hU hV G
  filter_upwards [hU', hV', hParts, hUp, hVp] with x hu hv hparts hup hvp
  change condExp G P Y x =
    (condLExp G P (fun y => ENNReal.ofReal (Y y)) x).toReal -
      (condLExp G P (fun y => ENNReal.ofReal (-Y y)) x).toReal
  have hp : (fun y : Ω => ENNReal.ofReal (Y y)) = fun y => ENNReal.ofReal (U y) := by
    funext y
    simp [U]
  have hn : (fun y : Ω => ENNReal.ofReal (-Y y)) = fun y => ENNReal.ofReal (V y) := by
    funext y
    simp [V]
  conv_lhs => rw [he, hparts, Pi.sub_apply]
  rw [hp, hn]
  rw [hu, hv, ENNReal.toReal_ofReal hup, ENNReal.toReal_ofReal hvp]

/-- Internal (#98; TeX L14812–14819). A conditional absolute bound on the
discarded event permits insertion of the completion mask into the signed mean. -/
theorem nearYM_signedMean_with_completion_internal {G : MeasurableSpace Ω} {Y bound : Ω → ℝ}
    (hY : AEMeasurable Y P) (hMean : @SignedConditionalBound Ω mΩ P G Y bound)
    {bad : Set Ω} (hBad : MeasurableSet[mΩ] bad) {C : Ω → ℝ} (hC : ∀ x, 0 ≤ C x)
    (hLoss : condLExp G P (bad.indicator (absMomentIntegrand 1 Y)) ≤ᵐ[P]
      fun x => ENNReal.ofReal (C x)) :
    @SignedConditionalBound Ω mΩ P G (badᶜ.indicator Y) (fun x => bound x + C x) := by
  rcases hMean with ⟨⟨hm, hσ⟩, hMean, _⟩
  let Yg := badᶜ.indicator Y
  let Yb := bad.indicator Y
  let U (f : Ω → ℝ) x := ENNReal.ofReal (f x)
  let V (f : Ω → ℝ) x := ENNReal.ofReal (-f x)
  have hYb := hY.indicator hBad
  have hPos : U Y = U Yg + U Yb := by
    funext x
    by_cases hx : x ∈ bad
    · simp [U, Yg, Yb, hx]
    · simp [U, Yg, Yb, hx]
  have hNeg : V Y = V Yg + V Yb := by
    funext x
    by_cases hx : x ∈ bad
    · simp [V, Yg, Yb, hx]
    · simp [V, Yg, Yb, hx]
  have hUb : AEMeasurable (U Yb) P := ENNReal.measurable_ofReal.comp_aemeasurable hYb
  have hVb : AEMeasurable (V Yb) P := ENNReal.measurable_ofReal.comp_aemeasurable hYb.neg
  have hp := condLExp_add_right (mΩ := G) (U Yg) hUb
  have hn := condLExp_add_right (mΩ := G) (V Yg) hVb
  rw [← hPos] at hp
  rw [← hNeg] at hn
  have hErr : condLExp G P (V Yb) ≤ᵐ[P] fun x => ENNReal.ofReal (C x) := by
    refine (condLExp_mono (mΩ := G) (P := P) (ae_of_all P fun x => ?_)).trans hLoss
    by_cases hx : x ∈ bad
    · simp only [V, Yb, absMomentIntegrand, ENNReal.rpow_one, indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    · simp [V, Yb, hx]
  have hSigned : ∀ᵐ x ∂P, condLExp G P (U Yg) x < ⊤ ∧ condLExp G P (V Yg) x < ⊤ ∧
      @signedMean Ω mΩ P G Yg x ≤ bound x + C x := by
    filter_upwards [hMean, hp, hn, hErr] with x hx hp hn herr
    change condLExp G P (U Y) x < ⊤ ∧ condLExp G P (V Y) x < ⊤ ∧
      (condLExp G P (U Y) x).toReal - (condLExp G P (V Y) x).toReal ≤ bound x at hx
    rw [hp, hn, Pi.add_apply, Pi.add_apply] at hx
    obtain ⟨hpfin, hnfin, hle⟩ := hx
    rw [ENNReal.add_lt_top] at hpfin hnfin
    have herr' := ENNReal.toReal_mono ENNReal.ofReal_ne_top herr
    rw [ENNReal.toReal_ofReal (hC x)] at herr'
    refine ⟨hpfin.1, hnfin.1, ?_⟩
    rw [ENNReal.toReal_add hpfin.1.ne hpfin.2.ne, ENNReal.toReal_add hnfin.1.ne hnfin.2.ne] at hle
    have hNonneg := ENNReal.toReal_nonneg (a := condLExp G P (U Yb) x)
    change (condLExp G P (U Yg) x).toReal - (condLExp G P (V Yg) x).toReal ≤ bound x + C x
    linarith only [hle, herr', hNonneg]
  refine ⟨⟨hm, hσ⟩, hSigned, fun hInt => ?_⟩
  filter_upwards [@condExp_eq_signedMean Ω mΩ P G Yg hInt, hSigned] with x he hx
  rw [he]
  exact hx.2.2

private theorem nearYM_measurable_level :
    Measurable (fun b : RestartState S ϰ a ε δ γ₀ => b.val.2) := by
  let : MeasurableSpace Conn := borel _
  let : MeasurableSpace V := borel _
  let coords (b : RestartState S ϰ a ε δ γ₀) :=
    (b.val.2, b.val.1.Aplus, b.val.1.Hplus,
      (fun φ : testFunctions => b.val.1.Aminus φ), (fun φ : testFunctions => b.val.1.Hminus φ))
  exact measurable_fst.comp (show Measurable coords from Measurable.of_comap_le le_rfl)

/-- Internal (#98; TeX L14812–14819). C3 and the unrestricted second-group
moment transfer an incoming-history signed mean to the completed strict-subcap steps. -/
theorem nearYMExpectationAt_of_unmasked_internal {W : Ω → ℝ → TestDual Noise}
    [IsProbabilityMeasure P] (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    {Cp : ℝ → ℝ} (hE : UnrestrictedAt D k R P W Cp)
    {c K b η C : ℝ} (hK : 0 < K)
    (hKpow : ∀ T ∈ Ioc (0 : ℝ) 1,
      T ^ (-4 : ℝ) * (c⁻¹ * Real.exp (-c * T ^ (-lambda1Of ϰ))) ≤ K)
    (hb : 0 < b) (hη : 0 < η)
    (hC : 0 ≤ C) (hT : ∀ m x, R.T (m + 1) x ∈ Ioc (0 : ℝ) 1)
    (hLife : ∀ m, LifetimeAtConclusion χ ρ c P W (R.t m) (R.stop m) (R.state m)
      (D.base.plan ∘ R.state m) (D.base.continuation ∘ R.state m))
    (hMean : ∀ m : ℕ,
      let A := R.active D k (m + 1) ∩ {x | R.T (m + 1) x < (R.L m x)⁻¹}
      @SignedConditionalBound Ω mΩ P (R.G m) (A.indicator (R.second D k W (m + 1)))
        (A.indicator (fun x => -b * |Real.log (R.T (m + 1) x)| ^ (1 + η) / R.T (m + 1) x + C))) :
    NearYMExpectationAt D k R P W b η (C + (K + Cp 1)) := by
  classical
  obtain ⟨hM, hMom⟩ := hE 1 le_rfl
  let E := K + Cp 1
  have hE₀ : 0 ≤ E := add_nonneg hK.le hM.le
  refine ⟨hb, hη, add_nonneg hC hE₀, fun m => ?_⟩
  let A := R.active D k (m + 1) ∩ {x | R.T (m + 1) x < (R.L m x)⁻¹}
  let bad := (R.whole D W (m + 1))ᶜ
  let Y := R.second D k W (m + 1)
  let f x := -b * |Real.log (R.T (m + 1) x)| ^ (1 + η) / R.T (m + 1) x
  have hm := R.G.le m
  let : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hG := hRun.2.2.2.1 m
  have hTmeas := hG.2.1.coe_nnreal_real
  have hLmeas : Measurable[R.G m, borel ℝ] (R.L m) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp (nearYM_measurable_level.comp hG.1)
  have hA : MeasurableSet[R.G m] A := by
    exact ((hG.2.2.1 (measurableSet_singleton 0)).compl).inter
      (measurableSet_lt hTmeas hLmeas.inv)
  have hBad : MeasurableSet[mΩ] bad := (R.G.le (m + 1) _
    (measurableSet_eq_fun hG.2.2.2.1 (hG.2.1.mono (R.G.mono (Nat.le_succ m)) le_rfl))).compl
  have hY : AEMeasurable Y P := (hMom m).2.1
  have hSq := (hMom m).2.2.2.2.1
  norm_num only [mul_one] at hSq
  have hSq' : condLExp (R.G m) P (absMomentIntegrand 2 Y) ≤ᵐ[P]
      fun x => ENNReal.ofReal (Cp 1 * R.T (m + 1) x ^ (-4 : ℝ)) := by
    filter_upwards [hSq] with x hx
    by_cases h : x ∈ R.active D k (m + 1)
    · simpa only [indicator_of_mem h] using hx
    · exact hx.trans (by simp [h])
  have hTail := nearYM_shortening_tail_internal hRun m (hLife m)
  have hError := nearYM_completion_loss_internal hm hBad hY hTmeas (hT m)
    hM.le hK.le hKpow hTail hSq'
  let Z := bad.indicator (absMomentIntegrand 1 Y)
  have hZ : AEMeasurable Z P := ((ENNReal.measurable_ofReal.comp_aemeasurable
    (continuous_abs.measurable.comp_aemeasurable hY)).pow_const _).indicator hBad
  have hIndicator : Measurable[R.G m] (A.indicator (fun _ : Ω => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hA
  have hPull := condLExp_mul_of_measurable_left hm hIndicator hZ
  have hEq : bad.indicator (absMomentIntegrand 1 (A.indicator Y)) =
      fun x => A.indicator (fun _ => (1 : ℝ≥0∞)) x * Z x := by
    funext x
    by_cases h : x ∈ A <;> by_cases h' : x ∈ bad <;> simp [Z, h, h', absMomentIntegrand]
  have hError' : condLExp (R.G m) P (bad.indicator (absMomentIntegrand 1 (A.indicator Y))) ≤ᵐ[P]
      fun x => ENNReal.ofReal (A.indicator (fun _ => E) x) := by
    rw [hEq]
    filter_upwards [hError, hPull] with x hx hp
    rw [hp]
    by_cases h : x ∈ A
    · simpa only [indicator_of_mem h, one_mul] using hx
    · simp [h]
  have hNonneg (x : Ω) : 0 ≤ A.indicator (fun _ => E) x := indicator_nonneg (fun _ _ => hE₀) x
  have h := @nearYM_signedMean_with_completion_internal Ω mΩ P (R.G m) (A.indicator Y) _
    (hY.indicator (hm _ hA)) (hMean m) bad hBad _ hNonneg hError'
  have hYmask : badᶜ.indicator (A.indicator Y) = (A ∩ R.whole D W (m + 1)).indicator Y := by
    funext x
    by_cases h : x ∈ A <;> by_cases h' : x ∈ R.whole D W (m + 1) <;> simp [bad, h, h']
  have hBound : (fun x => A.indicator (fun y => f y + C) x + A.indicator (fun _ => E) x) =
      A.indicator (fun y => f y + (C + E)) := by
    funext x
    by_cases h : x ∈ A <;> simp [h, add_assoc]
  change @SignedConditionalBound Ω mΩ P (R.G m) _ (A.indicator (fun y => f y + (C + E)))
  rw [← hYmask, ← hBound]
  exact h

end Completion

end YangMillsGlobal.Modified
