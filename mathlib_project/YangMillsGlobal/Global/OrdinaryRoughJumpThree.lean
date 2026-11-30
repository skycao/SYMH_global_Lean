/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryRoughJumpTwo
public import YangMillsGlobal.Stochastic.CylindricalLagBandCutoffLimitIdentification
public import YangMillsGlobal.Stochastic.NoiseProjectionWick
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.OrdinaryRestartResponse
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Heat.HigherBackwardKernelWords
import YangMillsGlobal.Heat.KernelCurvGeneralExistence
import YangMillsGlobal.Heat.ParametrixGaussianConvolution
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.Stochastic.CutoffLinearEquations
import YangMillsGlobal.Stochastic.CutoffLinearLimit
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.CylindricalSmoothKernel
import YangMillsGlobal.Stochastic.JumpCurlDiv
import YangMillsGlobal.Stochastic.JumpFluctuationMoments
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.LinearObjectNegHolderSummation
import YangMillsGlobal.Stochastic.RefinedUhWeighted
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.WindowFieldChaos
import YangMillsGlobal.SYMHEps.Uniqueness
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The forecast cutoff limit and its Wiener rows -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; C7). Use the operator norm for Bochner integrals of one-form kernels. -/
noncomputable local instance roughJump_operatorNorm_internal :
    NormedAddCommGroup (Conn →L[ℝ] Conn) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

/-- Internal (#100; C7). The endpoint of every represented cutoff limit is the
uncut tested Wiener response on the same window. -/
theorem roughJump_cutoff_endpoint_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ T : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hT : T ∈ Ioc 0 (1 / 128))
    {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn} (hB : IsInitialClassFlow S (kappaOf ϰ) T A₀ B)
    {q : Kernel Conn} {p : Kernel V}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (U : Ω → TestDual Conn)
    (hU : ∀ᵐ ω ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
      IsLinearLimit ϰ T χ ρ q p (W ω) F Z ∧ U ω = F T) :
    ∃ Λ : C(Torus2, Conn) →L[ℝ] Lp ℝ 2 P,
      (∀ φ : C(Torus2, Conn),
        ∀ hrow : MemLp (spatialTestedRow q T ⇑φ) 2 (volume : Measure (ℝ × Torus2)),
        ∃ j : cylindricalIntervalClosure Conn,
          (j : Lp Conn 2 (volume : Measure (ℝ × Torus2))) = hrow.toLp _ ∧
          Λ φ = hW.noiseConn.cylindricalIntegration j) ∧
      ∀ (φ : testFunctions) (i : Fin (Module.finrank ℝ Conn)),
        (fun ω => inner ℝ (stdOrthonormalBasis ℝ Conn i) (U ω φ)) =ᵐ[P]
          (Λ (testComponentEmbedding (stdOrthonormalBasis ℝ Conn i) φ) : Ω → ℝ) := by
  classical
  let : MeasurableSpace Conn := borel Conn
  let : BorelSpace Conn := ⟨rfl⟩
  let : CompleteSpace Conn := FiniteDimensional.complete ℝ Conn
  let κ := kappaOf ϰ
  let I : Set ℝ := Icc 0 T
  let Tn : ℝ≥0 := ⟨T, hT.1.le⟩
  let Wc : Ω → ℝ → TestDual Conn := fun ω t => noiseConn (W ω t)
  have hWc : IsCylindricalWiener 𝓕 P Wc := hW.noiseConn
  let b : I := ⟨T, hT.1.le, le_rfl⟩
  have ht : T ∈ Ioc 0 T := ⟨hT.1, le_rfl⟩
  have hT₁ : T ≤ 1 := hT.2.trans (by norm_num)
  obtain ⟨X, u, hXc, _, hXPath, hULim, hTest⟩ :=
    hB.exists_continuousCutoffLimit_with_uncutTestedResponse hκ hκ₁ hT.1 hT₁ hq hρ hχ hWc
  obtain ⟨_, Λ, _, _, _, _, hRow, _, _, _, hTests, _⟩ :=
    hTest Tn (NNReal.coe_pos.1 hT.1) le_rfl
  refine ⟨Λ, hRow, ?_⟩
  have hResp := Proofs.ae_cutoffLinearSum_eq_pathwiseResponse S hW hκ₁ hT.1 hT.2
    hB hq hp hχ hρ
  have hClassical := Proofs.ae_cutoffLinearSum_classical_internal S hW hκ hκ₁ hB hq hp hχ hρ
    hT.1 hT.2
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Torus2
  have hDense (m : ℕ) := (ae_ball_iff hDc).2 fun x (_ : x ∈ D) =>
    hXPath m (b, x) hT.1
  have hEq : ∀ᵐ ω ∂P, U ω = u ω T := by
    filter_upwards [hU, hULim, ae_all_iff.2 hDense, hResp, hClassical] with
      ω hUω hULimω hDenseω hRespω hClassω
    obtain ⟨F, Z, hLim, hUω⟩ := hUω
    obtain ⟨_, _, _, _, A, _, hRep, hA, _⟩ := hLim
    let cutoff (m : ℕ) (x : Torus2) := (cutoffLinearSum T χ ρ q p (W ω) m T x).fst
    have hField (m : ℕ) : (fun x => X m ((b, x), ω)) = cutoff m := by
      have hX : Continuous (fun x => X m ((b, x), ω)) :=
        (hXc m ω).comp (continuous_const.prodMk continuous_id)
      obtain ⟨_, _, _, _, hAC, _, _, _⟩ := hClassω m
      have hS := contDiff_torusLift_slice
        (f := fun t x => (cutoffLinearSum T χ ρ q p (W ω) m t x).fst) hAC.1 ht
      have hF : Continuous (cutoff m) := continuous_of_continuous_comp_torusProj hS.continuous
      apply Continuous.ext_on hDd hX hF
      intro x hx
      have he : ((2 : ℝ) ^ m)⁻¹ = (1 / 2 : ℝ) ^ m := by rw [one_div, inv_pow]
      let a := rhoEps ρ ((1 / 2 : ℝ) ^ m)
      let z : Unit × ℝ≥0 × Torus2 := ((), Tn, x)
      have ha : a 0 = 0 := by
        exact rhoEps_eq_zero_of_mem_Icc_lag hρ (by positivity) ⟨le_rfl, sq_nonneg _⟩
      have hDist (s : ℝ≥0) : IsDistribution (Wc ω (s : ℝ)) := by
        obtain ⟨k, C, hBnd⟩ := hWc.isDistribution ω s
        exact ⟨k, C, hBnd s le_rfl⟩
      have hLeft := restartWeightedResponse_eq_of_tendsto (fun _ : Unit => q) (fun _ => Tn)
        hρ ha z (NNReal.coe_pos.1 hT.1) le_rfl Wc ω hDist
        (hWc.continuous ω) (hDenseω m x hx)
      have hPath := (hRespω m T ht x).1
      rw [he] at hPath
      have hLimX := hDenseω m x hx
      have hRight : cutoff m x =
          limUnder (𝓝[>] (0 : ℝ)) (fun r => noisePathIntegral (Wc ω)
            (fun s y => a (T - s) • q s y T x) r T) := by
        change (cutoffLinearSum T χ ρ q p (W ω) m T x).fst = _
        rw [hPath]
        simp only [pathwiseResponse, ite_eq_left hT.1, Wc, a]
      have hCutoffLim := hLimX.limUnder_eq.symm.trans hRight.symm
      have hH5 := restartWeightedResponse_eq_of_tendsto (fun _ : Unit => q) (fun _ => Tn)
        hρ ha z (NNReal.coe_pos.1 hT.1) le_rfl Wc ω hDist
        (hWc.continuous ω) (hCutoffLim ▸ hLimX)
      exact hLeft.symm.trans hH5
    rw [hUω]
    apply LinearMap.ext
    intro φ
    have hTmem : T ∈ Icc (0 : ℝ) T := b.2
    have hf := tendsto_apply_of_negHolderUniformLimit hκ (by linarith) hTmem hA φ
    have hg := tendsto_apply_of_negHolderUniformLimit hκ (by linarith) hTmem hULimω.2.2 φ
    exact tendsto_nhds_unique hf (hg.congr fun m => by
      have h := ((hRep m).2.2.2.2 T ht).1
      let Xc : C(Torus2, Conn) :=
        ⟨fun x => X m ((b, x), ω), (hXc m ω).comp (continuous_const.prodMk continuous_id)⟩
      have hXRep : IsRepresentedBy (torusContinuousTestDual Xc) (cutoff m) := by
        rw [← hField m]
        exact isRepresentedBy_torusContinuousTestDual Xc
      have he := congrArg (fun f : TestDual Conn => f φ) (hXRep.testDual_eq h)
      simpa only [Xc, dite_eq_left hTmem] using he)
  intro φ i
  filter_upwards [hEq, hTests φ i] with ω hω htest
  rw [hω]
  exact htest

open scoped ContDiff in
/-- Internal (#100; C7). Translating a positive Wiener window preserves the pathwise integral.
The increment sums cancel the value at the lower endpoint. -/
theorem roughJump_noisePathIntegral_shift_internal {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Measure Ω} {𝓕 𝓕' : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}
    (hW : IsCylindricalWiener 𝓕 P W) {s : ℝ≥0}
    (hW' : IsCylindricalWiener 𝓕' P (fun sample t => W sample ((s : ℝ) + t) - W sample s))
    (sample : Ω) {r t : ℝ≥0} (hrt : r ≤ t) {I : Set ℝ} (hI : IsOpen I)
    (hSlab : Icc ((s : ℝ) + r) ((s : ℝ) + t) ⊆ I)
    {K : ℝ → Torus2 → E →L[ℝ] E}
    (hK : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (I ×ˢ univ)) :
    noisePathIntegral (fun v => W sample ((s : ℝ) + v) - W sample s)
        (fun v => K ((s : ℝ) + v)) r t =
      noisePathIntegral (W sample) K ((s : ℝ) + r) ((s : ℝ) + t) := by
  let I' := (fun v : ℝ => (s : ℝ) + v) ⁻¹' I
  have hI' : IsOpen I' := hI.preimage (continuous_const.add continuous_id)
  have hSlab' : Icc (r : ℝ) (t : ℝ) ⊆ I' :=
    fun v hv => hSlab ⟨add_le_add_right hv.1 _, add_le_add_right hv.2 _⟩
  have hK' : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) =>
      K ((s : ℝ) + p.1) (torusProj p.2)) (I' ×ˢ univ) := by
    refine hK.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn ?_
    exact fun _ hp => ⟨hp.1, mem_univ _⟩
  have hGrid (n i : ℕ) :
      uniformSlabPoint (s + r : ℝ≥0) (s + t : ℝ≥0) n i =
        (s : ℝ) + uniformSlabPoint r t n i := by
    simp only [uniformSlabPoint, NNReal.coe_add]
    ring
  let e := stdOrthonormalBasis ℝ E
  apply e.repr.injective
  ext j
  simp only [OrthonormalBasis.repr_apply_apply]
  have hAbs := hW.tendsto_inner_noisePathIntegral_grid_increment sample K hI
    (r := s + r) (t := s + t) (add_le_add_right hrt s) (by simpa only [NNReal.coe_add]) hK j
  have hRel := hW'.tendsto_inner_noisePathIntegral_grid_increment sample (fun v => K ((s : ℝ) + v))
    hI' hrt hSlab' hK' j
  have h := tendsto_nhds_unique hRel (hAbs.congr fun n => by
    simp only [hGrid, sub_sub_sub_cancel_right])
  simpa only [e, NNReal.coe_add] using h

open scoped ContDiff in
/-- Internal (#100; C7). A tested window limit in elapsed time is also a window limit
on the original Wiener path. -/
theorem roughJump_window_limit_shift_internal {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Measure Ω} {𝓕 𝓕' : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}
    (hW : IsCylindricalWiener 𝓕 P W) {s T : ℝ} (hs : 0 ≤ s) (hsT : s < T)
    (hW' : IsCylindricalWiener 𝓕' P (fun sample t => W sample (s + t) - W sample s))
    {K : ℝ → Torus2 → E →L[ℝ] E}
    (hK : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Ioo s T ×ˢ univ))
    {F : Ω → E}
    (h : Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (fun v => W sample (s + v) - W sample s) (fun v => K (s + v))
        w.1 w.2 - F sample) 2 P) ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[<] (T - s))) (𝓝 0)) :
    Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) K w.1 w.2 - F sample) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0) := by
  have hL : Tendsto (fun r : ℝ => r - s) (𝓝[>] s) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hAt : ContinuousAt (fun r : ℝ => r - s) s := by fun_prop
      simpa only [sub_self] using hAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Ioi s)] with r hr
      exact sub_pos.mpr hr
  have hR : Tendsto (fun r : ℝ => r - s) (𝓝[<] T) (𝓝[<] (T - s)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Iio T)] with r hr
      exact sub_lt_sub_right hr _
  refine (h.comp (hL.prodMap hR)).congr' ?_
  let m := (s + T) / 2
  have hm : s < m := by dsimp [m]; linarith
  have hmT : m < T := by dsimp [m]; linarith
  have hNearL : ∀ᶠ r : ℝ in 𝓝[>] s, r ∈ Ioo s m :=
    eventually_nhdsWithin_iff.mpr
      ((show ∀ᶠ r in 𝓝 s, r < m from Iio_mem_nhds hm).mono fun _ h₁ h₂ => ⟨h₂, h₁⟩)
  have hNearR : ∀ᶠ r : ℝ in 𝓝[<] T, r ∈ Ioo m T :=
    eventually_nhdsWithin_iff.mpr
      ((show ∀ᶠ r in 𝓝 T, m < r from Ioi_mem_nhds hmT).mono fun _ h₁ h₂ => ⟨h₁, h₂⟩)
  filter_upwards [hNearL.prod_mk hNearR] with w hw
  let S₀ := Real.toNNReal s
  let a := Real.toNNReal (w.1 - s)
  let b := Real.toNNReal (w.2 - s)
  have hS₀ : (S₀ : ℝ) = s := Real.coe_toNNReal _ hs
  have ha : (a : ℝ) = w.1 - s := Real.coe_toNNReal _ (sub_nonneg.mpr hw.1.1.le)
  have hb : (b : ℝ) = w.2 - s := Real.coe_toNNReal _ (sub_nonneg.mpr (hm.trans hw.2.1).le)
  have hab : a ≤ b := NNReal.coe_le_coe.mp (by rw [ha, hb]; linarith [hw.1.2, hw.2.1])
  have hW'' : IsCylindricalWiener 𝓕' P (fun sample t => W sample ((S₀ : ℝ) + t) - W sample S₀) := by
    simpa only [hS₀] using hW'
  have hSub : Icc ((S₀ : ℝ) + a) ((S₀ : ℝ) + b) ⊆ Ioo s T := by
    rw [hS₀, ha, hb, add_sub_cancel, add_sub_cancel]
    exact Icc_subset_Ioo hw.1.1 hw.2.2
  apply congrArg (fun g : Ω → E => eLpNorm g 2 P)
  funext sample
  have hEq := roughJump_noisePathIntegral_shift_internal hW hW'' sample hab isOpen_Ioo hSub hK
  rw [hS₀, ha, hb, add_sub_cancel, add_sub_cancel] at hEq
  exact congrArg (fun y => y - F sample) hEq

/-- Internal (#100; C7). The tested description of the forecast endpoint also holds when
the incoming noise starts at a positive time. -/
theorem roughJump_shifted_cutoff_endpoint_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ s T : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hT : T ∈ Ioc 0 (1 / 128)) (hs : 0 ≤ s) (hsT : s < T)
    {z : Split 𝔤 V} {d : Prepared S} (hd : IsPrepared S ϰ (Real.toNNReal T) z d)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (U : Ω → TestDual Conn) :
    let q r y v x := d.q (s + r) y (s + v) x
    let p r y v x := d.p (s + r) y (s + v) x
    let W' ω r := W ω (s + r) - W ω s
    (∀ᵐ ω ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
      IsLinearLimit ϰ (T - s) χ ρ q p (W' ω) F Z ∧ U ω = F (T - s)) →
    ∃ (𝓕' : Filtration ℝ≥0 mΩ) (hW' : IsCylindricalWiener 𝓕' P W')
      (Λ : C(Torus2, Conn) →L[ℝ] Lp ℝ 2 P),
      (∀ φ : C(Torus2, Conn),
        ∀ hrow : MemLp (spatialTestedRow q (T - s) ⇑φ) 2 (volume : Measure (ℝ × Torus2)),
        ∃ j : cylindricalIntervalClosure Conn,
          (j : Lp Conn 2 (volume : Measure (ℝ × Torus2))) = hrow.toLp _ ∧
          Λ φ = hW'.noiseConn.cylindricalIntegration j) ∧
      ∀ (φ : testFunctions) (i : Fin (Module.finrank ℝ Conn)),
        (fun ω => inner ℝ (stdOrthonormalBasis ℝ Conn i) (U ω φ)) =ᵐ[P]
          (Λ (testComponentEmbedding (stdOrthonormalBasis ℝ Conn i) φ) : Ω → ℝ) := by
  intro q p W' hU
  unfold IsPrepared at hd
  rw [Real.coe_toNNReal _ hT.1.le] at hd
  obtain ⟨_, _, _, _, _, _, _, _, hB, _, _, _, _, _, _, hq, _, hp⟩ := hd
  have hs' : (Real.toNNReal s : ℝ) = s := Real.coe_toNNReal _ hs
  obtain ⟨𝓕', _, hW'⟩ := roughJump_wiener_shift_internal hW (Real.toNNReal s)
  rw [hs'] at hW'
  let B' : ℝ → Torus2 → Conn := fun r => d.B (s + r)
  have hq' : IsCovHeatKernelCurv S S.bracket (T - s) B' q :=
    IsCovHeatKernelCurv.comp_const_add S S.bracket hs hq
  have hp' : IsCovHeatKernel (higgsAct S) (T - s) B' p :=
    IsFundamentalSolOn.comp_const_add hs hp
  have hT' : T - s ∈ Ioc 0 (1 / 128) := ⟨sub_pos.mpr hsT, (sub_le_self _ hs).trans hT.2⟩
  have hInit : ∃ A : TestDual Conn, IsInitialClassFlow S (kappaOf ϰ) (T - s) A B' := by
    rcases hs.eq_or_lt with h | h
    · exact ⟨d.A₀, by simpa only [B', ← h, sub_zero, zero_add] using hB⟩
    · have hFlow : IsYMFlowOn S (Icc 0 (T - s)) B' :=
        (hB.1.2.1.comp_const_add s).mono fun u hu =>
          show s + u ∈ Ioc 0 T from ⟨by linarith [hu.1], by linarith [hu.2]⟩
      obtain ⟨A, _, hA⟩ := hFlow.exists_isInitialClassFlow_of_Icc hκ hT'.1
        (hT'.2.trans (by norm_num))
      exact ⟨A, hA⟩
  obtain ⟨A, hA⟩ := hInit
  obtain ⟨Λ, hΛ⟩ := roughJump_cutoff_endpoint_internal S hW' hκ hκ₁ hT' hA hq' hp' hχ hρ U hU
  exact ⟨𝓕', hW', Λ, hΛ⟩

open scoped ContDiff in
/-- Internal (#100; C7). A smooth outgoing test on the cutoff endpoint equals the Wiener
window integral of the corresponding composed incoming kernel. -/
theorem roughJump_pairKernel_window_internal
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Conn}
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℝ} (hT : 0 < T)
    {q : Kernel Conn} {U : Ω → TestDual Conn}
    {Λ : C(Torus2, Conn) →L[ℝ] Lp ℝ 2 P}
    (hΛ : ∀ φ : C(Torus2, Conn),
      ∀ hrow : MemLp (spatialTestedRow q T ⇑φ) 2 (volume : Measure (ℝ × Torus2)),
      ∃ j : cylindricalIntervalClosure Conn,
        (j : Lp Conn 2 (volume : Measure (ℝ × Torus2))) = hrow.toLp _ ∧
        Λ φ = hW.cylindricalIntegration j)
    (hTest : ∀ (φ : testFunctions) (i : Fin (Module.finrank ℝ Conn)),
      (fun sample => inner ℝ (stdOrthonormalBasis ℝ Conn i) (U sample φ)) =ᵐ[P]
        (Λ (testComponentEmbedding (stdOrthonormalBasis ℝ Conn i) φ) : Ω → ℝ))
    {H : Torus2 → Conn →L[ℝ] Conn} (hH : ContDiff ℝ ∞ (H ∘ torusProj))
    {K : ℝ → Torus2 → Conn →L[ℝ] Conn}
    (hK : ∀ r ∈ Ioo 0 T, ∀ y, K r y = ∫ z, (H z).comp (q r y T z))
    (hComp : ∀ r ∈ Ioo 0 T, ∀ y, Integrable (fun z => (H z).comp (q r y T z)))
    (hSmooth : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Ioo 0 T ×ˢ univ))
    {C : ℝ} (hBound : ∀ r ∈ Ioo 0 T, ∀ y, ‖K r y‖ ≤ C) :
    Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) K w.1 w.2 - pairKernel (U sample) H) 2 P)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[<] T)) (𝓝 0) := by
  obtain ⟨F, hF, hLim⟩ := hW.exists_tendsto_eLpNorm_noisePathIntegral_window
    (le_rfl (a := (0 : ℝ))) hT hSmooth hBound
  let e := stdOrthonormalBasis ℝ Conn
  have hRows (j : Fin (Module.finrank ℝ Conn)) :
      (F j : Lp Conn 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        spatialTestedRow q T (fun z => (H z).adjoint (e j)) := by
    refine (hF j).trans ?_
    have hnull : ∀ᵐ z : ℝ × Torus2 ∂volume, z.1 ≠ T := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume T)
    filter_upwards [hnull] with z hz
    have hSame : z.1 ∈ Ioc 0 T ↔ z.1 ∈ Ioo 0 T :=
      ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 hz⟩, fun h => Ioo_subset_Ioc_self h⟩
    by_cases h : z.1 ∈ Ioo 0 T
    · have hIn : z ∈ Prod.fst ⁻¹' Ioc 0 T := hSame.mpr h
      rw [spatialTestedRow, cylindricalKernelRowOn, indicator_of_mem hIn,
        indicator_of_mem (show z ∈ Ioo 0 T ×ˢ (univ : Set Torus2) from ⟨h, mem_univ _⟩),
        cylindricalKernelRow_eq_adjoint, hK z.1 h z.2]
      let L : (Conn →L[ℝ] Conn) →L[ℝ] Conn := (ContinuousLinearMap.apply ℝ Conn (e j)).comp
        (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
      change L (∫ y, (H y).comp (q z.1 z.2 T y)) = _
      rw [← L.integral_comp_comm (𝕜 := ℝ) (Fₗ := Conn) (hComp z.1 h z.2)]
      apply integral_congr_ae
      filter_upwards with y
      change ((H y).comp (q z.1 z.2 T y)).adjoint (e j) = _
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
    · have hIn : z ∉ Prod.fst ⁻¹' Ioc 0 T := fun hz => h (hSame.mp hz)
      have hOut : z ∉ Ioo 0 T ×ˢ (univ : Set Torus2) := fun hz => h hz.1
      simp only [spatialTestedRow, cylindricalKernelRowOn, indicator_of_notMem hIn,
        indicator_of_notMem hOut]
  have hPair := hW.ae_pairKernel_eq_sum_cylindricalIntegration_of_tested hH hΛ hTest F hRows
  refine hLim.congr fun w => eLpNorm_congr_ae ?_
  filter_upwards [hPair] with sample hsample
  rw [hsample]
  rfl

/-- Internal (#100; C7). A fixed positive outgoing lag bounds the entire incoming window. -/
private theorem roughJump_glued_value_bound_internal (S : YMHSetting n 𝔤 V)
    {s T b : ℝ} (hs : 0 ≤ s) (hTb : T + b ≤ 1) (hb : 0 < b)
    {Bm Bp : ℝ → Torus2 → Conn}
    (hFlow : IsYMFlowOn S (Ioc s T) Bm) (hBp : IsYMFlowOn S (Icc T (s + 2)) Bp)
    {q qp : Kernel Conn}
    (hq : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => Bm (s + r)) q)
    (hqp : IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => Bp (T + r)) qp)
    {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn}
    (hKp : ∀ t ∈ Ioc T (s + 2), ∀ x y,
      Tendsto (fun r => qp r y (t - T) x) (𝓝[>] 0) (𝓝 (Kp t x y)))
    {Q : Kernel Conn}
    (hQ : ∀ r ∈ Ioo s T, ∀ y, ∀ t ∈ Ioc T (s + 2), ∀ x,
      Q r y t x = ∫ w, (Kp t x w).comp (q (r - s) y (T - s) w))
    (ht : T + b ∈ Ioc T (s + 2))
    (hInt : IntervalIntegrable (fun r => ⨆ y : Torus2, ‖curvature S (Bm r) y 0 1‖) volume s T) :
    ∃ C : ℝ, ∀ r ∈ Ioo s T, ∀ y x, ‖Q r y (T + b) x‖ ≤ C := by
  let N (B : ℝ → Torus2 → Conn) (r : ℝ) := ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖
  let A := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
    ((∫ r in s..T, N Bm r) + ∫ r in T..(T + b), N Bp r))
  obtain ⟨D, hD, hHeat⟩ := exists_torusHeatKernel_le_div_of_le_one
  refine ⟨A * (D / b), fun r hr y x => ?_⟩
  have hBase := norm_jumpKernel_le_of_Ioc S hFlow hBp hq hqp hKp hQ hr ht y x
  have hCurv : (∫ v in r..T, N Bm v) ≤ ∫ v in s..T, N Bm v :=
    intervalIntegral.integral_mono_interval hr.1.le hr.2.le le_rfl
      (Eventually.of_forall fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hInt
  have hLag : 0 < T + b - r := by linarith [hr.2]
  have hDen : b ≤ T + b - r := by linarith [hr.2]
  have hFlat : torusHeatKernel (T + b - r) (x - y) ≤ D / b :=
    (hHeat hLag (by linarith [hr.1]) (x - y)).trans
      (div_le_div_of_nonneg_left (zero_le_one.trans hD) hb hDen)
  refine hBase.trans (mul_le_mul ?_ hFlat (torusHeatKernel_pos hLag _).le (Real.exp_pos _).le)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hCurv le_rfl) (by positivity))

/-- Internal (#100; C7). The undifferentiated forecast is the glued Wiener window in
quadratic mean at every terminal point. -/
theorem roughJump_glued_value_window_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ s T b : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hT : T ∈ Ioc 0 (1 / 128)) (hb : b ∈ Ioc 0 (1 / 128)) (hs : 0 ≤ s) (hsT : s < T)
    {z : Split 𝔤 V} {d : Prepared S} (hd : IsPrepared S ϰ (Real.toNNReal T) z d)
    {Bp : ℝ → Torus2 → Conn} (hBp : IsYMFlowOn S (Icc T (s + 2)) Bp)
    {qp : Kernel Conn}
    (hqp : IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => Bp (T + r)) qp)
    {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn}
    (hKp : ∀ t ∈ Ioc T (s + 2), ∀ x y,
      Tendsto (fun r => qp r y (t - T) x) (𝓝[>] 0) (𝓝 (Kp t x y)))
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (U : Ω → TestDual Conn) (u : Ω → ℝ → Torus2 → Conn)
    (hU : ∀ᵐ ω ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
      IsLinearLimit ϰ (T - s) χ ρ (fun r y v x => d.q (s + r) y (s + v) x)
        (fun r y v x => d.p (s + r) y (s + v) x) (fun r => W ω (s + r) - W ω s) F Z ∧
      U ω = F (T - s) ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) b (fun r => Bp (T + r)) (U ω) (u ω)) :
    let Q r y t x := ∫ w, (Kp t x w).comp (d.q r y T w)
    ∀ x : Torus2,
      Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (fun r => noiseConn (W ω r)) (fun r y => Q r y (T + b) x)
          w.1 w.2 - u ω b x) 2 P) ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0) := by
  intro Q x
  obtain ⟨𝓕', hW', Λ, hΛ, hTests⟩ := roughJump_shifted_cutoff_endpoint_internal S hW hκ hκ₁
    hT hs hsT hd hχ hρ U (hU.mono fun _ ⟨F, Z, h, hU₀, _⟩ => ⟨F, Z, h, hU₀⟩)
  let q : Kernel Conn := fun r y v x => d.q (s + r) y (s + v) x
  let Bp' : ℝ → Torus2 → Conn := fun r => Bp (T + r)
  let Wc : Ω → ℝ → TestDual Conn := fun ω t => noiseConn (W ω t)
  have hWc : IsCylindricalWiener 𝓕 P Wc := hW.noiseConn
  have hShift : IsCylindricalWiener 𝓕' P (fun ω t => Wc ω (s + t) - Wc ω s) := by
    convert hW'.noiseConn using 1
    funext ω t
    apply LinearMap.ext
    intro φ
    rfl
  unfold IsPrepared at hd
  rw [Real.coe_toNNReal _ hT.1.le] at hd
  obtain ⟨_, _, _, _, _, _, _, _, hInit, _, _, _, _, _, _, hqd, _⟩ := hd
  have hLen : b ≤ s + 2 - T := by linarith [hb.2, hT.2]
  have ht : T + b ∈ Ioc T (s + 2) := ⟨by linarith [hb.1], by linarith⟩
  have hq : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => d.B (s + r)) q :=
    IsCovHeatKernelCurv.comp_const_add S S.bracket hs hqd
  have hFlow : IsYMFlowOn S (Ioc s T) d.B :=
    hInit.1.2.1.mono fun _ hr => ⟨hs.trans_lt hr.1, hr.2⟩
  have hSmoothFlow : IsYMFlowOn S (Icc 0 (s + 2 - T)) Bp' :=
    (hBp.comp_const_add T).mono fun r hr =>
      show T + r ∈ Icc T (s + 2) from ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let H := Kp (T + b) x
  have hLim : ∀ y, Tendsto (fun r => qp r y b x) (𝓝[>] 0) (𝓝 (H y)) := by
    intro y
    simpa only [add_sub_cancel_left] using hKp (T + b) ht x y
  obtain ⟨G, hGs, hG⟩ := exists_tendsto_isCovHeatKernelCurv_sourceSlice S
    hSmoothFlow hqp hb.1 hLen x
  have hHs : ContDiff ℝ (↑(⊤ : ℕ∞)) (H ∘ torusProj) := by
    rw [show H = G from funext fun y => tendsto_nhds_unique (hLim y) (hG y)]
    exact hGs
  have hQ (r : ℝ) (_ : r ∈ Ioo s T) (y : Torus2) (t : ℝ) (_ : t ∈ Ioc T (s + 2))
      (x' : Torus2) : Q r y t x' = ∫ w, (Kp t x' w).comp (q (r - s) y (T - s) w) := by
    simp only [Q, q, add_sub_cancel]
  have hSmooth := contDiffOn_jumpKernel_source S hBp hq hqp hKp hQ ht x
  obtain ⟨_, hInt, _⟩ := hInit.exists_integral_curvatureSup_le hκ₁
  have hInt' : IntervalIntegrable
      (fun r => ⨆ y : Torus2, ‖curvature S (d.B r) y 0 1‖) volume s T := by
    apply hInt.mono_set
    rw [uIcc_of_le hsT.le, uIcc_of_le hT.1.le]
    exact Icc_subset_Icc_left hs
  obtain ⟨_, hNorm⟩ := roughJump_glued_value_bound_internal S hs
    (by linarith [hT.2, hb.2]) hb.1 hFlow hBp hq hqp hKp hQ ht hInt'
  have hSmooth' : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × (Fin 2 → ℝ) =>
      Q (s + p.1) (torusProj p.2) (T + b) x) (Ioo 0 (T - s) ×ˢ univ) := by
    refine hSmooth.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn ?_
    exact fun _ hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have hPre (r : ℝ) (hr : r ∈ Ioo 0 (T - s)) : s + r ∈ Ioo s T :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hJoin (r : ℝ) (hr : r ∈ Ioo 0 (T - s)) (y : Torus2) :
      Q (s + r) y (T + b) x = ∫ w, (H w).comp (q r y (T - s) w) := by
    simpa only [add_sub_cancel_left] using hQ (s + r) (hPre r hr) y (T + b) ht x
  have hComp (r : ℝ) (hr : r ∈ Ioo 0 (T - s)) (y : Torus2) :
      Integrable (fun w => (H w).comp (q r y (T - s) w)) :=
    integrable_kernel_comp_of_continuous (continuous_isCovHeatKernelCurv_jump_column S hq
      hr.1 hr.2 y) (continuous_of_continuous_comp_torusProj hHs.continuous)
  have hW'lim := roughJump_pairKernel_window_internal (q := q) (U := U) (Λ := Λ)
    (K := fun r y => Q (s + r) y (T + b) x) hShift (sub_pos.mpr hsT) hΛ hTests
    hHs hJoin hComp hSmooth' (fun r hr y => hNorm _ (hPre _ hr) y x)
  have hWindow := roughJump_window_limit_shift_internal (K := fun r y => Q r y (T + b) x)
    hWc hs hsT hShift hSmooth hW'lim
  have hEq : ∀ᵐ ω ∂P, u ω b x = pairKernel (U ω) H := by
    filter_upwards [hU] with ω ⟨_, _, _, _, hProp⟩
    exact IsCovHeatPropagationCurv.apply_eq_pairKernel_sourceSlice
      (hSmoothFlow.mono (Icc_subset_Icc_right hLen))
      (IsCovHeatKernelCurv.mono_horizon S S.bracket hLen hqp)
      hκ (by linarith) hProp hb.1 le_rfl hLim
  refine hWindow.congr fun w => eLpNorm_congr_ae ?_
  filter_upwards [hEq] with ω hω
  rw [hω]

open scoped ContDiff in
/-- Internal (#100; C7). Bounded pointwise convergence of kernels on the incoming
window gives quadratic-mean convergence of their Wiener integrals. -/
theorem roughJump_window_kernel_convergence_internal {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}
    (hW : IsCylindricalWiener 𝓕 P W) {s T : ℝ} (hs : 0 ≤ s) (hsT : s < T)
    {K : ℕ → ℝ → Torus2 → E →L[ℝ] E} {J : ℝ → Torus2 → E →L[ℝ] E} {C : ℝ}
    (hK : ∀ n, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => K n z.1 (torusProj z.2))
      (Ioo s T ×ˢ univ))
    (hJ : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => J z.1 (torusProj z.2))
      (Ioo s T ×ˢ univ))
    (hKB : ∀ n r, r ∈ Ioo s T → ∀ y, ‖K n r y‖ ≤ C)
    (hJB : ∀ r, r ∈ Ioo s T → ∀ y, ‖J r y‖ ≤ C)
    (hConv : ∀ r, r ∈ Ioo s T → ∀ y, Tendsto (fun n => K n r y) atTop (𝓝 (J r y)))
    {F : ℕ → Ω → E} {G : Ω → E}
    (hF : ∀ n, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) (K n) w.1 w.2 - F n sample) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0))
    (hG : Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) J w.1 w.2 - G sample) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun sample => F n sample - G sample) 2 P) atTop (𝓝 0) := by
  obtain ⟨A, hA, hAL⟩ := hW.exists_tendsto_eLpNorm_noisePathIntegral_window hs hsT hJ hJB
  choose B hB hBL using fun n =>
    hW.exists_tendsto_eLpNorm_noisePathIntegral_window hs hsT (hK n) (hKB n)
  have hGA : G =ᵐ[P] hW.cylindricalVectorIntegral A := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hG)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hAL)
  have hFB (n : ℕ) : F n =ᵐ[P] hW.cylindricalVectorIntegral (B n) :=
    tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hF n))
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hBL n))
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioo s T
  have hNull : ∀ᵐ z : ℝ × Torus2 ∂volume, z.1 ≠ T := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume T)
  have hMemD : MeasurableSet D := measurableSet_Ioo.preimage measurable_fst
  have hFin : (volume : Measure (ℝ × Torus2)) D < ⊤ := by
    rw [Measure.volume_eq_prod, show D = Ioo s T ×ˢ univ by ext; simp [D]]
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top
      ((measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top)
      (measure_lt_top _ _)
  let f (n : ℕ) (i : Fin (Module.finrank ℝ E)) :=
    (B n i : Lp E 2 (volume : Measure (ℝ × Torus2))) - A i
  have hf (i : Fin (Module.finrank ℝ E)) (n : ℕ) :
      (f n i : ℝ × Torus2 → E) =ᵐ[volume] D.indicator
        (fun z => ((K n z.1 z.2 - J z.1 z.2).adjoint) (stdOrthonormalBasis ℝ E i)) := by
    refine (Lp.coeFn_sub _ _).trans (((hB n i).sub (hA i)).trans ?_)
    filter_upwards [hNull] with z hz
    have hI : z ∈ Prod.fst ⁻¹' Ioc s T ↔ z ∈ D := by
      simp only [D, mem_preimage, mem_Ioc, mem_Ioo, le_iff_lt_or_eq, hz, or_false]
    by_cases hzD : z ∈ D
    · rw [Pi.sub_apply, cylindricalKernelRowOn, cylindricalKernelRowOn,
        indicator_of_mem (hI.mpr hzD), indicator_of_mem (hI.mpr hzD), indicator_of_mem hzD,
        cylindricalKernelRow_eq_adjoint, cylindricalKernelRow_eq_adjoint, map_sub]
      rfl
    · simp only [Pi.sub_apply, cylindricalKernelRowOn, indicator_of_notMem hzD,
        indicator_of_notMem (mt hI.mp hzD), sub_zero]
  have hLim (i : Fin (Module.finrank ℝ E)) : Tendsto (fun n => ‖f n i‖) atTop (𝓝 0) := by
    have hPoint : ∀ᵐ z : ℝ × Torus2 ∂volume,
        Tendsto (fun n => f n i z) atTop (𝓝 0) := by
      filter_upwards [ae_all_iff.2 (fun n => hf i n)] with z hz
      refine Tendsto.congr (fun n => (hz n).symm) ?_
      by_cases hzD : z ∈ D
      · simp only [indicator_of_mem hzD]
        have h := ((ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E i)).continuous.comp
          (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.continuous).tendsto 0
        have hDiff : Tendsto (fun n => K n z.1 z.2 - J z.1 z.2) atTop (𝓝 0) := by
          simpa only [sub_self] using (hConv z.1 hzD z.2).sub_const (J z.1 z.2)
        simpa [Function.comp_def] using h.comp hDiff
      · simp only [indicator_of_notMem hzD, tendsto_const_nhds]
    let M := D.indicator (fun _ : ℝ × Torus2 => 2 * C)
    have hNorm : ∀ n, ∀ᵐ z ∂volume, ‖f n i z‖ ≤ M z := by
      intro n
      filter_upwards [hf i n] with z hz
      by_cases hzD : z ∈ D
      · simp only [hz, M, indicator_of_mem hzD]
        refine (((K n z.1 z.2 - J z.1 z.2).adjoint).le_opNorm _).trans ?_
        rw [(stdOrthonormalBasis ℝ E).orthonormal.norm_eq_one i, mul_one,
          LinearIsometryEquiv.norm_map, two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hKB n z.1 hzD z.2) (hJB z.1 hzD z.2))
      · simp only [hz, M, indicator_of_notMem hzD, norm_zero, le_refl]
    have hM : MemLp M 2 (volume : Measure (ℝ × Torus2)) :=
      memLp_indicator_const 2 hMemD.nullMeasurableSet _ (Or.inr hFin.ne)
    have hInt : Tendsto (fun n => ∫⁻ z : ℝ × Torus2, ‖f n i z‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
      rw [← lintegral_zero (μ := (volume : Measure (ℝ × Torus2)))]
      apply tendsto_lintegral_filter_of_dominated_convergence' (fun z => ‖M z‖ₑ ^ (2 : ℝ))
      · exact .of_forall fun n => (Lp.aestronglyMeasurable (f n i)).enorm.pow_const _
      · refine .of_forall fun n => (hNorm n).mono fun z hz => ?_
        exact ENNReal.rpow_le_rpow (by
          rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (hz.trans (le_abs_self _))) (by norm_num)
      · simpa only [ENNReal.toReal_ofNat] using
          (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
            (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤) hM.eLpNorm_lt_top).ne
      · refine hPoint.mono fun z hz => ?_
        simpa [Function.comp_def] using
          ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp
            (by simpa [Function.comp_def] using continuous_enorm.continuousAt.tendsto.comp hz)
    simp_rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤)
      (Lp.aestronglyMeasurable (f _ i)), ENNReal.toReal_ofNat]
    have hS := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hInt
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp
        (show Tendsto _ _ (𝓝 (0 : ℝ≥0∞)) from by simpa [Function.comp_def] using hS)
  let σ (n : ℕ) : ℝ := Real.sqrt (∑ i, ‖f n i‖ ^ 2)
  have hσ : Tendsto σ atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum Finset.univ (fun i _ => (hLim i).pow 2)
    simpa [σ, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hsum
  have hbound (n : ℕ) : eLpNorm (fun sample => F n sample - G sample) 2 P ≤
      ENNReal.ofReal (Real.sqrt 4 * σ n) := by
    rw [eLpNorm_congr_ae (show (fun sample => F n sample - G sample) =ᵐ[P] _ from (hFB n).sub hGA)]
    change eLpNorm (fun sample => hW.cylindricalVectorIntegral (B n) sample -
      hW.cylindricalVectorIntegral A sample) 2 P ≤ _
    simpa only [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, show (2 : ℝ) + 2 = 4 by norm_num]
      using hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound
      (B n) A (by norm_num : (2 : ℝ) ≤ 2) (R := σ n) (show σ n ≤ σ n from le_rfl)
  have hUpper : Tendsto (fun n => ENNReal.ofReal (Real.sqrt 4 * σ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hσ.const_mul (Real.sqrt 4))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall hbound)

open scoped ContDiff in
/-- Internal (#100; C7). On a fixed window, a bounded kernel difference quotient
identifies the derivative of the forecast along a terminal curve. -/
theorem roughJump_window_derivative_internal {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}
    (hW : IsCylindricalWiener 𝓕 P W) {s T : ℝ} (hs : 0 ≤ s) (hsT : s < T)
    {K : ℝ → ℝ → Torus2 → E →L[ℝ] E} {J : ℝ → Torus2 → E →L[ℝ] E}
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝[≠] 0))
    (hK : ∀ θ, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => K θ z.1 (torusProj z.2))
      (Ioo s T ×ˢ univ))
    (hJ : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => J z.1 (torusProj z.2))
      (Ioo s T ×ˢ univ))
    {C : ℝ}
    (hKB : ∀ n r, r ∈ Ioo s T → ∀ y, ‖slope (fun θ => K θ r y) 0 (δ n)‖ ≤ C)
    (hJB : ∀ r, r ∈ Ioo s T → ∀ y, ‖J r y‖ ≤ C)
    (hConv : ∀ r, r ∈ Ioo s T → ∀ y, HasDerivAt (fun θ => K θ r y) (J r y) 0)
    {F : Ω → ℝ → E} {G F' : Ω → E}
    (hF : ∀ θ, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) (K θ) w.1 w.2 - F sample θ) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0))
    (hG : Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) J w.1 w.2 - G sample) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0))
    (hF' : ∀ᵐ sample ∂P, HasDerivAt (F sample) (F' sample) 0) : G =ᵐ[P] F' := by
  let D (n : ℕ) (r : ℝ) (y : Torus2) := slope (fun θ => K θ r y) 0 (δ n)
  have hDS (n : ℕ) : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => D n z.1 (torusProj z.2))
      (Ioo s T ×ˢ univ) := by
    simpa only [D, slope, sub_zero, vsub_eq_sub] using ((hK (δ n)).sub (hK 0)).const_smul (δ n)⁻¹
  have hDL (n : ℕ) : Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) (D n) w.1 w.2 - slope (F sample) 0 (δ n)) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0) := by
    let Λ : Fin 2 → E →L[ℝ] E := ![(δ n)⁻¹ • ContinuousLinearMap.id ℝ E,
      (- (δ n)⁻¹) • ContinuousLinearMap.id ℝ E]
    let l : Fin 2 → ℝ := ![δ n, 0]
    have he (r : ℝ) (_ : r ∈ Ioo s T) (y : Torus2) :
        D n r y = ∑ i, (Λ i).comp (K (l i) r y) := by
      ext v
      simp [D, Λ, l, slope, Fin.sum_univ_two, sub_eq_add_neg]
    have h := hW.tendsto_eLpNorm_noisePathIntegral_window_sum_clm hs hsT Λ
      (K := fun i => K (l i)) (fun i => hK (l i)) he (fun i => hF (l i))
    simpa [Λ, l, slope, Fin.sum_univ_two, smul_sub, sub_eq_add_neg] using h
  have hL := roughJump_window_kernel_convergence_internal hW hs hsT hDS hJ hKB hJB
    (fun r hr y => (hConv r hr y).tendsto_slope.comp hδ) hDL hG
  obtain ⟨φ, hφtop, hφ⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hL).exists_seq_tendsto_ae'
  filter_upwards [hφ, hF'] with sample hGsample hFsample
  exact tendsto_nhds_unique hGsample ((hFsample.tendsto_slope.comp hδ).comp hφtop)

/-- Internal (#100; C7). Pointwise versions agree on a common product-measure event
when the forecast paths are almost surely continuous. -/
private theorem roughJump_ae_eq_continuous_sections_internal {Ω E : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    {F : Ω → Torus2 → E} {G : Torus2 × Ω → E} (hG : StronglyMeasurable G)
    (hF : ∀ᵐ sample ∂P, Continuous (F sample))
    (h : ∀ x, ∀ᵐ sample ∂P, G (x, sample) = F sample x) :
    ∀ᵐ sample ∂P, ∀ᵐ x ∂(volume : Measure Torus2), G (x, sample) = F sample x := by
  borelize E
  let R (n : ℕ) := (stronglyMeasurable_id (α := Torus2)).approx n
  let Z (n : ℕ) (p : Torus2 × Ω) := G (R n p.1, p.2)
  have hZ (n : ℕ) : StronglyMeasurable (Z n) :=
    (hG.measurable.comp (((R n).measurable.comp measurable_fst).prodMk
      measurable_snd)).stronglyMeasurable
  have hEv : ∀ᵐ sample ∂P, ∀ n (x : (R n).range), G (x, sample) = F sample x :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun x => h x
  have hFull : ∀ᵐ sample ∂P, ∀ x : Torus2,
      Tendsto (fun n => Z n (x, sample)) atTop (𝓝 (F sample x)) := by
    filter_upwards [hF, hEv] with sample hs he x
    have hConv := (hs.tendsto x).comp ((stronglyMeasurable_id (α := Torus2)).tendsto_approx x)
    exact hConv.congr (fun n => (he n ⟨R n x, SimpleFunc.mem_range_self _ _⟩).symm)
  have hMeas : AEStronglyMeasurable (fun p : Torus2 × Ω => F p.2 p.1) (volume.prod P) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hZ n).aestronglyMeasurable)
      ((Measure.quasiMeasurePreserving_snd.ae hFull).mono fun p hp => hp p.1)
  have hEq : G =ᵐ[(volume : Measure Torus2).prod P] hMeas.mk (fun p => F p.2 p.1) := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hG.measurable hMeas.stronglyMeasurable_mk.measurable)).2
    filter_upwards [Measure.ae_ae_of_ae_prod hMeas.ae_eq_mk] with x hx
    filter_upwards [h x, hx] with sample h₁ h₂
    exact h₁.trans h₂
  exact Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hEq.trans hMeas.ae_eq_mk.symm))

open scoped ContDiff in
/-- Internal (#100; C7). A uniform bound on terminal partials permits differentiation
of a torus family of Wiener-window limits in each spatial direction. -/
theorem roughJump_spatial_derivative_window_internal {Ω : Type*} {E : Type u}
    [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}
    (hW : IsCylindricalWiener 𝓕 P W) {s T : ℝ} (hs : 0 ≤ s) (hsT : s < T)
    {Q : Torus2 → ℝ → Torus2 → E →L[ℝ] E} (k : Fin 2)
    (hQ : ∀ x, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => Q x z.1 (torusProj z.2))
      (Ioo s T ×ˢ univ))
    (hQT : ∀ r ∈ Ioo s T, ∀ y, ContDiff ℝ 1 ((fun x => Q x r y) ∘ torusProj))
    (J : Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    (hJ : ∀ x r y, J x r y = torusPartial k (fun z => Q z r y) x)
    (hJS : ∀ x, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => J x z.1 (torusProj z.2))
      (Ioo s T ×ˢ univ))
    {C : ℝ} (hJB : ∀ x r, r ∈ Ioo s T → ∀ y, ‖J x r y‖ ≤ C)
    {u : Ω → Torus2 → E} (hu : ∀ᵐ sample ∂P, ContDiff ℝ 1 (u sample ∘ torusProj))
    (hU : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) (Q x) w.1 w.2 - u sample x) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0))
    {G : Torus2 × Ω → E}
    (hG : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) (J x) w.1 w.2 - G (x, sample)) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0)) :
    ∀ x, ∀ᵐ sample ∂P, G (x, sample) = torusPartial k (u sample) x := by
  intro x
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let e : Fin 2 → ℝ := Pi.single k 1
  let X (θ : ℝ) := torusProj (ξ + θ • e)
  have hX : X 0 = torusProj ξ := by simp [X]
  let δ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hδ₀ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hδ₀ n).ne'⟩
    simpa only [δ, Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hAlong {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {f : Torus2 → Y} (hf : ContDiff ℝ 1 (f ∘ torusProj)) (θ : ℝ) :
      HasDerivAt (fun t => f (X t)) (torusPartial k f (X θ)) θ := by
    have hLine : HasDerivAt (fun t : ℝ => ξ + t • e) e θ := by
      simpa using ((hasDerivAt_id θ).smul_const e).const_add ξ
    have hD := (hf.differentiable (by simp) (ξ + θ • e)).hasFDerivAt
    have h := hD.comp_hasDerivAt θ hLine
    simpa only [X, torusPartial_torusProj hD.differentiableAt, e, Function.comp_def] using h
  refine roughJump_window_derivative_internal hW hs hsT hδ (fun θ => hQ (X θ))
    (hJS (torusProj ξ)) ?_ (hJB (torusProj ξ)) ?_ (fun θ => hU (X θ)) (hG (torusProj ξ)) ?_
  · intro n r hr y
    have hD (θ : ℝ) : HasDerivAt (fun t => Q (X t) r y) (J (X θ) r y) θ := by
      rw [hJ]
      exact hAlong (hQT r hr y) θ
    have hBound := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun θ _ => (hD θ).hasDerivWithinAt) (fun θ _ => hJB (X θ) r hr y)
      (δ n) (right_mem_Icc.mpr (hδ₀ n).le)
    simp only [slope, sub_zero, vsub_eq_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hδ₀ n))]
    exact (mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using hBound)
      (inv_nonneg.mpr (hδ₀ n).le)).trans_eq (by field_simp [(hδ₀ n).ne'])
  · intro r hr y
    rw [hJ, ← hX]
    exact hAlong (hQT r hr y) 0
  · filter_upwards [hu] with sample hf
    rw [← hX]
    exact hAlong hf 0

/-- Internal (#100; C7). At a positive outgoing lag the terminal covariant gradients
are uniformly bounded over the incoming window. -/
private theorem roughJump_glued_gradient_bound_internal (S : YMHSetting n 𝔤 V)
    {s T b : ℝ} (hs : 0 ≤ s) (hT : T ≤ 1 / 128) (hb : b ∈ Ioc 0 (1 / 128))
    {Bm Bp : ℝ → Torus2 → Conn}
    (hBm : IsYMFlowOn S (Ioc s T) Bm) (hBp : IsYMFlowOn S (Icc T (s + 2)) Bp)
    (hInt : IntervalIntegrable (fun r => ⨆ y : Torus2, ‖curvature S (Bm r) y 0 1‖) volume s T)
    {q qp : Kernel Conn}
    (hq : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => Bm (s + r)) q)
    (hqp : IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => Bp (T + r)) qp)
    {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn}
    (hKp : ∀ t ∈ Ioc T (s + 2), ∀ x y,
      Tendsto (fun r => qp r y (t - T) x) (𝓝[>] 0) (𝓝 (Kp t x y)))
    {Q : Kernel Conn}
    (hQ : ∀ r ∈ Ioo s T, ∀ y, ∀ t ∈ Ioc T (s + 2), ∀ x,
      Q r y t x = ∫ w, (Kp t x w).comp (q (r - s) y (T - s) w)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k r, r ∈ Ioo s T → ∀ y x,
      ‖curvatureTerminalGradientKernel S Bp Q k r y (T + b) x‖ ≤ C := by
  obtain ⟨C, hC, hGrad⟩ := exists_norm_terminalGradient_jumpKernel_le_of_Ioc
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨D, hD, hHeat⟩ := exists_torusHeatKernel_sub_integral_rpow_le
  let m := T + b / 2
  have hTm : T < m := by dsimp [m]; linarith [hb.1]
  have hmt : m < T + b := by dsimp [m]; linarith [hb.1]
  let N (B : ℝ → Torus2 → Conn) (r : ℝ) := ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖
  let F := 4 * ‖S.bracket.toContinuousBilinearMap‖
  let X := (∫ r in s..T, N Bm r) + ∫ r in T..(T + b), N Bp r
  let G := weightedCurvatureGradient01L1 S S.bracket Bp m (T + b)
  have hb₀ := hb.1
  have hG : 0 ≤ G := by
    apply intervalIntegral.integral_nonneg hmt.le
    intro r _
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
      (Real.iSup_nonneg fun _ => norm_nonneg _))
  refine ⟨C * Real.exp (F * X) * (1 + G) / Real.sqrt (T + b - m) * (D / b), by positivity, ?_⟩
  intro k r hr y x
  have hBase := hGrad S hBm hBp hq hqp hKp hQ hr.1 hr.2 hTm hmt
    (by linarith [hb.2]) (by dsimp [m]; linarith [hb.2]) k y x
  have hCurv : (∫ v in r..T, N Bm v) ≤ ∫ v in s..T, N Bm v :=
    intervalIntegral.integral_mono_interval hr.1.le hr.2.le le_rfl
      (Eventually.of_forall fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hInt
  let τ := 8 * (T + b - m) + (m - r)
  have hτ : b ≤ τ := by dsimp [τ, m]; linarith [hr.2, hb.1]
  have hτ₂ : τ ≤ 2 := by dsimp [τ, m]; linarith [hr.1, hb.2]
  have hFlat := ((hHeat τ (hb.1.trans_le hτ) hτ₂ x).1 y).trans
    (div_le_div_of_nonneg_left hD.le hb.1 hτ)
  have hExp : Real.exp (F * ((∫ v in r..T, N Bm v) + ∫ v in T..(T + b), N Bp v)) ≤
      Real.exp (F * X) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (add_le_add hCurv le_rfl) (by positivity))
  refine hBase.trans (mul_le_mul ?_ hFlat (torusHeatKernel_pos (hb.1.trans_le hτ) _).le
    (by positivity))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hExp hC.le) (by positivity)) (Real.sqrt_nonneg _)

open scoped ContDiff in
/-- Internal (#100; C7). Subtracting an operator applied to a Wiener window
commutes with the quadratic-mean window limit. -/
private theorem roughJump_sub_window_internal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : Ω → ℝ → TestDual Conn} (hW : IsCylindricalWiener 𝓕 P W)
    {s T : ℝ} (hs : 0 ≤ s) (hsT : s < T) (A : Conn →L[ℝ] Conn)
    {K Q : ℝ → Torus2 → Conn →L[ℝ] Conn}
    (hK : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2)) (Ioo s T ×ˢ univ))
    (hQ : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => Q z.1 (torusProj z.2)) (Ioo s T ×ˢ univ))
    {G u : Ω → Conn}
    (hGL : Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) K w.1 w.2 - G sample) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0))
    (hU : Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) Q w.1 w.2 - u sample) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0)) :
    Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) (fun r y => K r y - A.comp (Q r y)) w.1 w.2 -
        (G sample - A (u sample))) 2 P) ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0) := by
  let L : Fin 2 → Conn →L[ℝ] Conn := ![ContinuousLinearMap.id ℝ Conn, -A]
  let R : Fin 2 → ℝ → Torus2 → Conn →L[ℝ] Conn := ![K, Q]
  let v : Fin 2 → Ω → Conn := ![G, u]
  have hR (i : Fin 2) : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      R i z.1 (torusProj z.2)) (Ioo s T ×ˢ univ) := by
    fin_cases i
    · exact hK
    · exact hQ
  have hRL (i : Fin 2) : Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) (R i) w.1 w.2 - v i sample) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0) := by
    fin_cases i
    · exact hGL
    · exact hU
  have hLin (r : ℝ) (_ : r ∈ Ioo s T) (y : Torus2) :
      K r y - A.comp (Q r y) = ∑ i, (L i).comp (R i r y) := by
    ext z
    simp [L, R, Fin.sum_univ_two, sub_eq_add_neg]
  simpa [L, v, Fin.sum_univ_two, sub_eq_add_neg] using
    hW.tendsto_eLpNorm_noisePathIntegral_window_sum_clm hs hsT L hR hLin hRL

open scoped ContDiff in
/-- Internal (#100; C7). Recover the terminal covariant derivative from the
value and gradient window limits. -/
private theorem roughJump_gradient_window_from_rows_internal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : Ω → ℝ → TestDual Conn} (hW : IsCylindricalWiener 𝓕 P W)
    {s T : ℝ} (hs : 0 ≤ s) (hsT : s < T) (k : Fin 2)
    {A : Torus2 → Conn →L[ℝ] Conn} (hAs : Continuous A)
    {K Q : Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    (hKS : ∀ x, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => K x z.1 (torusProj z.2))
      (Ioo s T ×ˢ univ))
    (hQS : ∀ x, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => Q x z.1 (torusProj z.2))
      (Ioo s T ×ˢ univ))
    (hQT : ∀ r ∈ Ioo s T, ∀ y, ContDiff ℝ 1 ((fun x => Q x r y) ∘ torusProj))
    (hJ : ∀ x r y, K x r y - (A x).comp (Q x r y) = torusPartial k (fun z => Q z r y) x)
    {C : ℝ} (hJB : ∀ x r, r ∈ Ioo s T → ∀ y, ‖K x r y - (A x).comp (Q x r y)‖ ≤ C)
    {G : Torus2 × Ω → Conn} (hG : StronglyMeasurable G) {u : Ω → Torus2 → Conn}
    (hu : ∀ᵐ sample ∂P, ContDiff ℝ 2 (u sample ∘ torusProj))
    (hGL : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) (K x) w.1 w.2 - G (x, sample)) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0))
    (hU : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) (Q x) w.1 w.2 - u sample x) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0)) :
    ∀ᵐ sample ∂P, ∀ᵐ x ∂(volume : Measure Torus2),
      G (x, sample) = torusPartial k (u sample) x + A x (u sample x) := by
  let J x r y := K x r y - (A x).comp (Q x r y)
  have hJS (x : Torus2) : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => J x z.1 (torusProj z.2)) (Ioo s T ×ˢ univ) :=
    (hKS x).sub (contDiffOn_const.clm_comp (hQS x))
  have hJL (x : Torus2) := roughJump_sub_window_internal hW hs hsT (A x) (K := K x) (Q := Q x)
    (hKS x) (hQS x) (hGL x) (hU x)
  have hu₁ : ∀ᵐ sample ∂P, ContDiff ℝ 1 (u sample ∘ torusProj) :=
    hu.mono (fun _ h => h.of_le (by norm_num))
  have hId (x : Torus2) : ∀ᵐ sample ∂P,
      G (x, sample) - A x (u sample x) = torusPartial k (u sample) x :=
    roughJump_spatial_derivative_window_internal (Q := Q) (u := u)
      (G := fun p => G p - A p.1 (u p.2 p.1)) hW hs hsT k hQS hQT J hJ hJS hJB hu₁ hU hJL x
  let F (sample : Ω) (x : Torus2) := torusPartial k (u sample) x + A x (u sample x)
  refine roughJump_ae_eq_continuous_sections_internal (F := F) hG ?_ ?_
  · filter_upwards [hu] with sample h
    exact (continuous_of_continuous_comp_torusProj
      (contDiff_torusPartial_of_contDiff_two h k).continuous).add
      (hAs.clm_apply (continuous_of_continuous_comp_torusProj h.continuous))
  · intro x
    filter_upwards [hId x] with sample h
    exact (sub_eq_iff_eq_add).1 h

open scoped ContDiff in
/-- Internal (#100; C7). The joint terminal-gradient Wiener field represents
the covariant derivative of the propagated forecast. -/
theorem roughJump_glued_gradient_window_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Conn}
    (hW : IsCylindricalWiener 𝓕 P W)
    {s T b : ℝ} (hs : 0 ≤ s) (hsT : s < T) (hT : T ≤ 1 / 128) (hb : b ∈ Ioc 0 (1 / 128))
    {Bm Bp : ℝ → Torus2 → Conn}
    (hBm : IsYMFlowOn S (Ioc s T) Bm) (hBp : IsYMFlowOn S (Icc T (s + 2)) Bp)
    (hInt : IntervalIntegrable (fun r => ⨆ y : Torus2, ‖curvature S (Bm r) y 0 1‖) volume s T)
    {q qp : Kernel Conn}
    (hq : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => Bm (s + r)) q)
    (hqp : IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => Bp (T + r)) qp)
    {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn}
    (hKp : ∀ t ∈ Ioc T (s + 2), ∀ x y,
      Tendsto (fun r => qp r y (t - T) x) (𝓝[>] 0) (𝓝 (Kp t x y)))
    {Q : Kernel Conn}
    (hQ : ∀ r ∈ Ioo s T, ∀ y, ∀ t ∈ Ioc T (s + 2), ∀ x,
      Q r y t x = ∫ w, (Kp t x w).comp (q (r - s) y (T - s) w))
    (k : Fin 2) {u : Ω → Torus2 → Conn}
    (hu : ∀ᵐ sample ∂P, ContDiff ℝ 2 (u sample ∘ torusProj))
    (hU : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) (fun r y => Q r y (T + b) x) w.1 w.2 - u sample x) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0)) :
    ∃ G : Torus2 × Ω → Conn, StronglyMeasurable G ∧
      (∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
        noisePathIntegral (W sample)
          (fun r y => curvatureTerminalGradientKernel S Bp Q k r y (T + b) x) w.1 w.2 -
            G (x, sample)) 2 P) ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0)) ∧
      ∀ᵐ sample ∂P, ∀ᵐ x ∂(volume : Measure Torus2),
        G (x, sample) = torusPartial k (u sample) x +
          oneFormKernelConnection S.bracket (Bp (T + b)) k x (u sample x) := by
  have ht : T + b ∈ Ioc T (s + 2) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  let K x r y := curvatureTerminalGradientKernel S Bp Q k r y (T + b) x
  let Q₀ x r y := Q r y (T + b) x
  let A := oneFormKernelConnection S.bracket (Bp (T + b)) k
  let J x r y := K x r y - (A x).comp (Q₀ x r y)
  have hJ (x r y) : J x r y = torusPartial k (fun z => Q₀ z r y) x := by
    dsimp only [J, K, Q₀, A, curvatureTerminalGradientKernel, covDTerminalKernel]
    exact add_sub_cancel_right _ _
  have hAs : Continuous A := by
    have hB := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hBp.1 (Ioc_subset_Icc_self ht)).continuous
    have hComp : Continuous (fun x => Bp (T + b) x k) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).continuous.comp hB
    apply (Proofs.curvatureHeatAction S.bracket).continuous.comp
    exact continuous_pi fun i => continuous_pi fun l => by
      by_cases h : l = i
      · simpa only [ite_eq_left h] using hComp
      · simpa only [ite_eq_right h] using continuous_const (y := (0 : 𝔤))
  obtain ⟨C₁, hC₁, hGrad⟩ := roughJump_glued_gradient_bound_internal S hs hT hb hBm hBp
    hInt hq hqp hKp hQ
  obtain ⟨C₂, hC₂⟩ := roughJump_glued_value_bound_internal S hs
    (by linarith [hb.2]) hb.1 hBm hBp hq hqp hKp hQ ht hInt
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (univ : Set Torus2)).exists_bound_of_continuousOn
    hAs.continuousOn
  have hM₀ : 0 ≤ M := (norm_nonneg (A 0)).trans (hM 0 (mem_univ _))
  have hJB (x r) (hr : r ∈ Ioo s T) (y : Torus2) : ‖J x r y‖ ≤ C₁ + M * C₂ :=
    (norm_sub_le _ _).trans (add_le_add (hGrad k r hr y x)
      (((A x).opNorm_comp_le (Q₀ x r y)).trans
        (mul_le_mul (hM x (mem_univ _)) (hC₂ r hr y x) (norm_nonneg _) hM₀)))
  have hS (x) := contDiffOn_jumpKernel_source S hBp hq hqp hKp hQ ht x
  have hKS (x) := contDiffOn_terminalGradient_jumpKernel_source S hBp hq hqp hKp hQ k ht x
  obtain ⟨G, hG, hGL⟩ := hW.exists_stronglyMeasurable_terminalGradient_jumpField
    S hs hsT hBm hInt hBp hq hqp hKp hQ ht.1 ht.2 k
  have hCol (r : ℝ) (hr : r ∈ Ioo s T) (y : Torus2) :
      ContDiff ℝ 1 ((fun x => Q₀ x r y) ∘ torusProj) :=
    (contDiff_jumpKernel_target S hBp hq hqp hKp hQ hr ht y).of_le (by simp)
  refine ⟨G, hG, hGL, ?_⟩
  exact roughJump_gradient_window_from_rows_internal hW hs hsT k (K := K) (Q := Q₀) (A := A)
    hAs hKS hS hCol hJ hJB hG hu hGL hU

open scoped ContDiff in
/-- Internal (#100; C7). The glued curl and negative divergence Wiener window
represents the corresponding derivatives of the almost surely smooth forecast. -/
theorem roughJump_glued_curlDiv_window_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Conn}
    (hW : IsCylindricalWiener 𝓕 P W)
    {s T b : ℝ} (hs : 0 ≤ s) (hsT : s < T) (hT : T ≤ 1 / 128) (hb : b ∈ Ioc 0 (1 / 128))
    {Bm Bp : ℝ → Torus2 → Conn}
    (hBm : IsYMFlowOn S (Ioc s T) Bm) (hBp : IsYMFlowOn S (Icc T (s + 2)) Bp)
    (hInt : IntervalIntegrable (fun r => ⨆ y : Torus2, ‖curvature S (Bm r) y 0 1‖) volume s T)
    {q qp : Kernel Conn}
    (hq : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => Bm (s + r)) q)
    (hqp : IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => Bp (T + r)) qp)
    {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn}
    (hKp : ∀ t ∈ Ioc T (s + 2), ∀ x y,
      Tendsto (fun r => qp r y (t - T) x) (𝓝[>] 0) (𝓝 (Kp t x y)))
    {Q : Kernel Conn}
    (hQ : ∀ r ∈ Ioo s T, ∀ y, ∀ t ∈ Ioc T (s + 2), ∀ x,
      Q r y t x = ∫ w, (Kp t x w).comp (q (r - s) y (T - s) w))
    {u : Ω → Torus2 → Conn}
    (hu : ∀ᵐ sample ∂P, ContDiff ℝ 2 (u sample ∘ torusProj))
    (hU : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) (fun r y => Q r y (T + b) x) w.1 w.2 - u sample x) 2 P)
      ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0)) :
    ∃ (K : Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn) (G : Torus2 × Ω → Conn),
      (∀ x r, r ∈ Ioo s T → ∀ y v,
        K x r y v 0 = covariantCurl S (Bp (T + b)) (fun z => Q r y (T + b) z v) x ∧
        K x r y v 1 = -covCodiff S.bracket (Bp (T + b)) (fun z => Q r y (T + b) z v) x) ∧
      StronglyMeasurable G ∧
      (∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
        noisePathIntegral (W sample) (K x) w.1 w.2 - G (x, sample)) 2 P)
        ((𝓝[>] s) ×ˢ (𝓝[<] T)) (𝓝 0)) ∧
      ∀ᵐ sample ∂P, ∀ᵐ x ∂(volume : Measure Torus2),
        G (x, sample) 0 = covariantCurl S (Bp (T + b)) (u sample) x ∧
        G (x, sample) 1 = -covCodiff S.bracket (Bp (T + b)) (u sample) x := by
  have ht : T + b ∈ Ioc T (s + 2) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  choose K hK using exists_curlDivKernel_jumpKernel S hBp hq hqp hKp hQ ht (Bp (T + b))
  obtain ⟨G, hG, hGL⟩ := hW.exists_stronglyMeasurable_curlDiv_jumpField S hs hsT hBm hInt
    hBp hq hqp hKp hQ ht.1 ht.2 hK
  choose F hF hFL hFI using fun k : Fin 2 =>
    roughJump_glued_gradient_window_internal S hW hs hsT hT hb hBm hBp hInt hq hqp hKp hQ k hu hU
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤)
  let pack (L M : Conn →L[ℝ] 𝔤) : Conn →L[ℝ] Conn :=
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm.toLinearMap.comp
      (LinearMap.pi ![L.toLinearMap, M.toLinearMap])).toContinuousLinearMap
  let L : Fin 2 → Conn →L[ℝ] Conn := ![pack (p 1) (p 0), pack (-p 0) (p 1)]
  let J k x r y := curvatureTerminalGradientKernel S Bp Q k r y (T + b) x
  have hL (v w : Conn) : (L 0 v + L 1 w) 0 = v 1 - w 0 ∧
      (L 0 v + L 1 w) 1 = v 0 + w 1 := ⟨(sub_eq_add_neg _ _).symm, rfl⟩
  have hRow x r (hr : r ∈ Ioo s T) y : K x r y = ∑ k, (L k).comp (J k x r y) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [Fin.sum_univ_two]
    apply PiLp.ext
    have h := curlDivKernel_jump_eq_terminalGradientKernel S hBp hq hqp hKp hQ ht x (hK x)
      r hr y v
    exact Fin.forall_fin_two.mpr ⟨h.1.trans (hL (J 0 x r y v) (J 1 x r y v)).1.symm,
      h.2.trans (hL (J 0 x r y v) (J 1 x r y v)).2.symm⟩
  have hComb := hW.ae_eq_sum_clm_windowField hs hsT L
    (fun k x => contDiffOn_terminalGradient_jumpKernel_source S hBp hq hqp hKp hQ k ht x)
    hRow (fun k => (hF k).aestronglyMeasurable) hG.aestronglyMeasurable hFL hGL
  have hComponent {f : Torus2 → Conn} (hf : ContDiff ℝ 1 (f ∘ torusProj)) (k i : Fin 2)
      (x : Torus2) :
      (torusPartial k f x + oneFormKernelConnection S.bracket (Bp (T + b)) k x (f x)) i =
        covD S.bracket (Bp (T + b)) k (fun y => f y i) x := by
    have hPart := torusPartial_clm_comp (p i) hf k x
    change torusPartial k (fun y => f y i) x = (torusPartial k f x) i at hPart
    change (torusPartial k f x) i +
      (∑ l : Fin 2, S.bracket (if l = i then Bp (T + b) x k else 0) (f x l)) = _
    rw [covD, hPart, Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  refine ⟨K, G, hK, hG, hGL, ?_⟩
  filter_upwards [hComb.2, hFI 0, hFI 1, hu] with sample he h₀ h₁ hSm
  filter_upwards [he, h₀, h₁] with x hE hv hw
  have hf : ContDiff ℝ 1 (u sample ∘ torusProj) := hSm.of_le (by decide)
  have hFc (k i : Fin 2) (hk : F k (x, sample) = torusPartial k (u sample) x +
      oneFormKernelConnection S.bracket (Bp (T + b)) k x (u sample x)) :
      F k (x, sample) i = covD S.bracket (Bp (T + b)) k (fun y => u sample y i) x :=
    congrArg (fun v : Conn => v i) hk |>.trans (hComponent hf k i x)
  rw [hE, Fin.sum_univ_two, (hL _ _).1, (hL _ _).2]
  simp [hFc 0 _ hv, hFc 1 _ hw, covariantCurl, covCodiff, Fin.sum_univ_two]

/-- Internal (#100; C7). At a prepared rough-to-smooth jump, both forecast moments
exist and their sum is twice the deterministic glued curl-kernel square. -/
theorem roughJump_forecast_moment_eq_glued_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ s T b : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hT : T ∈ Ioc 0 (1 / 128)) (hb : b ∈ Ioc 0 (1 / 128)) (hs : 0 ≤ s) (hsT : s < T)
    {z : Split 𝔤 V} {d : Prepared S} (hd : IsPrepared S ϰ (Real.toNNReal T) z d)
    {A : Torus2 → Conn} {Bp : ℝ → Torus2 → Conn} (hBp : IsSmoothYMFlowFrom S A Bp)
    {qp : Kernel Conn} (hqp : IsCovHeatKernelCurv S S.bracket (s + 2 - T) Bp qp)
    {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn}
    (hKp : ∀ t ∈ Ioc T (s + 2), ∀ x y,
      Tendsto (fun r => qp r y (t - T) x) (𝓝[>] 0) (𝓝 (Kp t x y)))
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (U : Ω → TestDual Conn) (u : Ω → ℝ → Torus2 → Conn)
    (hU : ∀ᵐ sample ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
      IsLinearLimit ϰ (T - s) χ ρ (fun r y v x => d.q (s + r) y (s + v) x)
        (fun r y v x => d.p (s + r) y (s + v) x)
        (fun r => W sample (s + r) - W sample s) F Z ∧ U sample = F (T - s) ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) b Bp (U sample) (u sample)) :
    let Q r y x := ∫ w, (Kp (T + b) x w).comp (d.q r y T w)
    let f₀ := fun sample => ∫ x, ‖covariantCurl S (Bp b) (u sample b) x‖ ^ 2
    let f₁ := fun sample => ∫ x, ‖covCodiff S.bracket (Bp b) (u sample b) x‖ ^ 2
    Integrable f₀ P ∧ Integrable f₁ P ∧ (∫ sample, f₀ sample + f₁ sample ∂P) =
      2 * ∫ x, ∫ ζ in Prod.fst ⁻¹' Ioo s T, ∑ i,
        ‖covariantCurl S (Bp b) (fun x' => Q ζ.1 ζ.2 x' (stdOrthonormalBasis ℝ Conn i)) x‖ ^ 2 := by
  intro _ _ _
  let B := fun r => Bp (-T + r)
  let Q r y t x := ∫ w, (Kp t x w).comp (d.q r y T w)
  have hB : IsYMFlowOn S (Icc T (s + 2)) B :=
    (hBp.1.comp_const_add (-T)).mono fun r hr =>
      show -T + r ∈ Ici (0 : ℝ) from by
        simpa only [mem_Ici, sub_eq_add_neg, add_comm] using sub_nonneg.mpr hr.1
  have hBA : (fun r => B (T + r)) = Bp := by
    funext r
    simp only [B, ← add_assoc, neg_add_cancel, zero_add]
  have hEnd : B (T + b) = Bp b := congrFun hBA b
  have hqp' : IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => B (T + r)) qp := by
    rw [hBA]
    exact hqp
  have hU' : ∀ᵐ sample ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
      IsLinearLimit ϰ (T - s) χ ρ (fun r y v x => d.q (s + r) y (s + v) x)
        (fun r y v x => d.p (s + r) y (s + v) x)
        (fun r => W sample (s + r) - W sample s) F Z ∧ U sample = F (T - s) ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) b
        (fun r => B (T + r)) (U sample) (u sample) := by
    rw [hBA]
    exact hU
  have hVal := roughJump_glued_value_window_internal S hW hκ hκ₁ hT hb hs hsT hd
    hB hqp' hKp hχ hρ U u hU'
  have hSmooth : ∀ᵐ sample ∂P, ContDiff ℝ 2 (u sample b ∘ torusProj) := by
    filter_upwards [hU] with sample ⟨_, _, _, _, h⟩
    exact (contDiff_torusLift_slice h.1.1 ⟨hb.1, le_rfl⟩).of_le (by simp)
  unfold IsPrepared at hd
  rw [Real.coe_toNNReal _ hT.1.le] at hd
  obtain ⟨_, _, _, _, _, _, _, _, hInit, _, _, _, _, _, _, hqd, _⟩ := hd
  let q : Kernel Conn := fun r y t x => d.q (s + r) y (s + t) x
  have hq : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => d.B (s + r)) q :=
    IsCovHeatKernelCurv.comp_const_add S S.bracket hs hqd
  have hFlow : IsYMFlowOn S (Ioc s T) d.B :=
    hInit.1.2.1.mono fun _ hr => ⟨hs.trans_lt hr.1, hr.2⟩
  obtain ⟨_, hInt₀, _⟩ := hInit.exists_integral_curvatureSup_le hκ₁
  have hInt : IntervalIntegrable
      (fun r => ⨆ y : Torus2, ‖curvature S (d.B r) y 0 1‖) volume s T := by
    apply hInt₀.mono_set
    rw [uIcc_of_le hsT.le, uIcc_of_le hT.1.le]
    exact Icc_subset_Icc_left hs
  have hQ (r : ℝ) (_ : r ∈ Ioo s T) (y : Torus2) (t : ℝ) (_ : t ∈ Ioc T (s + 2))
      (x : Torus2) : Q r y t x = ∫ w, (Kp t x w).comp (q (r - s) y (T - s) w) := by
    simp only [Q, q, add_sub_cancel]
  have ht : T + b ∈ Ioc T (s + 2) := ⟨by linarith [hb.1], by linarith [hT.2, hb.2]⟩
  obtain ⟨K, G, hK, hG, hLim, hId⟩ := roughJump_glued_curlDiv_window_internal S hW.noiseConn
    hs hsT hT.2 hb hFlow hB hInt hq hqp' hKp hQ hSmooth hVal
  simpa only [hEnd] using roughJump_moments_of_window_internal S hW.noiseConn hs hsT hFlow hInt
    hB hq hqp' hKp hQ ht hK hG.aestronglyMeasurable hLim (fun sample => u sample b) hId

/-- Internal (#100; C7). Gluing a source-derivative Gaussian to an outgoing heat
majorant retains the summed-lag power in the spatial `L^(4/3)` norm. -/
theorem roughJump_sourceGaussian_glue_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) :
    ∃ C > (0 : ℝ), ∀ {a b G H : ℝ}, 0 < a → 0 < b → 0 ≤ G → 0 ≤ H →
      a / (2 * c) + b ≤ 2 → ∀ (x : Torus2)
      {P : Torus2 → Torus2 → E →L[ℝ] E} {Q : Torus2 → E →L[ℝ] E},
      (∀ y w, ‖P y w‖ ≤ G * a⁻¹ * Real.exp (-(c * ‖w - y‖ ^ 2 / a))) →
      (∀ w, ‖Q w‖ ≤ H * torusHeatKernel b (x - w)) →
      (∫ y, ‖∫ w, (Q w).comp (P y w)‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤
        C * H * G * (a + b) ^ (-1 / 4 : ℝ) := by
  let k := (2 * c)⁻¹
  let m := min k 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hm : 0 < m := lt_min hk zero_lt_one
  obtain ⟨D, hD, hHeat⟩ := exists_torusHeatKernel_sub_integral_rpow_le
  refine ⟨4 * Real.pi * k * (D / m) ^ (1 / 4 : ℝ), by positivity, ?_⟩
  intro a b G H ha hb hG hH hSmall x P Q hP hQ
  let d := k * a + b
  let B := H * (4 * Real.pi * k * G)
  have hka : 0 < k * a := mul_pos hk ha
  have hd : 0 < d := add_pos hka hb
  have hd₂ : d ≤ 2 := by simpa [d, k, div_eq_mul_inv, mul_comm] using hSmall
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hP' (y w : Torus2) : ‖P y w‖ ≤ (4 * Real.pi * k * G) *
      torusHeatKernel (k * a) (w - y) := by
    refine (hP y w).trans ?_
    have he : -(‖w - y‖ ^ 2) / (2 * (k * a)) = -(c * ‖w - y‖ ^ 2 / a) := by
      dsimp [k]
      field_simp
    have hScale : (4 * Real.pi * k * G) * (4 * Real.pi * (k * a))⁻¹ = G * a⁻¹ := by
      field_simp [ne_of_gt hk, ne_of_gt ha, ne_of_gt Real.pi_pos]
    rw [← hScale, ← he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (gaussian_le_torusHeatKernel hka _) (by positivity)
  have hbound (y : Torus2) : ‖∫ w, (Q w).comp (P y w)‖ ≤
      B * torusHeatKernel d (x - y) :=
    norm_integral_kernel_comp_le_torusHeatKernel_add hka hb (hP' y) hQ
  have hCont : Continuous (fun y => (B * torusHeatKernel d (x - y)) ^ (4 / 3 : ℝ)) := by
    apply (continuous_const.mul ((continuous_torusHeatKernel hd).comp
      (continuous_const.sub continuous_id))).rpow_const
    exact fun _ => Or.inr (by norm_num)
  have hInt := hCont.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hPow (y : Torus2) : ‖∫ w, (Q w).comp (P y w)‖ ^ (4 / 3 : ℝ) ≤
      (B * torusHeatKernel d (x - y)) ^ (4 / 3 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) (hbound y) (by norm_num)
  have hMono := integral_mono_of_nonneg
    (Eventually.of_forall fun y => Real.rpow_nonneg
      (norm_nonneg (∫ w, (Q w).comp (P y w))) (4 / 3 : ℝ)) hInt
    (Eventually.of_forall hPow)
  have hLag : m * (a + b) ≤ d := by
    dsimp [d]
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right k 1) hb.le)
  have hRoot : (D / d) ^ (1 / 4 : ℝ) ≤ (D / m) ^ (1 / 4 : ℝ) *
      (a + b) ^ (-1 / 4 : ℝ) := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg (add_pos ha hb).le, ← div_eq_mul_inv,
      ← Real.div_rpow (by positivity) (add_pos ha hb).le, div_div]
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hD.le (by positivity) hLag) (by norm_num)
  calc
    _ ≤ (∫ y, (B * torusHeatKernel d (x - y)) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
        hMono (by norm_num)
    _ = B * (∫ y, torusHeatKernel d (x - y) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
      simp_rw [Real.mul_rpow hB (torusHeatKernel_pos hd _).le]
      rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hB _)
        (integral_nonneg fun _ => Real.rpow_nonneg (torusHeatKernel_pos hd _).le _),
        ← Real.rpow_mul hB]
      norm_num
    _ ≤ B * (D / d) ^ (1 / 4 : ℝ) := by
      have h := (hHeat d hd hd₂ x).2 (4 / 3) (by norm_num)
      norm_num at h
      exact mul_le_mul_of_nonneg_left h hB
    _ ≤ _ := (mul_le_mul_of_nonneg_left hRoot hB).trans (by dsimp [B]; ring_nf; rfl)

/-- Internal (#100; C7). The first covariant source derivative of the unshifted incoming
scalar kernel retains its Gaussian lag gain after composition with the outgoing slice. -/
theorem roughJump_glued_scalar_sourceDerivative_internal (S : YMHSetting n 𝔤 V)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {T r b : ℝ} {B : ℝ → Torus2 → Conn} {p : Kernel E},
      IsYMFlowOn S (Ioc 0 T) B → IsCovHeatKernel act T B p →
      0 < r → r < T → T ≤ ε → 0 < b → b ≤ ε →
      curvNorm S B (fun v => curvature S (B v)) 0 T 1 ≠ ⊤ →
      ∀ (i : Fin 2) (x : Torus2) {Q : Torus2 → E →L[ℝ] E},
      (∀ w, ‖Q w‖ ≤ torusHeatKernel b (x - w)) →
      let J := fun y w => Proofs.mixedKernelRow act B p T [] [i] 0 r y T w
      let N := (curvNorm S B (fun v => curvature S (B v)) 0 T 1).toReal
      (∫ y, ‖∫ w, (Q w).comp (J y w)‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤
        C * (1 + N) * min r (T - r) ^ (-1 / 2 : ℝ) * (T + b - r) ^ (-1 / 4 : ℝ) := by
  obtain ⟨c, hc, h⟩ := Proofs.exists_isCovHeatKernel_sourceWord_gaussian_noGronwall S act hLie hSkew
  obtain ⟨D, hD, hDeriv⟩ := h 1
  obtain ⟨A, hA, hGlue⟩ := roughJump_sourceGaussian_glue_internal (E := E) hc
  refine ⟨min 1 (2 * c), lt_min zero_lt_one (by positivity), A * D, mul_pos hA hD, ?_⟩
  intro T r b B p hB hp hr hrT hT hb hbε hN i x Q hQ J N
  let a := T - r
  let G := D * (1 + N) * min r a ^ (-1 / 2 : ℝ)
  have ha := sub_pos.mpr hrT
  have haε : a ≤ min 1 (2 * c) := (sub_le_self T hr.le).trans hT
  have ha₁ := haε.trans (min_le_left _ _)
  have ha₂ : a / (2 * c) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by
    simpa only [one_mul] using haε.trans (min_le_right _ _))
  have hN' : 1 + curvNorm S B (fun v => curvature S (B v)) 0 T 1 =
      ENNReal.ofReal (1 + N) := by
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hN]
  have hP (y w : Torus2) : ‖J y w‖ ≤
      G * a⁻¹ * Real.exp (-(c * ‖w - y‖ ^ 2 / a)) := by
    have hEst := hDeriv hB hp hr hrT le_rfl ha₁ [i] rfl y w
    rw [pow_one, hN', ← ofReal_norm, ← ENNReal.ofReal_mul hD.le,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
      dist_eq_norm] at hEst
    have hPow : (-(↑(1 : ℕ) : ℝ) / 2) = -1 / 2 := by norm_num
    rw [hPow] at hEst
    simpa only [J, G, a, mul_assoc] using hEst
  have hN₀ : 0 ≤ N := ENNReal.toReal_nonneg
  have hEstimate := hGlue ha hb (show 0 ≤ G by dsimp [G]; positivity) (zero_le_one (α := ℝ))
    (by linarith [ha₂, hbε.trans (min_le_left (1 : ℝ) (2 * c))]) x hP
    (fun w => by simpa only [one_mul] using hQ w)
  convert hEstimate using 1
  rw [show T + b - r = a + b by dsimp [a]; ring]
  dsimp [G]
  ring

/-- Internal (#100; C7). The deterministic kernel estimate required by the forecast
moment identity. -/
@[expose] def roughJump_gluedCurlSquare_internal (S : YMHSetting n 𝔤 V)
    (ϰ a γ₀ Krough : ℝ) : Prop :=
  let κ := kappaOf ϰ
  let α := deltaLossOf ϰ
  0 < ϰ → κ < 1 / 8 → 0 < a → 4 * a + α / 4 < (1 - κ) / 2 → 0 < Krough →
  ∀ᶠ C₀ : ℝ in atTop,
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ ε ∈ Ioc 0 ε₀, ∀ δcap > (0 : ℝ),
      ∀ (T t s : ℝ) (z : Split 𝔤 V) (L Lnext : ℕ) (d : Prepared S)
        (A : Torus2 → Conn) (Hnext : Torus2 → V) (Bext Bp : ℝ → Torus2 → Conn),
      T ∈ Ioc 0 (1 / 128) → t ∈ Ioc 0 (1 / 128) → s ∈ Icc 0 (T / 2) →
      T ≤ (capOf S ε δcap (rOf ϰ) γ₀ z.Aplus z.Hplus L : ℝ) →
      t ≤ (capOf S ε δcap (rOf ϰ) γ₀ A Hnext Lnext : ℝ) →
      IsLAdmissible S ϰ a ε δcap γ₀ L z →
      IsCapPreparation S C₀ ϰ (Real.toNNReal T) z d Bext →
      HasIterationWitness S C₀ ϰ a Krough T z d →
      IsSmoothYMFlowFrom S A Bp →
      ∀ (qp : ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn),
      IsCovHeatKernelCurv S S.bracket (s + 2 - T) Bp qp →
      ∀ (Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn),
      (∀ b ∈ Ioc T (s + 2), ∀ x y,
        Tendsto (fun r => qp r y (b - T) x) (𝓝[>] 0) (𝓝 (Kp b x y))) →
      let Q r y x := ∫ w, (Kp (T + t) x w).comp (d.q r y T w)
      let drop := fun (B : ℝ → Torus2 → Conn) (h : ℝ) =>
        ∫ r in (0 : ℝ)..h, ∫ y, ‖covDivCurvature S (B r) y‖ ^ 2
      let jump := ⨆ y, ‖A y - d.B T y‖
      (∫ x, ∫ ζ in Prod.fst ⁻¹' Ioo s T, ∑ i,
        ‖covariantCurl S (Bp t) (fun x' => Q ζ.1 ζ.2 x' (stdOrthonormalBasis ℝ Conn i)) x‖ ^ 2) ≤
        C * (t⁻¹ + T ^ (-2 * α + 4 / 3) * t ^ (-1 / 3 : ℝ) * drop d.Bplus T +
          T ^ (-2 * α + 1 / 2) * t ^ (-2 * α + 1 / 2) * drop Bp t +
          T ^ (-2 * α + 1 - κ) * t ^ (-1 + κ) * jump ^ 2 +
          T ^ (-2 * α + 1 / 4) * t ^ (-3 / 8 - 2 * κ) * (T + t) ^ (1 / 8 : ℝ) *
            ((L : ℝ) ^ (2 * a) * T ^ (-α) + (L : ℝ) ^ (4 * a)))

/-- Internal (#100; C7). Reduction of the forecast square bound to the deterministic
glued curl-kernel estimate. -/
theorem roughJumpForecastSquare_of_gluedCurlSquare_internal (S : YMHSetting n 𝔤 V)
    {ϰ a γ₀ Krough : ℝ} (hSquare : roughJump_gluedCurlSquare_internal S ϰ a γ₀ Krough) :
    roughJumpForecastSquare_internal S ϰ a γ₀ Krough := by
  intro hϰ hκ ha hGap hR
  have hκ₀ : 0 < kappaOf ϰ := by unfold kappaOf; positivity
  have hκ₁ : kappaOf ϰ < 1 := hκ.trans (by norm_num)
  filter_upwards [hSquare hϰ hκ ha hGap hR] with C₀ ⟨ε₀, hε₀, C, hC, hBound⟩
  refine ⟨ε₀, hε₀, 2 * C, by positivity, ?_⟩
  intro ε hε δcap hδ Ω mΩ P pProb 𝓕 W hW χ hχ ρ hρ T t s z L Lnext d A Hnext Bext Bp
    hT ht hs hcap₀ hcap₁ hAd hPrep hWitness hBp U u hU
  have hsT : s < T := hs.2.trans_lt (half_lt_self hT.1)
  have hFlow := hBp.1.mono (show Icc 0 (s + 2 - T) ⊆ Ici 0 from fun _ h => h.1)
  obtain ⟨qp, hqp⟩ := (Proofs.exists_isCovHeatKernelCurv_and_unique_on_of_smooth_skewAction
    S S.bracket S.inner_bracket_left (hFlow.1.mono (prod_mono_left Ioc_subset_Icc_self))).1
  classical
  have hSlice (b : ℝ) (hb : b ∈ Ioc T (s + 2)) (x : Torus2) :
      ∃ K : Torus2 → Conn →L[ℝ] Conn,
        ∀ y, Tendsto (fun r => qp r y (b - T) x) (𝓝[>] 0) (𝓝 (K y)) := by
    obtain ⟨K, _, hK⟩ := exists_tendsto_isCovHeatKernelCurv_sourceSlice S hFlow hqp
      (sub_pos.mpr hb.1) (sub_le_sub_right hb.2 T) x
    exact ⟨K, hK⟩
  let Kp b x y := if hb : b ∈ Ioc T (s + 2) then (hSlice b hb x).choose y else 0
  have hKp (b : ℝ) (hb : b ∈ Ioc T (s + 2)) (x y : Torus2) :
      Tendsto (fun r => qp r y (b - T) x) (𝓝[>] 0) (𝓝 (Kp b x y)) := by
    simpa only [Kp, dite_eq_left hb] using (hSlice b hb x).choose_spec y
  have hEq := roughJump_forecast_moment_eq_glued_internal S hW hκ₀ hκ₁ hT ht hs.1 hsT
    hPrep.1 hBp hqp hKp hχ hρ U u hU
  have hEst := hBound ε hε δcap hδ T t s z L Lnext d A Hnext Bext Bp hT ht hs
    hcap₀ hcap₁ hAd hPrep hWitness hBp qp hqp Kp hKp
  refine ⟨hEq.1, hEq.2.1, hEq.2.2.trans_le ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hEst (by norm_num)

/-- Internal (#100; C7). The jump and both smooth dissipation budgets at the forecast cap. -/
theorem ordinaryForecastDeterministicBounds_internal_thm (S : YMHSetting n 𝔤 V) :
    ordinaryForecastDeterministicBounds_internal S := by
  have hJump := ordinaryForecast_connectionJump_internal_thm S
  unfold ordinaryForecast_connectionJump_internal at hJump
  unfold ordinaryForecastDeterministicBounds_internal
  filter_upwards [hJump] with C₀ hJump
  filter_upwards [hJump] with γ₀ hJump
  filter_upwards [hJump] with a hJump
  filter_upwards [hJump, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ϰ hJump hϰ
  let α := deltaLossOf ϰ
  have hα : 0 < α := pow_pos (show 0 < ϰ from hϰ) _
  intro Krough hKrough
  obtain ⟨ε₀, hε₀, C, hC, hBound⟩ := hJump Krough hKrough
  let C' := max C (2 * (2 * α))⁻¹
  have hC' : 0 < C' := hC.trans_le (le_max_left _ _)
  refine ⟨min ε₀ 1, lt_min hε₀ zero_lt_one, C', hC', ?_⟩
  intro ε hε δcap hδcap γ₁ _hγ₁ T t z L d Bext Bp κ α' r A Hnext
    hT ht hCap hForecast hAdm hPrep hW hSplit hBp drop
  have hε' : ε ∈ Ioc 0 ε₀ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hε₁ : ε ∈ Icc 0 1 := ⟨hε.1.le, hε.2.trans (min_le_right _ _)⟩
  have hJumpSq := hBound ε hε' δcap hδcap T z L d Bext hT hCap hAdm hPrep hW hSplit
  obtain ⟨_, _, _, _, hBs, _⟩ := hPrep.1
  have hOut : t ≤ (capOf S ε δcap r γ₀ A Hnext (forecastIndex S ϰ γ₁ A Hnext) : ℝ) :=
    hForecast.le
  have hη : 0 < 2 * α := mul_pos (by norm_num) hα
  have hIn := roughJump_smooth_dissipation_internal S hBs hε₁ hT.1 hη hCap
  have hOut := roughJump_smooth_dissipation_internal S hBp hε₁ ht.1 hη hOut
  refine ⟨hJumpSq.trans ?_, hIn.trans ?_, hOut.trans ?_⟩
  · have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hT.1.le _))
    exact add_nonneg (Real.rpow_nonneg hT.1.le _)
      (mul_nonneg (Real.rpow_nonneg hT.1.le _) (Real.rpow_nonneg hL _))
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT.1.le _)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.1.le _)

end YangMillsGlobal

end
