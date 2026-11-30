/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts

import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Frozen.Initial.ExistsUniqueSmoothYMFlowFrom
import YangMillsGlobal.Frozen.Section5.DeterministicSystemUniqueness
import YangMillsGlobal.Frozen.Section5.RestartHeatComparison
import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.OrdinaryCloseAndSelectThree
import YangMillsGlobal.Global.OrdinaryIterationTerms
import YangMillsGlobal.Global.OrdinaryLifetimeAtThree
import YangMillsGlobal.Global.OrdinaryRestartContinuation
import YangMillsGlobal.Heat.CurvatureMidpointRestart
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Shortened endpoint moments for the modified iteration -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

open Proofs

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
  {χ ρ : ℝ → ℝ} {b₀ : RestartState S ϰ a ε δ γ₀}

private theorem shortened_linear_eq {T : ℝ} {d : Prepared S} {w : ℝ → TestDual Noise}
    {U U' : ℝ → TestDual Conn} {Z Z' : ℝ → TestDual V}
    (hκ : 0 < kappaOf ϰ) (hκ₂ : kappaOf ϰ ≤ 2)
    (h : IsLinearLimit ϰ T χ ρ d.q d.p w U Z)
    (h' : IsLinearLimit ϰ T χ ρ d.q d.p w U' Z') (hT : 0 < T) :
    U T = U' T ∧ Z T = Z' T := by
  obtain ⟨_, _, _, _, A, H, hRep, hA, hH⟩ := h
  obtain ⟨_, _, _, _, A', H', hRep', hA', hH'⟩ := h'
  have ht : T ∈ Ioc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have ht' : T ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self ht
  have hu (j : ℕ) := ((hRep j).2.2.2.2 T ht).1.testDual_eq ((hRep' j).2.2.2.2 T ht).1
  have hz (j : ℕ) := ((hRep j).2.2.2.2 T ht).2.testDual_eq ((hRep' j).2.2.2.2 T ht).2
  constructor <;> apply LinearMap.ext <;> intro φ
  · exact tendsto_nhds_unique (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht' hA φ)
      ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht' hA' φ).congr
        fun j => congrArg (fun f => f φ) (hu j).symm)
  · exact tendsto_nhds_unique (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht' hH φ)
      ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht' hH' φ).congr
        fun j => congrArg (fun f => f φ) (hz j).symm)

private theorem shortened_endpoint_eq {W : Ω → ℝ → TestDual Noise} (m : ℕ) {x : Ω}
    (h : RunStepData D k χ ρ W R m x) (hx : x ∈ (R.whole D W (m + 1))ᶜ) :
    let i := R.runInput W m x
    let τ := R.τ D W (m + 1) x
    (R.state (m + 1) x).val.1 = (D.base.path i).state τ ∧
      endpointLinear D k i = (D.base.path i).U τ := by
  have hn : D.base.duration (R.runInput W m x) ≠
      stateCap S ϰ a ε δ γ₀ (R.runInput W m x).1 := hx
  obtain ⟨_, _, _, _, _, _, _, _, hNext, hSplit, _, _⟩ := h
  constructor
  · rw [hNext, hSplit]
    simp [modifiedSplitAt, hn, ModifiedRun.τ]
  · simp [endpointLinear, hn, ModifiedRun.τ, ModifiedRun.τNN]

private theorem shortened_measurable {W : Ω → ℝ → TestDual Noise} (hW : IsCylindricalWiener 𝓕 P W)
    {C₀ Krough : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData D k χ ρ C₀ Krough E)
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hδ : 0 < δ) (p : ℝ) (m : ℕ) :
    AEMeasurable ((R.whole D W (m + 1))ᶜ.indicator (endpointNormPowerSum D k R W p m)) P := by
  classical
  obtain ⟨_, _, _, _, hCausal, hPath, _, _, _⟩ := hOrd
  obtain ⟨_, _, _, _, hDer⟩ := measurable_adjacentSlabInputs_internal hW (R.stop m)
    (hRun.2.2.2.1 m).1 hCausal hPath
  let A := (R.whole D W (m + 1))ᶜ
  let s (x : Ω) := (R.state (m + 1) x).val.1
  let U (x : Ω) := (D.base.path (R.runInput W m x)).U (R.τ D W (m + 1) x)
  let Z (x : Ω) := (D.base.path (R.runInput W m x)).Z (R.τ D W (m + 1) x)
  have hGood : ∀ᵐ x ∂P, U x ∈ negHolderSpace (-kappaOf ϰ) ∧ Z x ∈ negHolderSpace (-kappaOf ϰ) :=
    (hRun.2.2.2.2 m).mono fun x hx => by
      obtain ⟨_, _, _, _, hClosed, _⟩ := hx
      obtain ⟨_, _, _, _, _, _, hl, _⟩ := hClosed
      have ht : R.τ D W (m + 1) x ∈ Icc 0 (R.τ D W (m + 1) x) :=
        ⟨NNReal.coe_nonneg _, le_rfl⟩
      exact ⟨hl.1.1 _ ht, hl.2.2.1.1 _ ht⟩
  borelize Conn V
  have hBm : Measurable (R.state (m + 1)) :=
    ((hRun.2.2.2.1 (m + 1)).1).mono (R.G.le _) le_rfl
  let e (b : RestartState S ϰ a ε δ γ₀) :=
    (b.val.2, b.val.1.Aplus, b.val.1.Hplus,
      (fun φ : testFunctions => b.val.1.Aminus φ), (fun φ : testFunctions => b.val.1.Hminus φ))
  have he : Measurable e := comap_measurable e
  have hAm (y : Torus2) : Measurable (fun x => (s x).Aplus y) :=
    (measurable_pi_apply y).comp (he.snd.fst.comp hBm)
  obtain ⟨B, hBae, hB, hBe⟩ := hGood.exists_measurable_mem
  let z (x : B) : Split 𝔤 V := { s x.1 with Aminus := U x.1, Hminus := Z x.1 }
  obtain ⟨hA, hH⟩ := measurable_ordinaryEndpointRoughNorms_of_little_internal S (γ₀ := γ₀) hκ hκ'
    hε hε₁ hδ z (fun x => (R.state (m + 1) x.1).property.2.1)
    (fun y => (hAm y).comp measurable_subtype_coe) (fun x => (hBe x x.2).1)
    (fun x => (hBe x x.2).2) (fun φ => (hDer φ).1.comp measurable_subtype_coe)
    (fun φ => (hDer φ).2.comp measurable_subtype_coe)
  let f (x : B) := ordinaryEndpointConnectionNorm_internal S ϰ ε δ γ₀ (z x) ^ p +
    ordinaryEndpointHiggsNorm_internal S ϰ ε δ γ₀ (z x) ^ p
  have hf : Measurable f := by
    dsimp only [f]
    fun_prop
  have hτ : Measurable (R.τNN D W (m + 1)) :=
    ((hRun.2.2.2.1 m).2.2.2.1).mono (R.G.le _) le_rfl
  have hT : Measurable (R.TNN (m + 1)) := ((hRun.2.2.2.1 m).2.1).mono (R.G.le _) le_rfl
  have hAset : MeasurableSet A := (measurableSet_eq_fun hτ hT).compl
  obtain ⟨F, hF, hFe⟩ :=
    (MeasurableEmbedding.subtype_coe hB).exists_measurable_extend hf (fun _ => ⟨0⟩)
  refine (hF.indicator hAset).aemeasurable.congr ?_
  filter_upwards [hBae, hRun.2.2.2.2 m] with x hx hStep
  change A.indicator F x = A.indicator (endpointNormPowerSum D k R W p m) x
  by_cases hs : x ∈ A
  · have he := (shortened_endpoint_eq m hStep hs).2
    simp only [indicator_of_mem hs, show F x = f ⟨x, hx⟩ from congrFun hFe ⟨x, hx⟩]
    simp [f, z, ordinaryEndpointConnectionNorm_internal, ordinaryEndpointHiggsNorm_internal,
      endpointNormPowerSum, s, U, Z, he]
  · simp only [indicator_of_notMem hs]

private theorem shortened_inverse_moments {W : Ω → ℝ → TestDual Noise}
    [IsProbabilityMeasure P] {c q : ℝ}
    (m : ℕ) (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    (hCap : ∀ x, R.T (m + 1) x ≤ 1)
    (hLife : LifetimeAtConclusion χ ρ c P W (R.t m) (R.stop m) (R.state m)
      (D.base.plan ∘ R.state m) (D.base.continuation ∘ R.state m))
    {C : ℝ} (hMoment : ∀ (G : Set.Iic mΩ) (τ T : Ω → ℝ),
      AEMeasurable τ P → Measurable[G.val, borel ℝ] T →
      (∀ᵐ x ∂P, 0 < τ x ∧ τ x ≤ T x ∧ T x ≤ 1) →
      (∀ u : ℝ, 0 < u → ∀ᵐ x ∂P, u ≤ T x →
        condLExp G.val P ({y | τ y < u}.indicator (1 : Ω → ℝ≥0∞)) x ≤
          ENNReal.ofReal (c⁻¹ * Real.exp (-c * u ^ (-lambda1Of ϰ)))) →
      (∀ᵐ x ∂P, condMoment P G.val q (fun y => τ y ^ (-(1 : ℝ))) x ≤
        ENNReal.ofReal (T x ^ (-q) + C)) ∧
      (∀ᵐ x ∂P, condMoment P G.val q
        ({y | τ y < T y}.indicator (fun y => τ y ^ (-(1 : ℝ)))) x ≤ ENNReal.ofReal C))
    (hq : 0 < q) :
    condLExp (R.G m) P ((R.whole D W (m + 1))ᶜ.indicator
      (fun x => ENNReal.ofReal (R.τ D W (m + 1) x ^ (-q)))) ≤ᵐ[P] fun _ => ENNReal.ofReal C := by
  let T := R.T (m + 1)
  let τ := R.τ D W (m + 1)
  let τ₀ (x : Ω) := ordinaryLifetime S ϰ (stateCap S ϰ a ε δ γ₀ (R.state m x))
    χ ρ (D.base.plan (R.state m x))
    (D.base.continuation (R.state m x)) (shiftNoise W (R.t m) x)
  have hTm : Measurable[R.G m, borel ℝ] T := (hRun.2.2.2.1 m).2.1.coe_nnreal_real
  have hτm : Measurable[mΩ] (R.τNN D W (m + 1)) :=
    ((hRun.2.2.2.1 m).2.2.2.1).mono (R.G.le _) le_rfl
  have hτeq : R.τNN D W (m + 1) =ᵐ[P] τ₀ :=
    (hRun.2.2.2.2 m).mono fun _ hx => hx.2.2.1
  have hpos : ∀ᵐ x ∂P, 0 < τ x ∧ τ x ≤ T x ∧ T x ≤ 1 :=
    (hRun.2.2.2.2 m).mono fun x hx => ⟨NNReal.coe_pos.mpr hx.1, hx.2.1, hCap x⟩
  have hTail (u : ℝ) (hu : 0 < u) : ∀ᵐ x ∂P,
      u ≤ T x → condLExp (R.G m) P ({y | τ y < u}.indicator (1 : Ω → ℝ≥0∞)) x ≤
        ENNReal.ofReal (c⁻¹ * Real.exp (-c * u ^ (-lambda1Of ϰ))) := by
    -- C3 accepts this threshold everywhere. It reads the desired level on the incoming event.
    let K (x : Ω) := max (T x)⁻¹ u⁻¹
    have hK : Measurable[R.G m, borel ℝ] K := hTm.inv.max measurable_const
    have hh := hLife.2.2.2.2 K hK (ae_of_all _ fun x => le_max_left _ _)
    let A : Set Ω := {x | u ≤ T x}
    let I : Ω → ℝ≥0∞ := {y | τ y < u}.indicator 1
    let J : Ω → ℝ≥0∞ := {y | τ₀ y < Real.toNNReal (K y)⁻¹}.indicator 1
    have hA : MeasurableSet[R.G m] A := measurableSet_le measurable_const hTm
    have hIJ : A.indicator I =ᵐ[P] A.indicator J := by
      filter_upwards [hτeq] with x hx
      by_cases ha : x ∈ A
      · have hKu : K x = u⁻¹ := max_eq_right ((inv_le_inv₀ (hu.trans_le ha) hu).2 ha)
        rw [indicator_of_mem ha, indicator_of_mem ha]
        simp only [I, J, indicator_apply, mem_ofPred_eq, ← hx, hKu, inv_inv,
          ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu.le, τ, ModifiedRun.τ]
      · simp only [indicator_of_notMem ha]
    have hI : AEMeasurable I P := (measurable_const.indicator
      (measurableSet_lt hτm.coe_nnreal_real measurable_const)).aemeasurable
    have hJ : AEMeasurable J P := by
      have hThreshold := continuous_real_toNNReal.measurable.comp (hK.mono (R.G.le m) le_rfl).inv
      refine ((measurable_const (a := (1 : ℝ≥0∞))).indicator
        (measurableSet_lt hτm hThreshold)).aemeasurable.congr ?_
      filter_upwards [hτeq] with x hx
      simp only [J, indicator_apply, mem_ofPred_eq, hx, Function.comp_apply,
        Pi.inv_apply, Pi.one_apply]
    have hPull (F : Ω → ℝ≥0∞) (hF : AEMeasurable F P) :
        condLExp (R.G m) P (A.indicator F) =ᵐ[P] A.indicator (condLExp (R.G m) P F) := by
      have he (f : Ω → ℝ≥0∞) : (fun x => A.indicator 1 x * f x) = A.indicator f := by
        funext x
        by_cases hs : x ∈ A <;> simp [hs]
      have hOne : Measurable[R.G m] (1 : Ω → ℝ≥0∞) := measurable_const
      simpa only [he] using condLExp_mul_of_measurable_left (R.G.le m) (hOne.indicator hA) hF
    have hPullI := hPull I hI
    have hPullJ := hPull J hJ
    have hCond := hPullI.symm.trans ((condLExp_congr_ae (mΩ := R.G m) hIJ).trans hPullJ)
    filter_upwards [hh, hCond] with x hx he hux
    have ha : x ∈ A := hux
    have hKu : K x = u⁻¹ := max_eq_right ((inv_le_inv₀ (hu.trans_le hux) hu).2 hux)
    rw [indicator_of_mem ha, indicator_of_mem ha] at he
    change condLExp (R.G m) P I x ≤ _
    rw [he]
    change condLExp (R.G m) P J x ≤ ENNReal.ofReal (c⁻¹ * Real.exp (-c * K x ^ lambda1Of ϰ)) at hx
    simpa only [hKu, Real.inv_rpow hu.le, Real.rpow_neg hu.le] using hx
  have hs := (hMoment ⟨R.G m, R.G.le m⟩ τ T hτm.coe_nnreal_real.aemeasurable
    hTm hpos hTail).2
  refine (condLExp_congr_ae (mΩ := R.G m) ?_).le.trans hs
  filter_upwards [hpos] with x hx
  change (R.whole D W (m + 1))ᶜ.indicator (fun y => ENNReal.ofReal (τ y ^ (-q))) x =
    ENNReal.ofReal ({y | τ y < T y}.indicator (fun y => τ y ^ (-(1 : ℝ))) x) ^ q
  by_cases hlt : τ x < T x
  · have hshort : x ∈ (R.whole D W (m + 1))ᶜ :=
      fun he => hlt.ne (congrArg NNReal.toReal he)
    rw [indicator_of_mem hshort, indicator_of_mem (show x ∈ {y | τ y < T y} from hlt),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx.1.le _) hq.le,
      ← Real.rpow_mul hx.1.le, neg_one_mul]
  · have hfull : x ∈ R.whole D W (m + 1) :=
      NNReal.coe_injective (le_antisymm hx.2.1 (le_of_not_gt hlt))
    rw [indicator_of_notMem (not_not_intro hfull), indicator_of_notMem hlt,
      ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq]

private theorem shortened_sup_curvature_le (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B Bs : ℝ → Torus2 → Conn} {E : ℝ → ℝ≥0∞} {t : ℝ} (ht : t ∈ Ioc 0 T)
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (h : eLpNorm (fun x => curvature S (B t) x 0 1) ⊤ volume ≤
      eLpNorm (fun x => curvature S (Bs t) x 0 1) ⊤ volume + E t) :
    (⨆ x, ENNReal.ofReal (twoFormNorm (curvature S (B t) x))) ≤
      (⨆ x, ENNReal.ofReal (twoFormNorm (curvature S (Bs t) x))) + E t := by
  let f (x : Torus2) := curvature S (B t) x 0 1
  have hf : Continuous f := continuous_curvature_zero_one S
    ((contDiff_torusLift_slice hB.1 ht).of_le (by simp))
  have hf' := continuous_curvature_zero_one S
    ((contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self ht)).of_le (by simp))
  simp only [twoFormNorm_curvature_eq_norm, ofReal_norm]
  refine iSup_le fun x => ?_
  have hle : ‖f x‖ₑ ≤ eLpNorm f ⊤ volume := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    have hc : IsClosed {y | ‖f y‖ₑ ≤ eLpNormEssSup f volume} :=
      isClosed_le hf.enorm continuous_const
    have ha : {y | ‖f y‖ₑ ≤ eLpNormEssSup f volume} =ᵐ[(volume : Measure Torus2)] univ :=
      (ae_le_eLpNormEssSup (f := f) (μ := volume)).mono fun _ hy => propext (iff_true_intro hy)
    change x ∈ {y | ‖f y‖ₑ ≤ eLpNormEssSup f volume}
    rw [hc.ae_eq_univ_iff_eq.mp ha]
    exact mem_univ _
  refine hle.trans (h.trans (add_le_add ?_ le_rfl))
  rw [eLpNorm_exponent_top hf'.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_enorm_bound
    (ae_of_all _ fun y => le_iSup (fun x => ‖curvature S (Bs t) x 0 1‖ₑ) y)

private theorem shortened_curvZero_le_l1 (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 T) B) :
    curvNorm S B (fun t => curvature S (B t)) 0 T 0 ≤
      2 * twoFormL1LinfNorm (fun t => curvature S (B t)) 0 T := by
  let F (t : ℝ) := curvature S (B t)
  let f (t : ℝ) := ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (F t x))
  let X := twoFormL1LinfNorm F 0 T
  have he : X = ∫⁻ t in Ioc 0 T, f t := twoFormL1LinfNorm_eq_Ioc F 0 T
  have hc : curvNorm S B F 0 T 0 =
      (∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * f t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + X := by
    rw [curvNorm_eq_Ioc, Finset.sum_range_one, show covariantDerivativeWords 0 = [[]] from rfl, he]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero,
      zero_add, zero_div, weightedTwoFormSup, sub_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    rfl
  rw [hc, two_mul]
  change _ + X ≤ X + X
  by_cases hX : X = ⊤
  · simp [hX]
  refine add_le_add_left (?_ : _ ≤ X) _
  have hI : (∫⁻ t in Ioc 0 T, (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * f t) ^ (2 : ℝ)) ≤ X ^ 2 := by
    calc
      _ ≤ ∫⁻ t in Ioc 0 T, X * f t := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        have ht' := iSup_twoFormNorm_curvature_le_inv_mul_twoFormL1LinfNorm S ht.1
          (hB.mono (Ioc_subset_Ioc_right ht.2))
        have hft : ENNReal.ofReal t * f t ≤ X := by
          refine (mul_le_mul' le_rfl (ht'.trans (mul_le_mul' le_rfl
            (twoFormL1LinfNorm_mono (s₀ := 0) (s₁ := 0) (G := F) le_rfl ht.2)))).trans_eq ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul ht.1.le, mul_inv_cancel₀ ht.1.ne',
            ENNReal.ofReal_one, one_mul]
        have hSq : ENNReal.ofReal (t ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = ENNReal.ofReal t := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht.1.le _),
            ← Real.rpow_mul ht.1.le, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
          norm_num
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hSq,
          ENNReal.rpow_two, pow_two, ← mul_assoc]
        exact mul_le_mul' hft le_rfl
      _ = X ^ 2 := by rw [lintegral_const_mul' _ _ hX, ← he, pow_two]
  refine (ENNReal.rpow_le_rpow hI (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem shortened_curvature_l1 (S : YMHSetting n 𝔤 V)
    {κ T A : ℝ} (hκ : κ < 1 / 2) (hT : 0 < T) (hA : 0 ≤ A)
    {B Bs : ℝ → Torus2 → Conn} (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hF : ∀ t ∈ Ioc 0 T,
      (⨆ x, ENNReal.ofReal (twoFormNorm (curvature S (B t) x))) ≤
        (⨆ x, ENNReal.ofReal (twoFormNorm (curvature S (Bs t) x))) +
          ENNReal.ofReal (A * t ^ (-((1 + κ) / 2)))) :
    twoFormL1LinfNorm (fun t => curvature S (B t)) 0 T ≤
      twoFormL1LinfNorm (fun t => curvature S (Bs t)) 0 T +
        ENNReal.ofReal (4 * A * T ^ ((1 - κ) / 2)) := by
  let β := -((1 + κ) / 2)
  let X (t : ℝ) := ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (Bs t) x))
  have hFc : Continuous (fun q : Icc (0 : ℝ) T × Torus2 => curvature S (Bs q.1) q.2 0 1) :=
    continuous_torusLift_slab (f := fun t x => curvature S (Bs t) x 0 1)
      (Proofs.contDiffOn_curvature_torusLift S hT (m := (⊤ : ℕ∞))
        (B := Bs) (by simpa using hBs.1) 0 1).continuousOn
  have hW (x : Torus2) : ContinuousOn (fun t => twoFormNorm
      (twoFormDerivativeWord S Bs (fun t => curvature S (Bs t)) [] t x)) (Icc 0 T) := by
    simp only [twoFormNorm_twoFormDerivativeWord_curvature, covariantDerivativeWord]
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hFc.comp (continuous_id.prodMk continuous_const)).norm
  have hX : AEMeasurable X (volume.restrict (Ioc 0 T)) := by
    simpa only [X, weightedTwoFormSup, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul, sub_zero, twoFormNorm_twoFormDerivativeWord_curvature, covariantDerivativeWord,
      twoFormNorm_curvature_eq_norm] using
      (aemeasurable_weightedTwoFormSup_of_continuousOn (c := 0) (s₀ := 0) hW).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hβ : -1 < β := by dsimp [β]; linarith
  have hPos : 0 < β + 1 := by linarith
  have hi : IntegrableOn (fun t : ℝ => t ^ β) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hβ)
  have hn := ae_restrict_of_forall_mem (μ := volume) (α := ℝ) measurableSet_Ioc
    (s := Ioc 0 T) (p := fun t => 0 ≤ t ^ β) fun _ ht => Real.rpow_nonneg ht.1.le _
  have hErr : (∫⁻ t in Ioc 0 T, ENNReal.ofReal (A * t ^ β)) ≤
      ENNReal.ofReal (4 * A * T ^ ((1 - κ) / 2)) := by
    simp only [ENNReal.ofReal_mul hA]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le hT.le,
      integral_rpow (Or.inl hβ), Real.zero_rpow hPos.ne', sub_zero, ← ENNReal.ofReal_mul hA,
      show β + 1 = (1 - κ) / 2 by dsimp [β]; ring]
    apply ENNReal.ofReal_le_ofReal
    rw [show 4 * A * T ^ ((1 - κ) / 2) = (A * T ^ ((1 - κ) / 2)) * 4 by ring]
    simpa only [div_eq_mul_inv, mul_assoc] using
      mul_le_mul_of_nonneg_left (show ((1 - κ) / 2)⁻¹ ≤ 4 from
        (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith))
        (show 0 ≤ A * T ^ ((1 - κ) / 2) by positivity)
  rw [twoFormL1LinfNorm_eq_Ioc, twoFormL1LinfNorm_eq_Ioc]
  refine (setLIntegral_mono' measurableSet_Ioc hF).trans ?_
  rw [lintegral_add_left' hX]
  exact add_le_add_right hErr _

private theorem shortened_extended_loss (S : YMHSetting n 𝔤 V) {C₀ ϰ a Krough α : ℝ}
    (hC₀ : 0 ≤ C₀) (hκ : kappaOf ϰ < 1 / 2) (hK : 0 < Krough)
    (hb : 0 < (1 - kappaOf ϰ) / 2 - 2 * a) (hα : 0 < α) :
    ∃ ε₁ > (0 : ℝ), ∀ {ε δ γ₀ : ℝ} (b : RestartState S ϰ a ε δ γ₀) (d : Prepared S)
      (Bext : ℝ → Torus2 → Conn), ε ∈ Ioc 0 ε₁ →
      IsCapPreparation S C₀ ϰ (stateCap S ϰ a ε δ γ₀ b) b.val.1 d Bext →
      HasIterationWitness S C₀ ϰ a Krough (stateCap S ϰ a ε δ γ₀ b) b.val.1 d →
      let T : ℝ := stateCap S ϰ a ε δ γ₀ b
      gronwallPertLoss S C₀ (2 * T) Bext 100 ≤ ENNReal.ofReal (T ^ (-α)) := by
  obtain ⟨C, hC, hHigher⟩ := exists_curvNorm_curvature_le_factorial S 2
  obtain ⟨η, hη, hArith⟩ := exists_gronwall_arithmetic_le_rpow_neg C₀ 1 C (α / 50)
    hC₀ zero_le_one hC.le (by positivity)
  let e := (1 - kappaOf ϰ) / 2 - 2 * a
  let amplitude (s : ℝ) := 4 * (6 * Real.sqrt s + 8 * Krough * s ^ e / Real.log 2)
  have hAmplitude : ContinuousAt amplitude 0 := by
    dsimp only [amplitude]
    exact continuousAt_const.mul ((continuousAt_const.mul Real.continuous_sqrt.continuousAt).add
      ((continuousAt_const.mul (Real.continuousAt_rpow_const 0 e (.inr hb.le))).div_const _))
  have he₀ : (0 : ℝ) ^ e = 0 := Real.zero_rpow hb.ne'
  have hAmplitude₀ : amplitude 0 = 0 := by
    simp only [amplitude, he₀, Real.sqrt_zero, mul_zero, zero_div, add_zero]
  have hEventually : ∀ᶠ s : ℝ in 𝓝[>] 0, amplitude s < Real.sqrt η := by
    have h := hAmplitude.tendsto.eventually_lt_const
      (by rw [hAmplitude₀]; positivity : amplitude 0 < Real.sqrt η)
    exact h.filter_mono nhdsWithin_le_nhds
  obtain ⟨ε₁, hε₁, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEventually
  refine ⟨min (ε₁ / 2) (1 / 2), lt_min (half_pos hε₁) one_half_pos, ?_⟩
  intro ε δ γ₀ b d Bext hε hPrep hW T
  have hεhalf := hε.2.trans (min_le_right _ _)
  have hAmp : amplitude ε ≤ Real.sqrt η :=
    (he (show ε ∈ Ioo 0 ε₁ from ⟨hε.1,
      (hε.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε₁)⟩)).le
  obtain ⟨hPrepared, hEq, hExt, _⟩ := hPrep
  obtain ⟨U, L, hR, _⟩ := hW
  obtain ⟨_, _, _, _, hSmooth, _⟩ := hPrepared
  have hTε : T ≤ ε := ordinaryRestart_cap_le_epsilon_internal hε.1.le b
  have hT : 0 < T := by linarith only [hExt.1.1]
  have hTwo : 2 * T ≤ 1 := by linarith
  have hBs : IsYMFlowOn S (Icc 0 T) d.Bplus := hSmooth.1.mono Icc_subset_Ici_self
  have hB : IsYMFlowOn S (Ioc 0 T) Bext := hExt.1.2.1.mono (Ioc_subset_Ioc_right (by linarith))
  let A := 2 * Krough * T ^ (-2 * a)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hPoint (t : ℝ) (ht : t ∈ Ioc 0 T) := (hR.2.2.2.2.2.2.2.2.2.2.1 t ht ⊤ (Or.inr rfl)).1
  have hFb (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (⨆ x, ENNReal.ofReal (twoFormNorm (curvature S (Bext t) x))) ≤
        (⨆ x, ENNReal.ofReal (twoFormNorm (curvature S (d.Bplus t) x))) +
          ENNReal.ofReal (A * t ^ (-((1 + kappaOf ϰ) / 2))) := by
    refine shortened_sup_curvature_le S
      (E := fun t => ENNReal.ofReal (A * t ^ (-((1 + kappaOf ϰ) / 2))))
      ht hB hBs ?_
    rw [hEq ht]
    refine (hPoint t ht).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    have ht1 : t ≤ 1 := ht.2.trans ((hTε.trans hεhalf).trans (by norm_num))
    have hp : 1 ≤ t ^ (-(1 / 2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht1 (by norm_num)
    calc
      _ ≤ (Krough * T ^ (-2 * a) * t ^ (-(kappaOf ϰ / 2))) * (2 * t ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hp])
          (mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg hT.le _)) (Real.rpow_nonneg ht.1.le _))
      _ = _ := by
        dsimp only [A]
        rw [show Krough * T ^ (-2 * a) * t ^ (-(kappaOf ϰ / 2)) *
            (2 * t ^ (-(1 / 2 : ℝ))) = (2 * Krough * T ^ (-2 * a)) *
            (t ^ (-(kappaOf ϰ / 2)) * t ^ (-(1 / 2 : ℝ))) by ring,
          ← Real.rpow_add ht.1]
        congr 2
        ring
  have hMin : T ≤ (min (timeScale1 S ε δ (rOf ϰ) γ₀ b.val.1.Aplus b.val.1.Hplus)
      (timeScale2 S ε b.val.1.Aplus)).toReal := by
    dsimp only [T, stateCap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (AdmissibleRestart.min_timeScale_ne_top S ε δ (rOf ϰ) γ₀ _ _)
      (min_le_left _ _)
  have hSmooth0 := hSmooth.curvNorm_curvature_zero_le_of_le_min_timeScale S δ (rOf ϰ) γ₀
    hε.1 hεhalf hT hMin
  let F := fun t => curvature S (Bext t)
  let X := curvNorm S Bext F 0 (2 * T) 0
  let Y := curvNorm S Bext F 0 (2 * T) 2
  let x := Real.sqrt η * |Real.log T|
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hLog : Real.log 2 ≤ |Real.log T| := by
    have h := Real.log_le_log hT (hTε.trans hεhalf)
    rw [one_div, Real.log_inv] at h
    exact (neg_le_abs _).trans' (by linarith)
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hErrnon : 0 ≤ 8 * Krough * ε ^ e :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hε.1.le _)
  have hErr : 4 * A * T ^ ((1 - kappaOf ϰ) / 2) ≤
      (8 * Krough * ε ^ e / Real.log 2) * |Real.log T| := by
    calc
      _ = 8 * Krough * T ^ e := by
        dsimp only [A, e]
        rw [show 4 * (2 * Krough * T ^ (-2 * a)) * T ^ ((1 - kappaOf ϰ) / 2) =
          (8 * Krough) * (T ^ (-2 * a) * T ^ ((1 - kappaOf ϰ) / 2)) by ring,
          ← Real.rpow_add hT]
        congr 2
        ring
      _ ≤ 8 * Krough * ε ^ e :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hTε hb.le) (by positivity)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ hLog2).2 (mul_le_mul_of_nonneg_left hLog hErrnon)
  have hX : X ≤ ENNReal.ofReal x := by
    have hL := shortened_curvature_l1 S hκ hT hA hBs hFb
    have hn : 0 ≤ 6 * Real.sqrt ε * |Real.log T| := by positivity
    have hn' : 0 ≤ 8 * Krough * ε ^ e / Real.log 2 * |Real.log T| :=
      mul_nonneg (div_nonneg hErrnon hLog2.le) (abs_nonneg _)
    calc
      _ ≤ 2 * (2 * twoFormL1LinfNorm F 0 T) :=
        (curvNorm_curvature_zero_le_two_mul_of_restart_window S le_rfl hExt.1.2.1).trans
          (mul_le_mul' le_rfl (shortened_curvZero_le_l1 S hB))
      _ ≤ 2 * (2 * (ENNReal.ofReal (6 * Real.sqrt ε * |Real.log T|) +
          ENNReal.ofReal (8 * Krough * ε ^ e / Real.log 2 * |Real.log T|))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (hL.trans (add_le_add
          ((twoFormL1LinfNorm_le_curvNorm S d.Bplus _ 0 T 0).trans hSmooth0)
          (ENNReal.ofReal_le_ofReal hErr))))
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add hn hn', ← ENNReal.ofReal_ofNat (n := 2),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_assoc (2 : ℝ) 2, show (2 : ℝ) * 2 = 4 by norm_num]
        simpa only [amplitude, x, add_mul, mul_assoc]
          using mul_le_mul_of_nonneg_right hAmp (abs_nonneg (Real.log T))
  have hY : Y ≤ ENNReal.ofReal (C * (x + x ^ 6)) := by
    refine (hHigher (by positivity) hTwo hExt.1.2.1).trans ?_
    change ENNReal.ofReal C * (X + X ^ 6) ≤ ENNReal.ofReal (C * (x + x ^ 6))
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add hx (pow_nonneg hx _), ENNReal.ofReal_pow hx]
    exact mul_le_mul' le_rfl (add_le_add hX (pow_le_pow_left' hX 6))
  have hL1 := (twoFormL1LinfNorm_le_curvNorm S Bext F 0 (2 * T) 0).trans hX
  let G := gronwallFactor C₀ F 0 (2 * T)
  have hG : G ≤ ENNReal.ofReal (Real.exp (C₀ * x)) := by
    unfold G gronwallFactor
    rw [ennrealExpMul_of_ne_top C₀ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL1)]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal hx hL1) hC₀))
  have hYnon : 0 ≤ C * (x + x ^ 6) := by positivity
  have hG2 : G * (1 + Y) ^ 2 ≤ ENNReal.ofReal (T ^ (-(α / 50))) := by
    refine (mul_le_mul' hG (pow_le_pow_left' (add_le_add le_rfl hY) 2)).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hYnon,
      ← ENNReal.ofReal_pow (add_nonneg zero_le_one hYnon), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (hArith η T x (C * (x + x ^ 6)) hη.le le_rfl
      hT (hTε.trans (hεhalf.trans (by norm_num))) hx hYnon (by simp [x]) le_rfl)
  change G * (1 + Y) ^ (100 : ℕ) ≤ _
  -- The loss at order 100 uses the same curvature norm of order two.
  calc
    _ ≤ (G * (1 + Y) ^ (2 : ℕ)) ^ (50 : ℕ) := by
      rw [mul_pow, ← pow_mul]
      have hG₁ : G ≤ G ^ (50 : ℕ) := by
        simpa only [pow_one] using (pow_le_pow_right₀
          (one_le_gronwallFactor hC₀ F 0 (2 * T)) (show 1 ≤ (50 : ℕ) by decide))
      exact mul_le_mul' hG₁ le_rfl
    _ ≤ _ := (pow_le_pow_left' hG2 50).trans_eq (by
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hT.le _), ← Real.rpow_natCast,
        ← Real.rpow_mul hT.le]
      norm_num)

private theorem shortened_deterministic_background (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn} (hB : IsInitialClassFlow S κ T A₀ B) :
    IsDeterministicBackground S κ T A₀ B := by
  obtain ⟨hFlow, ⟨M, hM⟩, N, hN⟩ := hB
  refine ⟨hFlow, ?_, ?_⟩
  · refine (iSup₂_le fun t ht => iSup_le fun x => ?_).trans_lt (ENNReal.ofReal_lt_top (r := M))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [twoFormNorm_curvature_eq_norm] using hM t ht x)
  · apply ENNReal.sum_lt_top.mpr
    intro i _
    refine (iSup₂_le fun t ht => iSup_le fun x => ?_).trans_lt (ENNReal.ofReal_lt_top (r := N))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
      show 1 + κ / 2 = (2 + κ) / 2 by ring]
    apply ENNReal.ofReal_le_ofReal
    have h := hN t ht x
    rw [norm_covDivCurvature_eq_norm_covariantGradient_curvature01] at h
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le
      (covariantGradient S.bracket (B t) (fun y => curvature S (B t) y 0 1) x) i)
      (Real.rpow_nonneg ht.1.le _)).trans h

private theorem shortened_system_congr (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B B' C : ℝ → Torus2 → Conn} {H : ℝ → Torus2 → V} {H₀ : TestDual V}
    (he : EqOn B' B (Ioc 0 T)) (h : IsDeterministicSystemSol S T B C H H₀) :
    IsDeterministicSystemSol S T B' C H H₀ := by
  refine ⟨h.1, ⟨h.2.1.1, ?_⟩, ⟨h.2.2.1.1, ?_⟩, h.2.2.2⟩
  · intro t ht x
    dsimp only
    rw [he (interior_subset ht)]
    exact h.2.1.2 t ht x
  · intro t ht x
    dsimp only
    rw [he (interior_subset ht)]
    exact h.2.2.1.2 t ht x

omit [FiniteDimensional ℝ 𝔤] in
private theorem shortened_continuity_norm_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {T a : ℝ} {B B' : ℝ → Torus2 → Conn} (hB : EqOn B' B (Ioc 0 T))
    (u : ℝ → Torus2 → E) :
    deterministicContinuityNorm act B' T a u = deterministicContinuityNorm act B T a u := by
  unfold deterministicContinuityNorm weightedDerivativeMixedNorm weightedWordMixedNorm
  refine iSup_congr fun j => congrArg List.sum (List.map_congr_left fun w _ => ?_)
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [hB hs]

private theorem shortened_higgs_norm_congr (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B B' : ℝ → Torus2 → Conn} (h : EqOn B B' (Ioc 0 T)) (u : TestDual V) :
    covHolderNorm (higgsAct S) κ (-κ) T B u = covHolderNorm (higgsAct S) κ (-κ) T B' u := by
  have hle (A₁ A₂ : ℝ → Torus2 → Conn) (he : EqOn A₁ A₂ (Ioc 0 T)) :
      covHolderNorm (higgsAct S) κ (-κ) T A₂ u ≤ covHolderNorm (higgsAct S) κ (-κ) T A₁ u := by
    unfold covHolderNorm
    refine le_iInf fun v => le_iInf fun hv => ?_
    have hv' : IsCovHeatPropagation (higgsAct S) κ T A₂ u v :=
      ⟨⟨hv.1.1, fun t ht x => by
        change HasDerivAt _ (covLap (higgsAct S) (A₂ t) (v t) x) t
        rw [← he (interior_subset ht)]
        exact hv.1.2 t ht x⟩, hv.2⟩
    refine iInf_le_of_le v (iInf_le_of_le hv' ?_)
    apply le_of_eq
    unfold covHolderNormOf
    congr 1
    exact iSup_congr fun t => iSup_congr fun ht => by simp only [he ht]
  exact le_antisymm (hle B' B h.symm) (hle B B' h)

private theorem shortened_certified_power_bound {cap t : ℝ≥0} {K p : ℝ}
    {d : Prepared S} {B : ℝ → Torus2 → Conn} {w : ℝ → TestDual Noise}
    {U₀ : ℝ → TestDual Conn} {Z₀ : ℝ → TestDual V} {F G : ℝ≥0∞}
    (hκ : 0 < kappaOf ϰ) (hκ₂ : kappaOf ϰ ≤ 2) (hα : 0 < deltaLossOf ϰ)
    (hK : 0 < K) (hp : 0 ≤ p) (ht : 0 < (t : ℝ)) (htcap : t ≤ cap)
    (hCert : certifiedAt S ϰ cap t χ ρ d B w)
    (hLin₀ : IsLinearLimit ϰ t χ ρ d.q d.p w U₀ Z₀)
    (hF : F ≤ ENNReal.ofReal (K * (cap : ℝ) ^ (-kappaOf ϰ / 2 - deltaLossOf ϰ)) *
      covHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) cap (fun s => B (t + s)) (U₀ t))
    (hG : G ≤ ENNReal.ofReal (K * (cap : ℝ) ^ (-kappaOf ϰ / 2 - deltaLossOf ϰ)) *
      covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) cap (fun s => B (t + s)) (Z₀ t)) :
    F ^ p + G ^ p ≤ ENNReal.ofReal (2 * (K / 2) ^ p) *
      ENNReal.ofReal ((t : ℝ) ^ (-(p * (kappaOf ϰ / 2 + deltaLossOf ϰ + lambda1Of ϰ)))) := by
  -- Certification bounds both running tests at the attained duration on this continuation.
  obtain ⟨_, U, Z, hLin, hTests⟩ := hCert
  obtain ⟨hU, hZ⟩ := shortened_linear_eq hκ hκ₂ hLin₀ hLin ht
  rw [hU] at hF
  rw [hZ] at hG
  let ξ := kappaOf ϰ / 2 + deltaLossOf ϰ
  have hξ : 0 < ξ := by dsimp only [ξ]; positivity
  let M := ENNReal.ofReal ((K / 2) * (t : ℝ) ^ (-(ξ + lambda1Of ϰ)))
  have hMul : ENNReal.ofReal (K * (cap : ℝ) ^ (-kappaOf ϰ / 2 - deltaLossOf ϰ)) *
      ENNReal.ofReal ((t : ℝ) ^ (-lambda1Of ϰ) / 2) ≤ M := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hf : (cap : ℝ) ^ (-kappaOf ϰ / 2 - deltaLossOf ϰ) ≤ (t : ℝ) ^ (-ξ) := by
      rw [show -kappaOf ϰ / 2 - deltaLossOf ϰ = -ξ by dsimp only [ξ]; ring]
      exact Real.rpow_le_rpow_of_nonpos ht htcap (neg_nonpos.mpr hξ.le)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hK.le)
      (by positivity)).trans_eq ?_
    rw [show K * (t : ℝ) ^ (-ξ) * ((t : ℝ) ^ (-lambda1Of ϰ) / 2) =
      (K / 2) * ((t : ℝ) ^ (-ξ) * (t : ℝ) ^ (-lambda1Of ϰ)) by ring, ← Real.rpow_add ht]
    congr 2
    ring
  have hLoc : (t : ℝ) ∈ Ioc 0 (t : ℝ) := ⟨ht, le_rfl⟩
  have hL₁ : covHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) cap
      (fun s => B (t + s)) (U t) ≤ ENNReal.ofReal ((t : ℝ) ^ (-lambda1Of ϰ) / 2) := by
    refine le_trans ?_ ((le_max_left _ _).trans hTests)
    exact le_iSup_of_le (t : ℝ) (le_iSup_of_le hLoc le_rfl)
  have hL₂ : covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) cap
      (fun s => B (t + s)) (Z t) ≤ ENNReal.ofReal ((t : ℝ) ^ (-lambda1Of ϰ) / 2) := by
    refine le_trans ?_ ((le_max_right _ _).trans hTests)
    exact le_iSup_of_le (t : ℝ) (le_iSup_of_le hLoc le_rfl)
  have hFM := hF.trans ((mul_le_mul' le_rfl hL₁).trans hMul)
  have hGM := hG.trans ((mul_le_mul' le_rfl hL₂).trans hMul)
  refine (add_le_add (ENNReal.rpow_le_rpow hFM hp) (ENNReal.rpow_le_rpow hGM hp)).trans_eq ?_
  rw [← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  dsimp only [M]
  have hExp : -(ξ + lambda1Of ϰ) * p = -(p * (kappaOf ϰ / 2 + deltaLossOf ϰ + lambda1Of ϰ)) := by
    dsimp only [ξ]
    ring
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ht.le, hExp, ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
    ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

private theorem shortened_guard_le_loss (S : YMHSetting n 𝔤 V) (C₀ ϰ t : ℝ)
    (B : ℝ → Torus2 → Conn) :
    let F := fun s => curvature S (B s)
    gronwallFactor C₀ F 0 t * (1 + curvNorm S B F 0 t 1) ≤ lossFactor S C₀ ϰ t B := by
  intro F
  refine le_trans ?_ (AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ t B)
  unfold gronwallPertLoss
  have hpw : 1 + curvNorm S B F 0 t 2 ≤ (1 + curvNorm S B F 0 t 2) ^ (10 : ℕ) := by
    simpa only [pow_one] using (pow_le_pow_right₀
      (le_self_add : (1 : ℝ≥0∞) ≤ 1 + curvNorm S B F 0 t 2)
      (show 1 ≤ (10 : ℕ) by decide))
  exact mul_le_mul' le_rfl ((add_le_add le_rfl (curvNorm_mono_k S B F 0 t
    (by decide : 1 ≤ 2))).trans hpw)

/-- Internal (#98; TeX L14723–14740). The shortened endpoint norms have bounded conditional
moments at the incoming restart history. -/
theorem modifiedShortenedGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    modifiedShortenedGoal.{uLaw, _, _} S := by
  unfold modifiedShortenedGoal ForModifiedRuns
  intro χ hχ
  filter_upwards [covHolderNorm_add_deterministicConnection_le S,
    universalLifetimeAtSmallCap_internal_thm.{uLaw, _, _} S χ hχ,
    eventually_ge_atTop (0 : ℝ)] with C₀ hComparison hTail hC₀
  filter_upwards [hComparison, eventually_iterationParameterBounds_internal]
    with γ₀ hComparison hParams
  filter_upwards [hParams] with γ₁ hParams
  filter_upwards [hParams, hComparison] with a hParams hComparison
  filter_upwards [hParams, hComparison, hTail,
    deterministicSystemSol_eqOn_of_continuityNorm_lt_top S]
    with ϰ hParams hComparison hTail hUnique
  have hκ := hParams.kappa_pos
  have hκ' := hParams.kappa_lt_half
  have hα : 0 < deltaLossOf ϰ := pow_pos hParams.base_pos _
  have hRate : 0 < lambda1Of ϰ := pow_pos hParams.base_pos _
  have hGain : 0 < (1 - kappaOf ϰ) / 2 - 2 * a := by
    linarith only [hParams.rough_cutoff_gain, hParams.a_pos]
  obtain ⟨T₁, hT₁, K, hK, hComparison⟩ := hComparison
  obtain ⟨T₂, hT₂, c, hc, hTail⟩ := hTail
  obtain ⟨εout, hεout, hOut⟩ := IsSmoothYMFlowFrom.exists_lossFactor_le_rpow_neg S hC₀
    hParams.base_pos hα
  refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
  intro c₄ _ cᵣ _ Krough hKrough
  obtain ⟨εext, hεext, hExt⟩ := shortened_extended_loss S hC₀ hκ' hKrough hGain hα
  let ε₀ := min (10 ^ (-10 : ℤ)) (min T₁ (min T₂ (min εout εext)))
  have hLow : 0 < ε₀ := lt_min (by norm_num) (lt_min hT₁.1 (lt_min hT₂.1 (lt_min hεout hεext)))
  refine ⟨1, zero_lt_one, ?_⟩
  intro Kmid _
  refine ⟨ε₀, ⟨hLow, min_le_left _ _⟩, ?_⟩
  intro ε hε
  have hεAll : ε ≤ 10 ^ (-10 : ℤ) ∧ ε ≤ T₁ ∧ ε ≤ T₂ ∧ ε ≤ εout ∧ ε ≤ εext := by
    simpa only [ε₀, le_min_iff] using hε.2
  obtain ⟨hεsource, hεcmp, hεtail, hεout', hεext'⟩ := hεAll
  have hεhalf : ε ≤ 1 / 2 := hεsource.trans (by norm_num)
  have hεone : ε ≤ 1 := hεhalf.trans (by norm_num)
  refine ⟨1, zero_lt_one, ?_⟩
  intro Cchange _
  dsimp only
  let q (p : ℝ) := max 1 p * (kappaOf ϰ / 2 + deltaLossOf ϰ + lambda1Of ϰ)
  have hq (p : ℝ) : 0 < q p := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (by positivity)
  choose M hM hMoment using fun p =>
    inverseTail_moments_internal.{uLaw} c (lambda1Of ϰ) (q p) hc hRate (hq p)
  let A (p : ℝ) : ℝ := 2 * (K / 2) ^ p
  have hA (p : ℝ) : 0 < A p := mul_pos (by norm_num) (Real.rpow_pos_of_pos (half_pos hK) _)
  refine ⟨1, zero_lt_one, fun _ p => A p * M p + 1, ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hP 𝓕 hRight W hW hNull L₀ _ z hz _ _ R hRun
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  have hPrep (b : RestartState S ϰ a ε δ γ₀) := hOrd.2.2.2.1 b
  intro p hp
  refine ⟨by positivity [hA p, hM p], fun m => ⟨?_, ?_⟩⟩
  · exact shortened_measurable hW hOrd hRun.1 hκ hκ' hε.1 hεone hδ.1 p m
  let τ := R.τ D W (m + 1)
  let T := R.T (m + 1)
  have hPos (x : Ω) : T x ∈ Ioc 0 T₂ :=
    ordinaryRestart_preparedCap_range_internal ⟨hε.1, hεtail⟩ (R.state m x) (hPrep _).1.1
  have hMeas : Measurable[(R.stop m).measurableSpace] (R.state m) := (hRun.1.2.2.2.1 m).1
  have hPreparing : @MeasurablePreparation _ _ _ _ _ _ _ _ _ Ω (R.stop m).measurableSpace
      S (D.base.plan ∘ R.state m) (D.base.continuation ∘ R.state m) := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hOrd.1
    exact ⟨fun φ => ⟨(h₁ φ).1.comp hMeas, (h₁ φ).2.comp hMeas⟩,
      fun F h => (h₂ F h).comp (hMeas.prodMap measurable_id),
      h₃.comp (hMeas.prodMap measurable_id), h₄.comp (hMeas.prodMap measurable_id),
      h₅.comp (hMeas.prodMap measurable_id), fun K h => (h₆ K h).comp (hMeas.prodMap measurable_id),
      h₇.comp (hMeas.prodMap measurable_id)⟩
  have hLife := hTail ρ hρ a ε δ γ₀ hε.1 hδ.1 P 𝓕 W hW hNull (R.t m) (R.stop m)
    (clock_ne_top hRun.1 m) (R.state m) hMeas hPos (D.base.plan ∘ R.state m)
    (D.base.continuation ∘ R.state m) (fun x => (hPrep (R.state m x)).1) hPreparing
  have hInverse := shortened_inverse_moments (k := k) m hRun.1
    (fun x => (hPos x).2.trans (hT₂.2.trans (by norm_num))) hLife (hMoment p P) (hq p)
  let Eshort := (R.whole D W (m + 1))ᶜ
  let B (x : Ω) := Eshort.indicator (fun y => ENNReal.ofReal (τ y ^ (-q p))) x
  have hBound : Eshort.indicator (endpointNormPowerSum D k R W p m) ≤ᵐ[P]
      ENNReal.ofReal (A p) • B := by
    filter_upwards [hRun.1.2.2.2.2 m] with x hStep
    by_cases hs : x ∈ Eshort
    · have hEnd := shortened_endpoint_eq m hStep hs
      obtain ⟨hτ, hτT, _, hCert, hClosed, _⟩ := hStep
      let i := R.runInput W m x
      let b := R.state m x
      let d := D.base.plan b
      let Bext := D.base.continuation b
      let u := D.base.path i
      have ht : τ x ∈ Ioc 0 (T x) := ⟨NNReal.coe_pos.mpr hτ, hτT⟩
      have hT : 0 < T x := (hPos x).1
      have hTT₁ : T x ≤ T₁ := (ordinaryRestart_cap_le_epsilon_internal hε.1.le b).trans hεcmp
      obtain ⟨hCap, hSlab, hWitness, _⟩ := hPrep b
      have hExtLoss := hExt b d Bext ⟨hε.1, hεext'⟩ hCap hWitness
      obtain ⟨hPrepared, hAgree, hBext, _⟩ := hCap
      have hBack := shortened_deterministic_background S hBext
      obtain ⟨_, _, hSplit, hReg, _, _, _, hRough, _⟩ := hSlab
      have hHrough := hRough
      rw [← shortened_higgs_norm_congr S hAgree] at hHrough
      have hHreg := (le_max_left _ _).trans hReg
      have hTcap : ((stateCap S ϰ a ε δ γ₀ b : ℝ≥0) : ℝ) = T x := rfl
      rw [hTcap] at hHreg
      obtain ⟨C, H, hSol, hNC, hNH, hCmp⟩ :=
        hComparison hT hTT₁ hBack hExtLoss hSplit
          (by simpa only [neg_div, one_div] using hHreg) hHrough
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hSolOld, hNCold, hNHold, _⟩ := hPrepared
      have hOn := hUnique hT (hTT₁.trans hT₁.2)
        (isDeterministicBackground_mono_horizon hBack hT
          (show T x ≤ 2 * T x by linarith only [hT]))
        hSol (shortened_system_congr S hAgree hSolOld) hNC
        ((shortened_continuity_norm_congr (oneFormAct S.bracket) hAgree _).trans_lt hNCold) hNH
        ((shortened_continuity_norm_congr (higgsAct S) hAgree _).trans_lt hNHold) (τ x) ht
      let z := (R.state (m + 1) x).val.1
      have hz : z.Aplus = Bext (τ x) + C (τ x) := by
        change (R.state (m + 1) x).val.1.Aplus = _
        rw [hEnd.1, (hClosed.2.2.2.2.2.2.2 _ ⟨ht.1, le_rfl⟩).1]
        exact congrArg₂ (· + ·) (hAgree ht).symm hOn.1.symm
      obtain ⟨B', hB'⟩ :=
        (existsUnique_isSmoothYMFlowFrom S (R.state (m + 1) x).property.2.1).1
      let Hout := (min (timeScale1 S ε δ (rOf ϰ) γ₀ z.Aplus 0) (timeScale2 S ε z.Aplus)).toReal
      have hHout : Hout ∈ Ioc (0 : ℝ) 1 := by
        refine ⟨ENNReal.toReal_pos (timeScale_pos S (rOf ϰ) γ₀ hε.1 hδ.1
          (R.state (m + 1) x).property.2.1).ne'
          (AdmissibleRestart.min_timeScale_ne_top S ε δ (rOf ϰ) γ₀ _ _), ?_⟩
        have h : Hout ≤ (ENNReal.ofReal ε).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left _ _).trans
            (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ (rOf ϰ) γ₀ z.Aplus 0))
        exact (h.trans_eq (ENNReal.toReal_ofReal hε.1.le)).trans hεone
      have hGuard := (shortened_guard_le_loss S C₀ ϰ Hout B').trans
        (hOut (δ := δ) (r := rOf ϰ) (γ₀ := γ₀) (Φ := (0 : Torus2 → V))
          hB' hε.1 hεout' hεhalf hHout.1 le_rfl)
      have hB'' : IsSmoothYMFlowFrom S (Bext (τ x) + C (τ x)) B' := hz ▸ hB'
      obtain ⟨hN₁, _, hN₂⟩ := (hCmp (τ x) ht hB'' (u.U (τ x)) (u.Z (τ x))).2 Hout hHout hGuard
      have hGlob₁ : globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) ε δ
          (rOf ϰ) γ₀ z.Aplus (u.U (τ x)) ≤ _ := iInf_le_of_le B' (iInf_le_of_le hB' hN₁)
      have hGlob₂ : globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) ε δ
          (rOf ϰ) γ₀ z.Aplus (u.Z (τ x)) ≤ _ := iInf_le_of_le B' (iInf_le_of_le hB' hN₂)
      obtain ⟨_, _, _, _, _, _, hLinear, _⟩ := hClosed
      have hPower := shortened_certified_power_bound hκ (hκ'.le.trans (by norm_num)) hα hK
        (zero_le_one.trans hp) ht.1 hτT hCert hLinear hGlob₁ hGlob₂
      rw [Pi.smul_apply, smul_eq_mul, show B x = Eshort.indicator _ x from rfl,
        indicator_of_mem hs, indicator_of_mem hs]
      unfold endpointNormPowerSum
      dsimp only
      rw [hEnd.2]
      simpa only [A, q, max_eq_right hp, z, u, i, τ, ModifiedRun.τ] using hPower
    · simp only [B, indicator_of_notMem hs, Pi.smul_apply, smul_eq_mul, mul_zero, le_refl]
  have hScale := condLExp_smul' (mΩ := R.G m) (P := P) B (c := ENNReal.ofReal (A p))
    ENNReal.ofReal_ne_top
  filter_upwards [condLExp_mono (mΩ := R.G m) hBound, hScale, hInverse] with x h₁ h₂ h₃
  rw [h₂, Pi.smul_apply, smul_eq_mul] at h₁
  change condLExp (R.G m) P B x ≤ ENNReal.ofReal (M p) at h₃
  refine h₁.trans ((mul_le_mul' le_rfl h₃).trans ?_)
  rw [← ENNReal.ofReal_mul (hA p).le]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

end YangMillsGlobal.Modified

end
