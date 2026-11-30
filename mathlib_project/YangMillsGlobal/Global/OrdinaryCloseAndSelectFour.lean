/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryCloseAndSelectThree

import YangMillsGlobal.Global.OrdinaryLifetimeAtTwo
import YangMillsGlobal.Global.OrdinaryPathwiseFacts
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularity
import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
import YangMillsGlobal.Stochastic.NoiseProjectionWick
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # The fixed-cap event and assembly of the ordinary restart -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

universe uLaw uConn uHiggs

variable {n : ℕ} {𝔤 : Type uConn} {V : Type uHiggs}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Path" => TestedWienerPath Noise

/-- Internal (#100; C5 interface). A common measurable event giving the fixed-cap
linear facts for every regular path accepted by the event. -/
@[expose] def fixedCapLinearFactsGuard_remaining_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ {C₀ ϰ a ε δ γ₀ : ℝ} {χ ρ : ℝ → ℝ},
    χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass → 0 < kappaOf ϰ → kappaOf ϰ < 1 / 2 →
    ∀ (d : RestartState S ϰ a ε δ γ₀ → Prepared S)
      (Bext : RestartState S ϰ a ε δ γ₀ → ℝ → Torus2 → Conn),
      MeasurablePreparation S d Bext →
      (∀ b, let T := stateCap S ϰ a ε δ γ₀ b
        (T : ℝ) ∈ Ioc 0 (1 / 128) ∧ IsCapPreparation S C₀ ϰ T b.val.1 (d b) (Bext b)) →
      ∃ J : Set (RestartState S ϰ a ε δ γ₀ × Path),
        MeasurableSet J ∧ WienerFull.{uLaw, _, _, _} J ∧
        ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
          (b, testedWienerPath (fun _ : Unit => w) ()) ∈ J →
          PathwiseLinearFacts S ϰ (stateCap S ϰ a ε δ γ₀ b) χ ρ (d b) w

section Restrict

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Input" => State × Path
local notation "Cap" => stateCap S ϰ a ε δ γ₀

/-- Internal (#100; C5 interface). A pathwise fixed-cap event suffices for the
all-horizons conclusion after adjoining the accepted path as a null sample. -/
theorem ordinaryRestart_linearFactsEvent_of_pathwiseGuard_internal
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (d : State → Prepared S)
    (hCap : ∀ b : State, (Cap b : ℝ) ≤ 1 / 128 ∧ IsPrepared S ϰ (Cap b) b.val.1 (d b))
    (J : Set Input) (hm : MeasurableSet J) (hf : WienerFull.{uLaw, _, _, _} J)
    (hJ : ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
      (b, testedWienerPath (fun _ : Unit => w) ()) ∈ J →
      PathwiseLinearFacts S ϰ (Cap b) χ ρ (d b) w) :
    ∃ E : Set Input, MeasurableSet E ∧ WienerFull.{uLaw, _, _, _} E ∧
      ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
        (b, testedWienerPath (fun _ : Unit => w) ()) ∈ E →
        ∀ s : ℝ≥0, 0 < s → s ≤ Cap b → PathwiseLinearFacts S ϰ s χ ρ (d b) w := by
  classical
  by_cases hLaw : ∃ (Ω : Type uLaw) (mΩ : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := mΩ
    ∃ (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise), IsCylindricalWiener 𝓕 P W
  swap
  · refine ⟨∅, MeasurableSet.empty, ?_, fun _ _ _ h => False.elim h⟩
    intro Ω mΩ P hP 𝓕 W hW b
    exact (hLaw ⟨Ω, mΩ, P, hP, 𝓕, W, hW⟩).elim
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, 𝓕₀, W₀, hW₀⟩ := hLaw
  obtain ⟨R, hR, hRAll, hRaw⟩ :=
    exists_ordinaryRegularityEvent_internal.{_, uLaw, uLaw} (Y := Noise)
  let E := J ∩ Prod.snd ⁻¹' R
  refine ⟨E, hm.inter (hR.preimage measurable_snd), ?_, ?_⟩
  · intro Ω mΩ P hP 𝓕 W hW b
    filter_upwards [hf P 𝓕 W hW b] with sample hs
    exact ⟨hs, hRAll hW sample⟩
  · intro b w hw he s hs hsT
    let u : ULift.{uLaw} Unit → ℝ → TestDual Noise := fun _ => w
    obtain ⟨h0, hD⟩ := hRaw u (ULift.up ()) hw.1 hw.2 he.2
    let : MeasurableSpace Ω₀ := mΩ₀
    let : IsProbabilityMeasure P₀ := hP₀
    obtain ⟨F, W, hW, hEq⟩ := exists_ordinaryWienerWithPath_internal hW₀ w hD h0 hw.2
    have hFacts := hJ b w hw he.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, _, hp⟩ := (hCap b).2
    rw [← hEq] at hFacts ⊢
    exact pathwiseLinearFacts_restrict_internal S hW (Sum.inr ()) (NNReal.coe_pos.mpr hs)
      (NNReal.coe_le_coe.mpr hsT) (hCap b).1 hχ hρ hq hp hFacts

end Restrict

section TerminalJets

variable {X E : Type*} [mX : MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Terminal" => ℝ × (Fin 2 → ℝ)

/-- Internal (#100; C5 interface). Directional difference quotients define countable
reads of every terminal jet, with a value on arbitrary tested inputs. -/
private noncomputable def ordinaryResponseJetRead_internal
    (f : X → Terminal → E) : (k : ℕ) → X → Terminal → (Fin k → Terminal) → E
  | 0 => fun p z _ => f p z
  | k + 1 => fun p z v =>
    limUnder atTop fun m : ℕ =>
      let r : ℝ := 1 / ((m : ℝ) + 1)
      r⁻¹ • (ordinaryResponseJetRead_internal f k p (z + r • v 0) (Fin.tail v) -
        ordinaryResponseJetRead_internal f k p z (Fin.tail v))

/-- Internal (#100; C5 interface). Each terminal jet read uses measurable point values. -/
private theorem ordinaryResponseJetRead_measurable_internal
    {f : X → Terminal → E} (hf : ∀ z, Measurable[mX, borel E] (fun p => f p z)) :
    ∀ (k : ℕ) (z : Terminal) (v : Fin k → Terminal),
      Measurable[mX, borel E] (fun p => ordinaryResponseJetRead_internal f k p z v) := by
  borelize E
  intro k
  induction k with
  | zero => exact fun z _ => hf z
  | succ k ih =>
    intro z v
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.limUnder (l := atTop)
    intro m
    exact (((ih _ _).sub (ih _ _)).const_smul _).stronglyMeasurable

omit [MeasurableSpace X] [FiniteDimensional ℝ E] in
/-- Internal (#100; C5 interface). Terminal jet reads equal the true jets
wherever the sampled field is smooth on an open neighborhood. -/
private theorem ordinaryResponseJetRead_eq_internal {f : X → Terminal → E}
    {g : Terminal → E} {I : Set Terminal} (p : X)
    (hI : IsOpen I) (hg : ContDiffOn ℝ ∞ g I) (he : EqOn (f p) g I) :
    ∀ (k : ℕ) (z : Terminal), z ∈ I → ∀ (v : Fin k → Terminal),
      ordinaryResponseJetRead_internal f k p z v =
        iteratedFDeriv ℝ k g z v := by
  intro k
  induction k with
  | zero => exact fun z hz v => (he hz).trans (iteratedFDeriv_zero_apply v).symm
  | succ k ih =>
    intro z hz v
    let r (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
    let v₀ := v 0
    let F (z : Terminal) := iteratedFDeriv ℝ k g z (Fin.tail v)
    have hBase : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) z :=
      (hg.contDiffAt (hI.mem_nhds hz)).differentiableAt_iteratedFDeriv
        (m := k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
    have hDeriv := (hBase.continuousMultilinear_apply_const (Fin.tail v)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => z + t • v₀) v₀ 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add z
    have hDeriv' : HasDerivAt (fun t : ℝ => F (z + t • v₀))
        (iteratedFDeriv ℝ (k + 1) g z v) 0 := by
      rw [hBase.iteratedFDeriv_succ_apply_left']
      have hD : HasFDerivAt F (fderiv ℝ F (z + (0 : ℝ) • v₀)) (z + (0 : ℝ) • v₀) := by
        simpa only [zero_smul, add_zero, F] using hDeriv
      simpa only [F, v₀, zero_smul, add_zero, Function.comp_def] using hD.comp_hasDerivAt 0 hline
    have hr : Tendsto r atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hr' : Tendsto r atTop (𝓝[≠] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
      ⟨hr, Eventually.of_forall fun m => (show 0 < r m by dsimp [r]; positivity).ne'⟩
    have ht : Tendsto (fun m => z + r m • v₀) atTop (𝓝 z) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hr.smul_const v₀)
    apply Tendsto.limUnder_eq
    have h := hDeriv'.tendsto_slope_zero.comp hr'
    refine h.congr' ?_
    filter_upwards [ht.eventually (hI.mem_nhds hz)] with m hm
    change (r m)⁻¹ • (F (z + (0 + r m) • v₀) - F (z + 0 • v₀)) =
      (r m)⁻¹ • (ordinaryResponseJetRead_internal f k p (z + r m • v₀) (Fin.tail v) -
        ordinaryResponseJetRead_internal f k p z (Fin.tail v))
    rw [zero_add, zero_smul, add_zero, ih _ hm, ih _ hz]

end TerminalJets

section RationalJets

variable {X E : Type*} [mX : MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Terminal" => ℝ × (Fin 2 → ℝ)
local notation "Kernel" => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
local notation "InputE" => X × TestedWienerPath E

/-- Internal (#100; C5 interface). Countable tests of the Cauchy bounds of all
terminal derivatives of the raw positively truncated response. -/
@[expose] def OrdinaryRationalTerminalJetCauchy_internal
    (T : ℝ) (K : Kernel) (a : ℝ → ℝ) (w : ℝ → TestDual E) : Prop :=
  ∀ j k l : ℕ, ∀ v : Fin k → Fin (Module.finrank ℝ Terminal),
    ∃ N : ℕ, ∀ (r r' t : ℚ) (ξ : Fin 2 → ℚ),
    (r : ℝ) ∈ Ioo 0 (min (restartResponseCut j : ℝ) (restartResponseCut N : ℝ)) →
    (r' : ℝ) ∈ Ioo 0 (min (restartResponseCut j : ℝ) (restartResponseCut N : ℝ)) →
    (t : ℝ) ∈ Ioo (restartResponseCut j : ℝ) T →
    let u (v : ℝ) (z : Terminal) := noisePathIntegral w
      (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) v z.1
    let z : Terminal := (t, fun i => ξ i)
    let e := Module.finBasis ℝ Terminal
    dist (iteratedFDeriv ℝ k (u r) z (e ∘ v)) (iteratedFDeriv ℝ k (u r') z (e ∘ v)) ≤
      (restartResponseCut l : ℝ)

/-- Internal (#100; C5 interface). The rational terminal-jet tests admit one
jointly measurable guard whose agreement on Wiener samples is pointwise. -/
theorem ordinaryRestart_rationalTerminalJetGuard_internal
    (cap : X → ℝ≥0) (hcap : Measurable[mX] cap) (K : X → Kernel)
    (hKm : Measurable[_, borel _] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      K z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    {L : X → ℝ → (Torus2 → E) → Torus2 → E}
    (hK : ∀ b, IsFundamentalSolOn (L b) (cap b) (K b))
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ ∞ a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) :
    ∃ J : Set InputE, MeasurableSet J ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E},
        IsCylindricalWiener 𝓕 P W → ∀ b sample,
        (b, testedWienerPath W sample) ∈ J ↔
          OrdinaryRationalTerminalJetCauchy_internal (cap b) (K b) a (W sample) := by
  classical
  borelize E
  let B := Module.finBasis ℝ Terminal
  let f (r : ℚ) (p : InputE) (z : Terminal) :=
    restartWeightedWindow K cap ρ a (r : ℝ).toNNReal
      ((p.1, z.1.toNNReal, torusProj z.2), p.2)
  have hf (r : ℚ) (hr : 0 < (r : ℝ)) (z : Terminal) :
      Measurable[_, borel E] (fun p => f r p z) :=
    (measurable_restartWeightedWindow hcap hKm hK hρ ha hδ ha₀
      (by rw [Real.coe_toNNReal _ hr.le]; exact hr)).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  let jet (k : ℕ) (v : Fin k → Fin (Module.finrank ℝ Terminal))
      (r : ℚ) (p : InputE) (z : Terminal) :=
    ordinaryResponseJetRead_internal (f r) k p z (B ∘ v)
  have hj (k : ℕ) (v : Fin k → Fin (Module.finrank ℝ Terminal))
      (r : ℚ) (hr : 0 < (r : ℝ)) (z : Terminal) :
      Measurable[_, borel E] (fun p => jet k v r p z) :=
    ordinaryResponseJetRead_measurable_internal (hf r hr) k z (B ∘ v)
  let J : Set InputE := {p | ∀ j k l : ℕ, ∀ v : Fin k → Fin (Module.finrank ℝ Terminal),
    ∃ N : ℕ, ∀ (r r' t : ℚ) (ξ : Fin 2 → ℚ),
    (r : ℝ) ∈ Ioo 0 (min (restartResponseCut j : ℝ) (restartResponseCut N : ℝ)) →
    (r' : ℝ) ∈ Ioo 0 (min (restartResponseCut j : ℝ) (restartResponseCut N : ℝ)) →
    (t : ℝ) ∈ Ioo (restartResponseCut j : ℝ) (cap p.1 : ℝ) →
    let z : Terminal := (t, fun i => ξ i)
    dist (jet k v r p z) (jet k v r' p z) ≤ (restartResponseCut l : ℝ)}
  refine ⟨J, ?_, ?_⟩
  · simp only [J, ofPred_forall, ofPred_exists]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun k => MeasurableSet.iInter fun l =>
      MeasurableSet.iInter fun v =>
      MeasurableSet.iUnion fun N => MeasurableSet.iInter fun r => MeasurableSet.iInter fun r' =>
      MeasurableSet.iInter fun t => MeasurableSet.iInter fun ξ =>
      MeasurableSet.iInter fun hr => MeasurableSet.iInter fun hr' => ?_
    let z : Terminal := (t, fun i => ξ i)
    have ht : MeasurableSet {p : InputE |
        (t : ℝ) ∈ Ioo (restartResponseCut j : ℝ) (cap p.1 : ℝ)} :=
      (measurableSet_lt measurable_const measurable_const).inter
        (measurableSet_lt measurable_const (hcap.comp measurable_fst).coe_nnreal_real)
    have he := ht.compl.union (measurableSet_le ((hj k v r hr.1 z).dist (hj k v r' hr'.1 z))
      (measurable_const (a := (restartResponseCut l : ℝ))))
    convert he using 1
    ext p
    exact imp_iff_not_or
  · intro Ω mΩ P 𝓕 W hW b sample
    let p := (b, testedWienerPath W sample)
    let u (r : ℝ) (z : Terminal) := noisePathIntegral (W sample)
      (fun s y => a (z.1 - s) • K b s y z.1 (torusProj z.2)) r z.1
    have he (k : ℕ) (v : Fin k → Fin (Module.finrank ℝ Terminal))
        (r : ℚ) (hr : 0 < (r : ℝ)) (z : Terminal)
        (hz : z.1 ∈ Ioo (r : ℝ) (cap b : ℝ)) :
        jet k v r p z = iteratedFDeriv ℝ k (u r) z (B ∘ v) := by
      have hu := Proofs.contDiffOn_weightedNoisePathIntegral_cutoff hW sample (hK b) ha hδ ha₀
        hr (hz.1.trans hz.2)
      let I : Set Terminal := Ioo (r : ℝ) (cap b : ℝ) ×ˢ univ
      have hEq : EqOn (f r p) (u r) I := by
        intro z hz
        have htz : 0 < z.1 := hr.trans hz.1.1
        have hp₀ := Real.coe_toNNReal (r : ℝ) hr.le
        have ht := Real.coe_toNNReal z.1 htz.le
        have h := restartWeightedWindow_eq K cap hρ (ha₀ 0 ⟨le_rfl, hδ.le⟩)
          (by rwa [hp₀]) (b, z.1.toNNReal, torusProj z.2)
          (NNReal.coe_le_coe.mp (by rw [hp₀, ht]; exact hz.1.1.le))
          (NNReal.coe_le_coe.mp (by rw [ht]; exact hz.1.2.le))
          W sample (hW.isDistribution_apply sample) (hW.continuous sample)
        simpa only [f, p, u, hp₀, ht] using h
      have hu' := hu.mono (prod_mono_left Ioo_subset_Ioc_self)
      exact ordinaryResponseJetRead_eq_internal p (isOpen_Ioo.prod isOpen_univ)
        hu' hEq k z ⟨hz, mem_univ _⟩ (B ∘ v)
    change p ∈ J ↔ _
    simp only [J, OrdinaryRationalTerminalJetCauchy_internal, mem_ofPred_eq]
    constructor <;> intro h j k l v <;> obtain ⟨N, hN⟩ := h j k l v <;>
      refine ⟨N, fun r r' t ξ hr hr' ht => ?_⟩
    all_goals
      let z : Terminal := (t, fun i => ξ i)
      have h₁ : (t : ℝ) ∈ Ioo (r : ℝ) (cap b : ℝ) :=
        ⟨(hr.2.trans_le (min_le_left ..)).trans ht.1, ht.2⟩
      have h₂ : (t : ℝ) ∈ Ioo (r' : ℝ) (cap b : ℝ) :=
        ⟨(hr'.2.trans_le (min_le_left ..)).trans ht.1, ht.2⟩
      have hA := he k v r hr.1 z h₁
      have hB := he k v r' hr'.1 z h₂
    · change dist (iteratedFDeriv ℝ k (u r) z (B ∘ v)) (iteratedFDeriv ℝ k (u r') z (B ∘ v)) ≤ _
      rw [← hA, ← hB]
      exact hN r r' t ξ hr hr' ht
    · rw [hA, hB]
      exact hN r r' t ξ hr hr' ht

end RationalJets

section JetGuardFullness

variable {E Ω : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

local notation "Terminal" => ℝ × (Fin 2 → ℝ)
local notation "Kernel" => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; C5 interface). The pathwise smooth-response conclusion implies
the countable terminal-jet guard on the same sample. -/
theorem OrdinaryRationalTerminalJetCauchy_internal.of_smoothResponse
    (hW : IsCylindricalWiener 𝓕 P W) (sample : Ω) {T : ℝ}
    {L : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel}
    (hK : IsFundamentalSolOn L T K) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    (hs : Proofs.CutoffEnhancement.SmoothResponse T K a (W sample)) :
    OrdinaryRationalTerminalJetCauchy_internal T K a (W sample) := by
  intro j k l v
  let B := Module.finBasis ℝ Terminal
  let e : Fin k → Terminal := B ∘ v
  let d (n : ℕ) : ℝ := restartResponseCut n
  have hd (n : ℕ) : 0 < d n := by
    simp only [d, restartResponseCut, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one]
    positivity
  have hdt : Tendsto d atTop (𝓝 0) := by
    simpa only [d, restartResponseCut, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  by_cases hT : d j < T
  swap
  · exact ⟨0, fun _ _ _ _ _ _ ht => (hT (ht.1.trans ht.2)).elim⟩
  let Q : Set Terminal := Ioc (0 : ℝ) T ×ˢ univ
  let u (r : ℝ) (z : Terminal) := noisePathIntegral (W sample)
    (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) r z.1
  let f (z : Terminal) := pathwiseResponse (W sample)
    (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) z.1
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Terminal) E e
  have hg := (Metric.tendstoUniformlyOn_iff.mp
    (ev.uniformContinuous.comp_tendstoUniformlyOn (hs.2 (d j) ⟨hd j, hT.le⟩ k)))
    (d l / 2) (half_pos (hd l))
  obtain ⟨c, hc, hcg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
  obtain ⟨N, hN⟩ := (hdt.eventually (Iio_mem_nhds hc)).exists
  refine ⟨N, fun r r' t ξ hr hr' ht => ?_⟩
  let z : Terminal := (t, fun i => ξ i)
  have hz : z ∈ Icc (d j) T ×ˢ (univ : Set (Fin 2 → ℝ)) :=
    ⟨⟨ht.1.le, ht.2.le⟩, mem_univ _⟩
  have hR : (r : ℝ) ∈ Ioo (0 : ℝ) c :=
    ⟨hr.1, hr.2.trans_le (min_le_right ..) |>.trans hN⟩
  have hR' : (r' : ℝ) ∈ Ioo (0 : ℝ) c :=
    ⟨hr'.1, hr'.2.trans_le (min_le_right ..) |>.trans hN⟩
  have hjet (v : ℝ) (hv : v ∈ Ioo 0 (d j)) :
      iteratedFDerivWithin ℝ k (u v) Q z = iteratedFDeriv ℝ k (u v) z := by
    have hvT : v < T := hv.2.trans hT
    have hvz : v < z.1 := hv.2.trans ht.1
    have hU := Proofs.contDiffOn_weightedNoisePathIntegral_cutoff hW sample hK ha hδ ha₀ hv.1 hvT
    have hn : Ioc v T ×ˢ (univ : Set (Fin 2 → ℝ)) ∈ 𝓝 z :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hvz, ht.2⟩, mem_univ _⟩)
        (prod_mono_left Ioo_subset_Ioc_self)
    exact iteratedFDerivWithin_eq_iteratedFDeriv
      ((uniqueDiffOn_Ioc 0 T).prod uniqueDiffOn_univ)
      ((hU.contDiffAt hn).of_le (by simp)) ⟨⟨(hd j).trans ht.1, ht.2.le⟩, mem_univ _⟩
  have he := hcg hR z hz
  have he' := hcg hR' z hz
  change dist (iteratedFDerivWithin ℝ k f Q z e) (iteratedFDerivWithin ℝ k (u r) Q z e) <
    d l / 2 at he
  change dist (iteratedFDerivWithin ℝ k f Q z e) (iteratedFDerivWithin ℝ k (u r') Q z e) <
    d l / 2 at he'
  rw [hjet r ⟨hr.1, hr.2.trans_le (min_le_left ..)⟩] at he
  rw [hjet r' ⟨hr'.1, hr'.2.trans_le (min_le_left ..)⟩] at he'
  change dist (iteratedFDeriv ℝ k (u r) z e) (iteratedFDeriv ℝ k (u r') z e) ≤ d l
  exact (dist_triangle_left _ _ _).trans (by linarith)

end JetGuardFullness

section LinearJetEvent

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Input" => State × Path
local notation "Cap" => stateCap S ϰ a ε δ γ₀

/-- Internal (#100; C5 interface). The four regulated response tests at every cutoff. -/
@[expose] noncomputable def ordinaryLinearLag_internal (ρ : ℝ → ℝ) (m : ℕ) (j : Bool) :
    ℝ → ℝ :=
  if j then deriv (rhoEps ρ (((2 : ℝ) ^ m)⁻¹)) else rhoEps ρ (((2 : ℝ) ^ m)⁻¹)

/-- Internal (#100; C5 interface). The countably tested jet convergence conditions
for both kernel components and both lag weights at the fixed cap. -/
@[expose] def OrdinaryLinearJetTests_internal (ρ : ℝ → ℝ) (d : State → Prepared S)
    (b : State) (w : ℝ → TestDual Noise) : Prop :=
  ∀ (m : ℕ) (j : Bool),
    OrdinaryRationalTerminalJetCauchy_internal (Cap b) (d b).q (ordinaryLinearLag_internal ρ m j)
      (fun t => noiseConn (w t)) ∧
    OrdinaryRationalTerminalJetCauchy_internal (Cap b) (d b).p (ordinaryLinearLag_internal ρ m j)
      (fun t => noiseHiggs (w t))

/-- Internal (#100; C5 interface). Jointly measure the four rational jet tests.
The raw tests hold at every accepted regular path, by the null-sample transfer. -/
theorem ordinaryRestart_jointLinearJetTests_internal {C₀ : ℝ} {χ ρ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (d : State → Prepared S) (Bext : State → ℝ → Torus2 → Conn)
    (hm : MeasurablePreparation S d Bext)
    (hCap : ∀ b : State, (Cap b : ℝ) ∈ Ioc 0 (1 / 128) ∧
      IsCapPreparation S C₀ ϰ (Cap b) b.val.1 (d b) (Bext b)) :
    ∃ J : Set Input, MeasurableSet J ∧ WienerFull.{uLaw, _, _, _} J ∧
      ∀ b (w : ℝ → TestDual Noise), RegularNoisePath w →
        (b, testedWienerPath (fun _ : Unit => w) ()) ∈ J →
        OrdinaryLinearJetTests_internal ρ d b w := by
  classical
  let q (b : State) := (d b).q
  let p (b : State) := (d b).p
  have hp (b : State) := (hCap b).2.1
  have hTm := ordinaryRestart_measurableCap_internal hm hp
  have hK (b : State) :
      IsCovHeatKernelCurv S S.bracket (Cap b) (d b).B (q b) ∧
      IsCovHeatKernel (higgsAct S) (Cap b) (d b).B (p b) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, _, hp⟩ := hp b
    exact ⟨hq, hp⟩
  let e (m : ℕ) : ℝ := ((2 : ℝ) ^ m)⁻¹
  have he (m : ℕ) : 0 < e m := by dsimp [e]; positivity
  have hρm (m : ℕ) : ContDiff ℝ ∞ (rhoEps ρ (e m)) :=
    hρ.1.comp (contDiff_const.mul contDiff_id)
  have hl (m : ℕ) (j : Bool) : ContDiff ℝ ∞ (ordinaryLinearLag_internal ρ m j) := by
    cases j
    · exact hρm m
    · exact ((hρm m).of_le
        (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).deriv'
  have h0 (m : ℕ) (j : Bool) : ∀ u ∈ Icc 0 (e m ^ 2), ordinaryLinearLag_internal ρ m j u = 0 := by
    cases j
    · exact fun _ => rhoEps_eq_zero_of_mem_Icc_lag hρ (he m)
    · exact fun _ => deriv_rhoEps_eq_zero_of_mem_Icc hρ (he m)
  choose A hAm hAa using fun (m : ℕ) (j : Bool) =>
    ordinaryRestart_rationalTerminalJetGuard_internal Cap hTm q
      (hm.2.2.2.2.2.1 Prepared.q (Or.inl rfl)) (fun b => (hK b).1)
      hρ (hl m j) (sq_pos_of_pos (he m)) (h0 m j)
  choose H hHm hHa using fun (m : ℕ) (j : Bool) =>
    ordinaryRestart_rationalTerminalJetGuard_internal Cap hTm p
      hm.2.2.2.2.2.2 (fun b => (hK b).2) hρ (hl m j) (sq_pos_of_pos (he m)) (h0 m j)
  let ra (x : Input) := (x.1, restartResponseRead (connectionNoiseEmbedding (V := V)) x.2)
  let rh (x : Input) := (x.1, restartResponseRead (higgsNoiseEmbedding (𝔤 := 𝔤)) x.2)
  have hra : Measurable ra := measurable_fst.prodMk
    ((measurable_restartResponseRead _).comp measurable_snd)
  have hrh : Measurable rh := measurable_fst.prodMk
    ((measurable_restartResponseRead _).comp measurable_snd)
  let C : Set Input := ⋂ m : ℕ, ⋂ j : Bool, ra ⁻¹' A m j ∩ rh ⁻¹' H m j
  have hC : MeasurableSet C := MeasurableSet.iInter fun m => MeasurableSet.iInter fun j =>
    ((hAm m j).preimage hra).inter ((hHm m j).preimage hrh)
  have hIff {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
      (hW : IsCylindricalWiener 𝓕 P W) (b : State) (sample : Ω) :
      (b, testedWienerPath W sample) ∈ C ↔ OrdinaryLinearJetTests_internal ρ d b (W sample) := by
    have hAeq :
        restartResponseRead (connectionNoiseEmbedding (V := V)) (testedWienerPath W sample) =
          testedWienerPath (fun s t => noiseConn (W s t)) sample := by
      funext i
      change inner ℝ (W sample i.1 i.2.1) (WithLp.toLp 2 (i.2.2, (0 : V))) =
        inner ℝ (W sample i.1 i.2.1).fst i.2.2
      simp only [WithLp.prod_inner_apply, inner_zero_right, add_zero, WithLp.fst]
    have hHeq :
        restartResponseRead (higgsNoiseEmbedding (𝔤 := 𝔤)) (testedWienerPath W sample) =
          testedWienerPath (fun s t => noiseHiggs (W s t)) sample := by
      funext i
      change inner ℝ (W sample i.1 i.2.1) (WithLp.toLp 2 ((0 : Conn), i.2.2)) =
        inner ℝ (W sample i.1 i.2.1).snd i.2.2
      simp only [WithLp.prod_inner_apply, inner_zero_right, zero_add, WithLp.snd]
    simp only [C, mem_iInter, mem_inter_iff, mem_preimage, ra, rh, hAeq, hHeq,
      OrdinaryLinearJetTests_internal]
    refine forall_congr' fun m => forall_congr' fun j => and_congr ?_ ?_
    · exact hAa m j hW.noiseConn b sample
    · exact hHa m j hW.noiseHiggs b sample
  have hFromFacts {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
      (hW : IsCylindricalWiener 𝓕 P W) (b : State) (sample : Ω)
      (h : PathwiseLinearFacts S ϰ (Cap b) χ ρ (d b) (W sample)) :
      OrdinaryLinearJetTests_internal ρ d b (W sample) := by
    intro m j
    obtain ⟨_, _, _, _, _, _, hqa, hpa, hqd, hpd, _⟩ := h m
    refine ⟨OrdinaryRationalTerminalJetCauchy_internal.of_smoothResponse hW.noiseConn sample
        (hK b).1 (hl m j) (sq_pos_of_pos (he m)) (h0 m j) ?_,
      OrdinaryRationalTerminalJetCauchy_internal.of_smoothResponse hW.noiseHiggs sample
        (hK b).2 (hl m j) (sq_pos_of_pos (he m)) (h0 m j) ?_⟩
    · cases j <;> assumption
    · cases j <;> assumption
  by_cases hLaw : ∃ (Ω : Type uLaw) (mΩ : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := mΩ
    ∃ (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise), IsCylindricalWiener 𝓕 P W
  swap
  · refine ⟨∅, MeasurableSet.empty, ?_, fun _ _ _ h => False.elim h⟩
    intro Ω mΩ P hP 𝓕 W hW b
    exact (hLaw ⟨Ω, mΩ, P, hP, 𝓕, W, hW⟩).elim
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, 𝓕₀, W₀, hW₀⟩ := hLaw
  obtain ⟨R, hR, hRAll, hRaw⟩ :=
    exists_ordinaryRegularityEvent_internal.{_, uLaw, uLaw} (Y := Noise)
  refine ⟨C ∩ Prod.snd ⁻¹' R, hC.inter (hR.preimage measurable_snd), ?_, ?_⟩
  · intro Ω mΩ P hP 𝓕 W hW b
    have hT : 0 < Cap b := NNReal.coe_pos.mp (hCap b).1.1
    obtain ⟨hPrep, hExt, hFlow, hLoss⟩ := (hCap b).2
    have hh := pathwiseLinearFacts_allHorizons_internal_thm S P 𝓕 W hW hκ hκ' hχ hρ
      (Cap b) b.val.1 (d b) (Bext b) hT (hCap b).1.2 hPrep hExt hFlow hLoss
    filter_upwards [hh] with sample hs
    exact ⟨(hIff hW b sample).2 (hFromFacts hW b sample (hs _ hT le_rfl)), hRAll hW sample⟩
  · intro b w hw he
    let U : ULift.{uLaw} Unit → ℝ → TestDual Noise := fun _ => w
    obtain ⟨h0, hD⟩ := hRaw U (ULift.up ()) hw.1 hw.2 he.2
    let : MeasurableSpace Ω₀ := mΩ₀
    let : IsProbabilityMeasure P₀ := hP₀
    obtain ⟨F, W, hW, hEq⟩ := exists_ordinaryWienerWithPath_internal hW₀ w hD h0 hw.2
    have hTest : testedWienerPath W (Sum.inr ()) = testedWienerPath (fun _ : Unit => w) () := by
      funext i
      simp only [testedWienerPath, hEq]
    rw [← hEq]
    exact (hIff hW b (Sum.inr ())).1 (hTest.symm ▸ he.1)

end LinearJetEvent

/-- Internal (#100; C5 interface). The common fixed-cap linear event supplies the
remaining input to the concrete restart assembly. -/
theorem ordinaryCloseAndSelect_of_fixedCapGuard_internal (S : YMHSetting n 𝔤 V)
    (hGuard : fixedCapLinearFactsGuard_remaining_internal.{uLaw, uConn, uHiggs} S) :
    ordinaryCloseAndSelect_internal.{uLaw, uConn, uHiggs} S := by
  intro χ hχ
  have hJoint := ordinaryRestart_jointCertifiedLifetime_internal.{uLaw, uConn, uHiggs} S χ hχ
  have hClose := ordinaryRestart_closedStepAtSmallCap_internal S
  filter_upwards [hJoint, hClose] with C₀ hJoint hClose
  filter_upwards [hClose] with γ₀ hClose
  filter_upwards [self_mem_nhdsWithin] with γ₁ (hγ₁ : 4 < γ₁)
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  have hNear : ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ϰ < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [hJoint, hClose, self_mem_nhdsWithin, hNear]
    with ϰ hJoint hClose (hϰ : 0 < ϰ) hϰ'
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ _
  have hκ' : kappaOf ϰ < 1 / 2 :=
    (pow_le_pow_left₀ hϰ.le hϰ'.le (64 : ℕ)).trans_lt (by norm_num)
  obtain ⟨Tj, hTj, hJoint⟩ := hJoint
  obtain ⟨Tc, hTc, hClose⟩ := hClose χ hχ
  refine ⟨min Tj Tc, lt_min hTj.1 hTc.1, ?_⟩
  intro ε hε δ hδ ρ hρ Krough _hK d Bext hm _hHrough hData
  let X := RestartState S ϰ a ε δ γ₀
  let cap := stateCap S ϰ a ε δ γ₀
  have hp (b : X) := (hData b).1.1
  have hcap := ordinaryRestart_measurableCap_internal hm hp
  have hrange (b : X) : (cap b : ℝ) ∈ Ioc 0 (min Tj Tc) :=
    ordinaryRestart_preparedCap_range_internal hε b (hp b)
  have hShort (b : X) : (cap b : ℝ) ≤ 1 / 128 :=
    ((hrange b).2.trans (min_le_left ..)).trans hTj.2
  have hε₁ : ε ≤ 1 := ((hε.2.trans (min_le_left ..)).trans hTj.2).trans (by norm_num)
  obtain ⟨G, Ej, hG, hGc, hEjm, hEjf, hEj⟩ :=
    hJoint a ε δ γ₀ ρ hρ d Bext hm (fun b =>
      ⟨⟨(hrange b).1, (hrange b).2.trans (min_le_left ..)⟩, (hData b).1⟩)
  obtain ⟨J, hJm, hJf, hJ⟩ := hGuard hχ hρ hκ hκ' d Bext hm
    (fun b => ⟨⟨(hrange b).1, hShort b⟩, (hData b).1⟩)
  obtain ⟨El, hElm, hElf, hEl⟩ :=
    ordinaryRestart_linearFactsEvent_of_pathwiseGuard_internal hχ hρ d
      (fun b => ⟨hShort b, hp b⟩) J hJm hJf hJ
  obtain ⟨u, Ep, hD, hStrict, hU, hAm, hHm, hSmooth, hEpm, hEpf, hEp⟩ :=
    ordinaryRestart_closedPath_of_cutoffGraph_internal.{uLaw, uConn, uHiggs}
      hχ hρ hκ hκ' d Bext hm hp hShort G hG hGc
      (fun m => ordinaryCutoffSolutionGraph_borel_of_interior_internal S hκ
        (hκ'.le.trans (by norm_num)) _ _ (cutoffInterior_remaining_internal S _ _ _))
  let D := ordinaryRestart_checkpointDuration_internal G
  obtain ⟨v, hv, hSmooth', hClosed', hNmA, hNmH⟩ :=
    endpointRoughNormMeasurability_goal_internal (χ := χ) (ρ := ρ)
      hκ hκ' hε.1 hε₁ hδ d Bext hp D u hD hU hAm hSmooth
  have hAm' : Measurable[_, borel Conn]
      (fun p : (ℝ≥0 × (X × Path)) × Torus2 => ((v p.1.2).state p.1.1).Aplus p.2) := by
    simpa only [(hSmooth' _ _).1] using hAm
  have hHm' : Measurable[_, borel V]
      (fun p : (ℝ≥0 × (X × Path)) × Torus2 => ((v p.1.2).state p.1.1).Hplus p.2) := by
    simpa only [(hSmooth' _ _).2] using hHm
  obtain ⟨M, hPlan, hCont, hMD, hMV, hC, hP, hNext⟩ :=
    ordinaryRestart_endpointMap_of_roughNorms_internal hγ₁ ha d Bext hp hcap D v hD hStrict
      hv hAm' hHm' (fun p t => ⟨(hSmooth' p t).1.trans (hSmooth p t).1,
        (hSmooth' p t).2.trans (hSmooth p t).2⟩) hNmA hNmH
  refine ⟨M, ordinaryRestart_assembleAcceptedStep_internal d Bext hκ hκ' hε.1 hε₁ hδ
    hp D v M hPlan hCont hMD hMV hC hP Ej El Ep hEjm hEjf hElm hElf hEpm hEpf hEj hEl
    ?_ hNext⟩
  intro b w hw i τ hi hPos hLe hCert hFacts
  obtain ⟨c, hc⟩ := hClose hPos hLe ((hrange b).2.trans (min_le_right ..)) hρ
    (hp b) (hData b).2.1 hFacts hCert
  exact hClosed' i τ w hLe (hEp b w hw hi τ hPos hLe hFacts c hc)

end YangMillsGlobal

end
