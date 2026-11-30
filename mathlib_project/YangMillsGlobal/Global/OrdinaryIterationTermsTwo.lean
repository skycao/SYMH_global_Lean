/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryIterationTerms

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import YangMillsGlobal.Global.MeasurableKernels
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.Stochastic.CylindricalLollipopPairingContinuity
import YangMillsGlobal.Stochastic.HiggsJumpKernel
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel

/-! # Measurable terminal heat transfers for ordinary iteration terms -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

section SourceSlice

variable {X E : Type*} [mX : MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit mX [FiniteDimensional ℝ E] in
/-- Internal (#100; C7 support). A nonempty negative Hölder space has negative exponent. -/
private theorem iteration_kappa_pos_internal {κ : ℝ} {U : TestDual E}
    (hU : U ∈ negHolderSpace (-κ)) : 0 < κ := by
  by_contra! hκ
  obtain ⟨_, _, v, _, hv⟩ := hU
  have hTop (m : ℕ) : negHolderNorm (-κ) (U - v m) = ⊤ := by
    rw [negHolderNorm, ite_eq_right (fun h => (not_lt_of_ge (neg_nonneg.mpr hκ)) h.1)]
  simp only [hTop] at hv
  have he : (⊤ : ℝ≥0∞) = 0 := tendsto_nhds_unique tendsto_const_nhds hv
  simp at he

omit mX [FiniteDimensional ℝ E] in
/-- Internal (#100; C7 support). A smooth extension at zero supplies the pointwise source limit. -/
private theorem iteration_sourceLimit_internal {r : ℝ} (hr : 0 < r)
    {J : ℝ → Torus2 → E →L[ℝ] E}
    (hJ : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => J p.1 (torusProj p.2))
      (Icc 0 r ×ˢ univ))
    {K : ℝ → Torus2 → E →L[ℝ] E} (hEq : ∀ s ∈ Ioc 0 r, ∀ y, J s y = K s y)
    (y : Torus2) : Tendsto (fun s => K s y) (𝓝[>] (0 : ℝ)) (𝓝 (J 0 y)) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  have hL : ContinuousOn (fun s => J s (torusProj η)) (Icc 0 r) :=
    hJ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs, mem_univ _⟩)
  have hn : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 r] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hr]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  refine ((hL 0 ⟨le_rfl, hr.le⟩).mono_left hn).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hr] with s hs
  exact hEq s hs _

/-- Internal (#100; C7 support). Positive source slices approaching zero give a jointly
measurable closed source slice. -/
private theorem measurable_iterationKernelSource_internal
    (t : X → ℝ) (ht : Measurable[mX] t) (htp : ∀ x, 0 < t x) (K : X → Kernel E)
    (hK : Measurable[_, borel _]
      (fun z : X × ℝ × Torus2 × ℝ × Torus2 => K z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)) :
    ∃ L : X × Torus2 → Torus2 → E →L[ℝ] E,
      Measurable[_, borel _] (Function.uncurry L) ∧
      ∀ x y z {L₀ : E →L[ℝ] E},
        Tendsto (fun s => K x s z (t x) y) (𝓝[>] 0) (𝓝 L₀) → L (x, y) z = L₀ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  borelize (E →L[ℝ] E)
  let cut (m : ℕ) (x : X) := t x / ((m : ℝ) + 1)
  let L (p : X × Torus2) (z : Torus2) :=
    limUnder atTop fun m => K p.1 (cut m p.1) z (t p.1) p.2
  refine ⟨L, ?_, fun x y z L₀ hL₀ => ?_⟩
  · apply StronglyMeasurable.measurable
    apply StronglyMeasurable.limUnder (l := atTop)
    intro m
    have hm : Measurable (fun z : (X × Torus2) × Torus2 => t z.1.1) :=
      ht.comp measurable_fst.fst
    exact (hK.comp (measurable_fst.fst.prodMk ((hm.div_const _).prodMk
      (measurable_snd.prodMk (hm.prodMk measurable_fst.snd))))).stronglyMeasurable
  · apply Tendsto.limUnder_eq
    refine hL₀.comp (tendsto_nhdsWithin_iff.mpr ?_)
    refine ⟨?_, Eventually.of_forall fun m => div_pos (htp x) (by positivity)⟩
    simpa only [cut, div_eq_mul_inv, one_div, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t x)

/-- Internal (#100; C7 support). Finite Fourier pairings give a jointly measurable
pairing of a moving smooth kernel with a distribution measured at every fixed test. -/
private theorem measurable_iterationKernelPair_internal
    (L : X × Torus2 → Torus2 → E →L[ℝ] E)
    (hL : Measurable[_, borel _] (Function.uncurry L))
    (hLs : ∀ p, ContDiff ℝ ∞ (L p ∘ torusProj))
    (U : X → TestDual E) (hU : ∀ x, IsDistribution (U x))
    (hUm : ∀ φ, Measurable[mX, borel E] (fun x => U x φ)) :
    Measurable[_, borel E] (fun p : X × Torus2 => pairKernel (U p.1) (L p)) := by
  borelize E (E →L[ℝ] E)
  let e := stdOrthonormalBasis ℝ E
  have hEntry (a b : Fin (Module.finrank ℝ E)) :
      Measurable (fun p : (X × Torus2) × Torus2 =>
        (pairKernelEntry L a b p.1 : Torus2 → ℝ) p.2) := by
    have he (p : X × Torus2) (z : Torus2) :
        (pairKernelEntry L a b p : Torus2 → ℝ) z = inner ℝ (e b) (L p z (e a)) := by
      have hSmooth : (fun z => inner ℝ (e b) (L p z (e a))) ∈ testFunctions :=
        (((innerSL ℝ (e b)).comp (ContinuousLinearMap.apply ℝ E (e a))).contDiff.comp (hLs p))
      rw [pairKernelEntry, dite_eq_left hSmooth]
    simp only [he]
    exact (continuous_const.inner (ContinuousLinearMap.apply ℝ E (e a)).continuous).measurable.comp
      hL
  let Q (x : X) : TestedWienerPath E := fun i => inner ℝ (U x i.2.1) i.2.2
  have hQ : Measurable[mX] Q :=
    Measurable.of_eval fun i => (hUm i.2.1).inner_const
  have hF := (measurable_fourierPairKernel
    (fun a b k => measurable_testCosCoeff_of_measurable (hEntry a b) k)
    (fun a b k => measurable_testSinCoeff_of_measurable (hEntry a b) k) (0 : ℝ≥0)).comp
    (measurable_id.prodMk (hQ.comp measurable_fst))
  convert hF using 1
  funext p
  exact (fourierPairKernel_eq (hU p.1) (fun _ _ => rfl)).symm

end SourceSlice

/-- Internal (#100; C7 support). A scalar propagation at the terminal time
is its incoming trace paired against the smooth closed source slice. -/
private theorem scalar_iterationTerminal_eq_internal (S : YMHSetting n 𝔤 V)
    {κ t : ℝ} (hκ : 0 < κ) (hκ' : κ < 1) (ht : 0 < t)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 t) B)
    {p : Kernel V} (hp : IsCovHeatKernel (higgsAct S) t B p)
    {u : TestDual V} {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation (higgsAct S) κ t B u v) (x : Torus2)
    {J : ℝ → Torus2 → V →L[ℝ] V}
    (hJ : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => J p.1 (torusProj p.2))
      (Icc 0 (t / 2) ×ˢ univ)) (hEq : ∀ a ∈ Ioc 0 (t / 2), ∀ y, J a y = p a y t x) :
    v t x = pairKernel u (J 0) := by
  obtain ⟨w, hw, hw₀, hRep⟩ := hv.2.1
  let r := t / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrt : r ≤ t / 2 := by dsimp [r]; linarith
  let e (a : ℝ) := r * (1 - a)
  have hec : Continuous e := continuous_const.mul (continuous_const.sub continuous_id)
  have he : MapsTo e (Icc 0 1) (Icc 0 t) := by
    intro a ha
    refine ⟨mul_nonneg hr.le (sub_nonneg.mpr ha.2), ?_⟩
    exact (mul_le_of_le_one_right hr.le (by linarith [ha.1])).trans
      (hrt.trans (half_lt_self ht).le)
  have hw' : IsContNegHolderOn (-κ) (Icc 0 1) (w ∘ e) :=
    ⟨fun a ha => hw.1 _ (he ha), fun a ha =>
      (hw.2 _ (he ha)).comp (hec.continuousWithinAt.tendsto_nhdsWithin he)⟩
  let J' : Kernel V := fun _ y b _ => J (r * (2 - b)) y
  have hJ' : Proofs.IsPositiveGapSmooth J' (1 + 1) := by
    let L (z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) := (r * (2 - z.2.2.1), z.2.1)
    have hL : ContDiff ℝ ∞ L := by fun_prop
    refine hJ.comp hL.contDiffOn ?_
    intro z hz
    change (r * (2 - z.2.2.1), z.2.1) ∈ Icc 0 (t / 2) ×ˢ univ
    refine ⟨⟨mul_nonneg hr.le (by linarith [hz.2.2]), ?_⟩, mem_univ _⟩
    have hb : 0 ≤ z.2.2.1 := (hz.1.trans hz.2.1).le
    dsimp [r]
    nlinarith [mul_nonneg ht.le hb]
  let F (a : ℝ) := pairKernel (w (e a)) (J (e a))
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hBox := continuous_pairKernel_lollipopOutgoing_of_smooth (T := 1) (H := 1)
    hκ hκ' hhalf (by norm_num) hhalf (by norm_num) hJ' hw'
  have hc : ContinuousOn F (Icc (1 / 2) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f (a : Icc (1 / 2 : ℝ) 1) :
        (Icc (1 / 2 : ℝ) 1 × Icc (1 / 2 : ℝ) (2 * (1 / 2))) × Torus2 :=
      ((a, ⟨1, by norm_num, by norm_num⟩), x)
    have hf : Continuous f := (continuous_id.prodMk continuous_const).prodMk continuous_const
    refine (hBox.comp hf).congr ?_
    intro a
    symm
    change F a = pairKernel (w (e a)) (J (r * (2 - ((a : ℝ) + 1))))
    rw [show (2 : ℝ) - ((a : ℝ) + 1) = 1 - a by ring]
  have hI : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (1 / 2) 1] 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hlim : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (pairKernel u (J 0))) := by
    simpa only [F, e, sub_self, mul_zero, hw₀] using
      (hc 1 (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 1)).mono_left hI
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with a ha
  have hae : e a ∈ Ioc 0 (t / 2) :=
    ⟨mul_pos hr (sub_pos.mpr ha.2),
      (mul_le_of_le_one_right hr.le (by linarith [ha.1])).trans hrt⟩
  have hat : e a ∈ Ioc 0 t := Ioc_subset_Ioc_right (half_lt_self ht).le hae
  have hvc : Continuous (v (e a)) :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hv.1.1 hat).continuous
  have hSmooth : ContDiff ℝ ∞ (J (e a) ∘ torusProj) :=
    contDiff_torusLift_slice hJ (Ioc_subset_Icc_self hae)
  change v t x = pairKernel (w (e a)) (J (e a))
  rw [pairKernel_eq_integral_of_isRepresentedBy (hRep _ hat) hvc hSmooth]
  simpa only [hEq (e a) hae] using
    hv.eq_kernelIntegral_of_pos S.inner_rhoStar_left hB.1 hp hae.1
      (hae.2.trans_lt (half_lt_self ht)) le_rfl x

/-- Internal (#100; C7 support). On a measurable family of closed smooth slabs,
the three terminal propagations are given by jointly measurable functions. -/
private theorem measurable_iterationTransfers_internal
    (S : YMHSetting n 𝔤 V) {X : Type*} [mX : MeasurableSpace X]
    {κ : ℝ} (hκ' : κ < 1 / 2) (t : X → ℝ) (ht : Measurable[mX] t)
    (htp : ∀ x, 0 < t x) (B : X → ℝ → Torus2 → Conn)
    (hB : ∀ x, IsYMFlowOn S (Icc 0 (t x)) (B x))
    (hBm : Measurable[_, borel Conn] (fun z : X × ℝ × Torus2 => B z.1 z.2.1 z.2.2))
    (U : X → TestDual Conn) (H Z : X → TestDual V)
    (hU : ∀ x, U x ∈ negHolderSpace (-κ))
    (hH : ∀ x, IsDistribution (H x)) (hZ : ∀ x, IsDistribution (Z x))
    (hUm : ∀ φ, Measurable[mX, borel Conn] (fun x => U x φ))
    (hHm : ∀ φ, Measurable[mX, borel V] (fun x => H x φ))
    (hZm : ∀ φ, Measurable[mX, borel V] (fun x => Z x φ)) :
    ∃ (A : X → Torus2 → Conn) (Hp Hm : X → Torus2 → V),
      Measurable[_, borel Conn] (Function.uncurry A) ∧
      Measurable[_, borel V] (Function.uncurry Hp) ∧
      Measurable[_, borel V] (Function.uncurry Hm) ∧
      ∀ x v, IsTransfer S κ (t x) (B x) (H x) (U x) (Z x) v →
        A x = v.a (t x) ∧ Hp x = v.hplus (t x) ∧ Hm x = v.hminus (t x) := by
  have hOpen (x : X) : IsYMFlowOn S (Ioc 0 (t x)) (B x) :=
    (hB x).mono Ioc_subset_Icc_self
  obtain ⟨q, _, p, hK, hqm, hpm⟩ := measurable_preparationKernels_internal S t B ht
    (fun x => ⟨htp x, hOpen x⟩) hBm
  obtain ⟨Q, hQm, hQlim⟩ := measurable_iterationKernelSource_internal t ht htp q
    (hqm q (Or.inl rfl))
  obtain ⟨L, hLm, hLlim⟩ := measurable_iterationKernelSource_internal t ht htp p hpm
  choose Jq hJq hJqEq using fun x y => exists_curvatureKernel_closed_source_slice S S.bracket
    S.inner_bracket_left (half_pos (htp x)) (half_lt_self (htp x)) le_rfl (hB x).1 (hK x).1 y
  have hJp' (x : X) (y : Torus2) :
      ∃ J : ℝ → Torus2 → V →L[ℝ] V,
        ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => J z.1 (torusProj z.2))
          (Icc 0 (t x / 2) ×ˢ univ) ∧
        ∀ s ∈ Ioc 0 (t x / 2), ∀ z, J s z = p x s z (t x) y := by
    obtain ⟨J, hJ, hEq, _⟩ := exists_covHeatKernel_closed_source_joint (higgsAct S)
      S.inner_rhoStar_left (half_pos (htp x)) (half_lt_self (htp x)) le_rfl (hB x).1 (hK x).2.2
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    refine ⟨fun s z => J s z (torusProj ξ), ?_, fun s hs z => hEq s hs z _⟩
    exact hJ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun _ hz => ⟨hz.1, mem_univ _⟩)
  choose Jp hJp hJpEq using hJp'
  have hqLimit (x : X) (y z : Torus2) :=
    iteration_sourceLimit_internal (half_pos (htp x)) (hJq x y) (hJqEq x y) z
  have hpLimit (x : X) (y z : Torus2) :=
    iteration_sourceLimit_internal (half_pos (htp x)) (hJp x y) (hJpEq x y) z
  have hQeq (x : X) (y : Torus2) : Q (x, y) = Jq x y 0 :=
    funext fun z => hQlim x y z (hqLimit x y z)
  have hLeq (x : X) (y : Torus2) : L (x, y) = Jp x y 0 :=
    funext fun z => hLlim x y z (hpLimit x y z)
  have hQs (b : X × Torus2) : ContDiff ℝ ∞ (Q b ∘ torusProj) := by
    rw [show b = (b.1, b.2) from rfl, hQeq]
    exact contDiff_torusLift_slice (hJq b.1 b.2) ⟨le_rfl, (half_pos (htp _)).le⟩
  have hLs (b : X × Torus2) : ContDiff ℝ ∞ (L b ∘ torusProj) := by
    rw [show b = (b.1, b.2) from rfl, hLeq]
    exact contDiff_torusLift_slice (hJp b.1 b.2) ⟨le_rfl, (half_pos (htp _)).le⟩
  refine ⟨fun x y => pairKernel (U x) (Q (x, y)),
    fun x y => pairKernel (H x) (L (x, y)), fun x y => pairKernel (Z x) (L (x, y)),
    measurable_iterationKernelPair_internal Q hQm hQs U (fun x => (hU x).1) hUm,
    measurable_iterationKernelPair_internal L hLm hLs H hH hHm,
    measurable_iterationKernelPair_internal L hLm hLs Z hZ hZm, ?_⟩
  intro x v hv
  have hκ := iteration_kappa_pos_internal (hU x)
  have hκ₁ : κ < 1 := by linarith
  have hκ₂ : κ ≤ 2 := by linarith
  refine ⟨funext fun y => ?_, funext fun y => ?_, funext fun y => ?_⟩
  · change pairKernel (U x) (Q (x, y)) = _
    rw [hQeq]
    exact (hv.1.apply_eq_pairKernel_sourceSlice (hB x) (hK x).1 hκ hκ₂ (htp x) le_rfl
      (hqLimit x y)).symm
  · change pairKernel (H x) (L (x, y)) = _
    rw [hLeq]
    exact (scalar_iterationTerminal_eq_internal S hκ hκ₁ (htp x) (hOpen x) (hK x).2.2
      hv.2.1 y (hJp x y) (hJpEq x y)).symm
  · change pairKernel (Z x) (L (x, y)) = _
    rw [hLeq]
    exact (scalar_iterationTerminal_eq_internal S hκ hκ₁ (htp x) (hOpen x) (hK x).2.2
      hv.2.2 y (hJp x y) (hJpEq x y)).symm

/-- Internal (#100; C7 support). A jointly measurable field on a measurable sample
set has a jointly measurable extension to the ambient sample space. -/
private theorem extend_iterationTerminal_internal {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [Zero E] {s : Set Ω} (hs : MeasurableSet s)
    (f : s → Torus2 → E) (hf : Measurable[_, borel E] (Function.uncurry f)) :
    ∃ F : Ω → Torus2 → E, Measurable[_, borel E] (Function.uncurry F) ∧
      ∀ x : s, F x = f x := by
  let : MeasurableSpace E := borel E
  have he : MeasurableEmbedding (Prod.map ((↑) : s → Ω) (id : Torus2 → Torus2)) :=
    (MeasurableEmbedding.subtype_coe hs).prodMap MeasurableEmbedding.id
  obtain ⟨F, hF, hFe⟩ := he.exists_measurable_extend hf (fun _ => ⟨0⟩)
  exact ⟨fun x y => F (x, y), hF, fun x => funext fun y => congrFun hFe (x, y)⟩

/-- Internal (#100; C7 support). The actual transfer rows exist almost surely and
all valid rows have the same jointly measurable terminal connection and Higgs fields. -/
theorem measurable_ordinaryIterationTerminalFields_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) {ϰ a ε δ γ₀ : ℝ}
    (hκ' : kappaOf ϰ < 1 / 2) (t : Ω → ℝ) (ht : Measurable[mΩ] t)
    (z : Ω → RestartState S ϰ a ε δ γ₀) (d : Ω → Prepared S)
    (U : Ω → TestDual Conn) (Z : Ω → TestDual V)
    (hBm : Measurable[_, borel Conn]
      (fun p : Ω × ℝ × Torus2 => (d p.1).Bplus p.2.1 p.2.2))
    (hHm : Measurable[_, borel V] (fun p : Ω × Torus2 => (z p.1).val.1.Hplus p.2))
    (hUm : ∀ φ, Measurable[mΩ, borel Conn] (fun x => U x φ))
    (hZm : ∀ φ, Measurable[mΩ, borel V] (fun x => Z x φ))
    (hGood : ∀ᵐ x ∂P, 0 < t x ∧ IsYMFlowOn S (Icc 0 (t x)) (d x).Bplus ∧
      U x ∈ negHolderSpace (-kappaOf ϰ) ∧ Z x ∈ negHolderSpace (-kappaOf ϰ) ∧
      ∃ h, IsLargeHiggs S (rOf ϰ) (t x) (d x).B (d x).C
        (fun y => S.ρ ((d x).g 0 y) ((z x).val.1.Hplus y)) h) :
    ∃ (A : Ω → Torus2 → Conn) (Hp Hm : Ω → Torus2 → V),
      Measurable[_, borel Conn] (Function.uncurry A) ∧
      Measurable[_, borel V] (Function.uncurry Hp) ∧
      Measurable[_, borel V] (Function.uncurry Hm) ∧ ∀ᵐ x ∂P,
        let Row := IsStepEnergyTransfer S ϰ (t x) (d x) (z x).val.1 (U x) (Z x)
        (∃ h Hplus v vlin, Row h Hplus v vlin) ∧
        ∀ h Hplus v vlin, Row h Hplus v vlin →
          A x = vlin.a (t x) ∧ Hp x = vlin.hplus (t x) ∧ Hm x = vlin.hminus (t x) := by
  obtain ⟨s, hsP, hs, hData⟩ := hGood.exists_measurable_mem
  let h (x : s) : C(Torus2, V) :=
    ⟨(z x).val.1.Hplus,
      continuous_of_continuous_comp_torusProj (z x).property.2.2.1.continuous⟩
  let H (x : s) := torusContinuousTestDual (h x)
  have hRep (x : s) : IsRepresentedBy (H x) (z x).val.1.Hplus :=
    isRepresentedBy_torusContinuousTestDual (h x)
  have hTest (φ : testFunctions) : Measurable[_, borel V] (fun x : s => H x φ) := by
    borelize V
    simp only [show ∀ x : s, H x φ = ∫ y, (φ : Torus2 → ℝ) y • (z x).val.1.Hplus y
      from fun x => hRep x φ]
    have hφ := (continuous_testFunction φ).measurable.comp
      (measurable_snd : Measurable (Prod.snd : s × Torus2 → Torus2))
    have hfield : Measurable (fun p : s × Torus2 => (z p.1).val.1.Hplus p.2) :=
      hHm.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
    exact ((hφ.smul hfield).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hBt : Measurable[_, borel Conn]
      (fun p : s × ℝ × Torus2 => (d p.1).Bplus p.2.1 p.2.2) :=
    hBm.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨A, Hp, Hm, hA, hHp, hHm', hId⟩ := measurable_iterationTransfers_internal S hκ'
    (fun x : s => t x) (ht.comp measurable_subtype_coe) (fun x => (hData x x.property).1)
    (fun x => (d x).Bplus) (fun x => (hData x x.property).2.1) hBt
    (fun x => U x) H (fun x => Z x) (fun x => (hData x x.property).2.2.1)
    (fun x => isDistribution_torusContinuousTestDual (h x))
    (fun x => (hData x x.property).2.2.2.1.1)
    (fun φ => (hUm φ).comp measurable_subtype_coe) hTest
    (fun φ => (hZm φ).comp measurable_subtype_coe)
  obtain ⟨A', hA', hAA'⟩ := extend_iterationTerminal_internal hs A hA
  obtain ⟨Hp', hHp', hHpHp'⟩ := extend_iterationTerminal_internal hs Hp hHp
  obtain ⟨Hm', hHm'', hHmHm'⟩ := extend_iterationTerminal_internal hs Hm hHm'
  refine ⟨A', Hp', Hm', hA', hHp', hHm'', ?_⟩
  filter_upwards [hsP] with x hx
  obtain ⟨htx, hBx, hUx, hZx, hhx⟩ := hData x hx
  obtain ⟨h₀, H₀, v₀, w₀, hRow₀, hUnique⟩ := exists_stepEnergyTransfer_of_smallKappa_internal S
    (iteration_kappa_pos_internal hUx) hκ' htx (z x).property hBx hUx hZx hhx
  let xx : s := ⟨x, hx⟩
  have hH₀ : H₀ = H xx := LinearMap.ext fun φ => (hRow₀.2.1 φ).trans (hRep xx φ).symm
  have hw₀ := hRow₀.2.2.2
  rw [hH₀] at hw₀
  obtain ⟨ha₀, hp₀, hm₀⟩ := hId xx w₀ hw₀
  refine ⟨⟨h₀, H₀, v₀, w₀, hRow₀⟩, fun h₁ H₁ v₁ w₁ hRow₁ => ?_⟩
  obtain ⟨ha₁, hp₁, hm₁⟩ := hUnique h₁ H₁ v₁ w₁ hRow₁
  exact ⟨(hAA' xx).trans (ha₀.trans ha₁.symm), (hHpHp' xx).trans (hp₀.trans hp₁.symm),
    (hHmHm' xx).trans (hm₀.trans hm₁.symm)⟩

/-- Internal (#100; C7 support). The actual ordinary iteration terms are
almost surely represented by one measurable real observable. -/
theorem measurableOrdinaryIterationTerms_internal_thm {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} (γ₁ K : ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ)
    (b : Ω → RestartState S ϰ a ε δ γ₀) (M : RestartMaps S ϰ a ε δ γ₀) :
    measurableOrdinaryIterationTerms_internal γ₁ K P 𝓕 W σ hσ b M := by
  intro hγ₁ hW hκ' hb hC hPath hPrep hFlow hData
  let j := adjacentSlabs W σ b M
  let t (x : Ω) : ℝ := M.duration (j x).second
  let z (x : Ω) := (j x).second.1
  let d (x : Ω) := M.plan (z x)
  let U (x : Ω) := (M.path (j x).first).U (M.duration (j x).first)
  let Z (x : Ω) := (M.path (j x).first).Z (M.duration (j x).first)
  obtain ⟨_, hSecond, _, htNN, hNoise⟩ := measurable_adjacentSlabInputs_internal hW hσ hb hC hPath
  have hz : Measurable[mΩ] z := hSecond.fst
  have ht : Measurable[mΩ] t := htNN.coe_nnreal_real
  obtain ⟨hBend, hH, _⟩ := measurable_iterationPreparation_internal hPrep hz ht
  have hB : Measurable[_, borel Conn]
      (fun p : Ω × ℝ × Torus2 => (d p.1).Bplus p.2.1 p.2.2) :=
    (hPrep.2.1 Prepared.Bplus (Or.inl rfl)).comp
      ((hz.comp measurable_fst).prodMk measurable_snd)
  have hGood : ∀ᵐ x ∂P, 0 < t x ∧ IsYMFlowOn S (Icc 0 (t x)) (d x).Bplus ∧
      U x ∈ negHolderSpace (-kappaOf ϰ) ∧ Z x ∈ negHolderSpace (-kappaOf ϰ) ∧
      ∃ h, IsLargeHiggs S (rOf ϰ) (t x) (d x).B (d x).C
        (fun y => S.ρ ((d x).g 0 y) ((z x).val.1.Hplus y)) h := by
    filter_upwards [hFlow, hData] with x hFx hDx
    exact ⟨NNReal.coe_pos.mpr hDx.2.1, hFx, hDx.2.2⟩
  obtain ⟨A, Hp, Hm, hA, hHp, hHm, hRows⟩ := measurable_ordinaryIterationTerminalFields_internal S
    P hκ' t ht z d U Z hB hH (fun φ => (hNoise φ).1) (fun φ => (hNoise φ).2) hGood
  obtain ⟨s, hsP, hs, hOn⟩ := (hGood.and hRows).exists_measurable_mem
  let B' (x : s) := (d x).Bplus (t x)
  let H' (x : s) := (z x).val.1.Hplus
  have hBs (x : s) : ContDiff ℝ 1 (B' x ∘ torusProj) := by
    obtain ⟨htx, hBx, _⟩ := (hOn x x.property).1
    exact (contDiff_torusLift_slice hBx.1 ⟨htx.le, le_rfl⟩).of_le (by simp)
  have hAs (x : s) : ContDiff ℝ 1 (A x ∘ torusProj) := by
    obtain ⟨h, Hplus, v, vlin, hv⟩ := (hOn x x.property).2.1
    have he := ((hOn x x.property).2.2 h Hplus v vlin hv).1
    rw [he]
    exact (contDiff_torusLift_slice hv.2.2.2.1.1.1
      ⟨(hOn x x.property).1.1, le_rfl⟩).of_le (by simp)
  let f (x : s) := iterationTerms S γ₁ K 0 (fun _ => B' x) (H' x)
    ⟨fun _ => A x, fun _ => Hp x, fun _ => Hm x⟩
  have hIncl : Measurable (fun p : s × Torus2 => ((p.1 : Ω), p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hf : Measurable f :=
    measurable_iterationTerminalTerms_internal S hγ₁ K (hBend.comp hIncl) (hA.comp hIncl)
      (hH.comp hIncl) (hHp.comp hIncl) (hHm.comp hIncl) hBs hAs
  obtain ⟨F, hF, hFe⟩ := (MeasurableEmbedding.subtype_coe hs).exists_measurable_extend hf
    (fun _ => ⟨0⟩)
  refine ⟨F, hF.aemeasurable, ?_⟩
  filter_upwards [hsP] with x hx
  refine ⟨(hOn x hx).2.1, fun h Hplus v vlin hv => ?_⟩
  obtain ⟨ha, hp, hm⟩ := (hOn x hx).2.2 h Hplus v vlin hv
  rw [show F x = f ⟨x, hx⟩ from congrFun hFe ⟨x, hx⟩]
  simp only [f, iterationTerms, ha, hp, hm]
  rfl

end YangMillsGlobal
