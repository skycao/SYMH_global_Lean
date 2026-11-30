/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.QuadraticBandMoments
public import YangMillsGlobal.Stochastic.SecondChaosMoments

/-!
# Higher moments of order-zero curvature bands

Fixed-time and fixed-interval representatives of tested Wick products have
linear growth in the moment order. The covariance support supplies the time
integration gain through the corresponding second moment.
-/

public section

open ENNReal Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

section Moments

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual Y}

private theorem continuous_centeredPairLp (hW : IsCylindricalWiener 𝓕 P W) :
    Continuous (fun u : cylindricalIntervalClosure Y × cylindricalIntervalClosure Y =>
      hW.centeredPairLp u.1 u.2) := by
  let U := cylindricalIntervalClosure Y × cylindricalIntervalClosure Y
  let Z (u : U) := hW.centeredPairLp u.1 u.2
  let K (u v : U) := inner ℝ u.1 v.1 * inner ℝ u.2 v.2 + inner ℝ u.1 v.2 * inner ℝ u.2 v.1
  have hInner (u v : U) : inner ℝ (Z u) (Z v) = K u v := by
    rw [L2.inner_def]
    calc
      _ = ∫ ω, (hW.cylindricalIntegration u.1 ω * hW.cylindricalIntegration u.2 ω -
            inner ℝ u.1 u.2) * (hW.cylindricalIntegration v.1 ω *
            hW.cylindricalIntegration v.2 ω - inner ℝ v.1 v.2) ∂P := by
        apply integral_congr_ae
        filter_upwards [hW.ae_centeredPairLp u.1 u.2, hW.ae_centeredPairLp v.1 v.2] with ω hu hv
        change inner ℝ (Z u ω) (Z v ω) = _
        rw [hu, hv, RCLike.inner_apply, conj_trivial, mul_comm]
      _ = _ :=
        hW.integral_centeredPair_mul_centeredPair_cylindricalIntegration ![u.1, u.2, v.1, v.2]
  have hK {f g : U → U} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun u => K (f u) (g u)) :=
    ((hf.fst.inner hg.fst).mul (hf.snd.inner hg.snd)).add
      ((hf.fst.inner hg.snd).mul (hf.snd.inner hg.fst))
  apply continuous_iff_continuousAt.2
  intro v
  have heq (u : U) : ‖Z u - Z v‖ ^ 2 = K u u - K u v - K v u + K v v := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [hInner]
    ring
  have hc : Continuous (fun u => K u u - K u v - K v u + K v v) :=
    (((hK continuous_id continuous_id).sub (hK continuous_id continuous_const)).sub
      (hK continuous_const continuous_id)).add continuous_const
  have hd : Continuous (fun u => dist (Z u) (Z v)) := by
    apply (Real.continuous_sqrt.comp hc).congr
    intro u
    change Real.sqrt (K u u - K u v - K v u + K v v) = _
    rw [← heq, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  change Tendsto Z (𝓝 v) (𝓝 (Z v))
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_self] using hd.tendsto v)

private theorem higherMoments_of_ae_eq_secondChaos
    (hW : IsCylindricalWiener 𝓕 P W) {X : Ω → ℝ} {Z : Lp ℝ 2 P}
    (hX : X =ᵐ[P] Z) (hZ : Z ∈ hW.secondChaos) {M : ℝ}
    (hM : (∫ ω, X ω ^ 2 ∂P) ≤ M) {p : ℝ} (hp : 1 ≤ p) :
    MemLp X (ENNReal.ofReal p) P ∧
      eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (24 * p * Real.sqrt M) := by
  have hsq : (∫ ω, X ω ^ 2 ∂P) = ‖Z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hX] with ω h
    change X ω ^ 2 = inner ℝ (Z ω) (Z ω)
    rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hnorm : ‖Z‖ ≤ Real.sqrt M := Real.le_sqrt_of_sq_le (hsq ▸ hM)
  have hmoment : eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (24 * p * Real.sqrt M) := by
    rw [eLpNorm_congr_ae hX]
    exact (hW.eLpNorm_le_of_mem_secondChaos hZ hp).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hnorm (by positivity)))
  exact ⟨memLp_iff.2 (hmoment.trans_lt ENNReal.ofReal_lt_top), hmoment⟩

end Moments

section Curvature

variable {n : ℕ} {𝔤 E Ω : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The tested order-zero quadratic curvature bands satisfy the second-chaos
moment estimate at each time and on every fixed time interval. The integral
gains the smaller of the interval length and the narrower lag bandwidth. -/
theorem IsInitialClassFlow.exists_measurable_lagLocalizedCurvature_quadraticBand_eLpNorm_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {w : Ω → ℝ → TestDual (OneFormVal 𝔤)} (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
      ContDiff ℝ (⊤ : ℕ∞) χ → (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ (ε : ℝ) (N : Fin 2 → ℝ), (∀ i, 0 < N i) →
      ∀ (x : Fin 2 → Torus2) (v : Fin 2 → OneFormVal 𝔤),
      let R := 16 * min ((N 0 ^ 2)⁻¹) ((N 1 ^ 2)⁻¹)
      let M := 2 * (‖v 0‖ ^ 2 * (C * G ^ 2)) * (‖v 1‖ ^ 2 * (C * G ^ 2))
      ∃ (X : Fin 2 → ℝ × Ω → OneFormVal 𝔤) (Q : ℝ × Ω → ℝ),
        (∀ i, Measurable (X i)) ∧ Measurable Q ∧
        (∀ i, ∀ t ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P,
          Tendsto (fun r => noisePathIntegral (w ω)
            (lagLocalizedCovariantHeatKernel q ρ χ ε (N i) t (x i)) r t)
            (𝓝[>] (0 : ℝ)) (𝓝 (X i (t, ω)))) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          (∀ ω, Q (t, ω) =
            inner ℝ (v 0) (X 0 (t, ω)) * inner ℝ (v 1) (X 1 (t, ω)) -
            ∫ ξ, inner ℝ (v 0) (X 0 (t, ξ)) * inner ℝ (v 1) (X 1 (t, ξ)) ∂P) ∧
          ∀ p : ℝ, 1 ≤ p →
            MemLp (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ∧
            eLpNorm (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (24 * p * Real.sqrt M)) ∧
        ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
          (∀ᵐ ω ∂P, IntervalIntegrable (fun t => Q (t, ω)) volume a b) ∧
          ∀ p : ℝ, 1 ≤ p →
            MemLp (fun ω => ∫ t in a..b, Q (t, ω)) (ENNReal.ofReal p) P ∧
            eLpNorm (fun ω => ∫ t in a..b, Q (t, ω)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (24 * p * Real.sqrt ((b - a) * min (b - a) (2 * R) * M)) := by
  intro G
  obtain ⟨C, hC, hQuad⟩ := hI.exists_measurable_lagLocalizedCurvature_quadraticBand_le hW hκ hT hq
  obtain ⟨_, _, hVersion⟩ := hI.exists_measurable_timeIntegral_lagLocalizedCurvature_le hW hκ hT hq
  obtain ⟨_, _, hContinuity⟩ :=
    hI.exists_continuous_timeIntegral_lagLocalizedCurvature_le hW hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχsmooth hχ hSupp ε N hN x v R M
  obtain ⟨X₂, Q₂, hMX₂, hMQ₂, hRaw₂, hFixed₂, _, hI₂⟩ :=
    hQuad hρ hχsmooth hχ hSupp ε N hN x v
  let Y := OneFormVal 𝔤
  let I := Fin (Module.finrank ℝ Y)
  let D := Icc (0 : ℝ) T
  choose F X₁ _hMX₁ hRows hFixed₁ hRaw₁ _hI₁ using
    fun i : Fin 2 => hVersion hρ hχsmooth hχ hSupp ε (N i) (hN i) (x i)
  choose F' hCont hRows' _hI' using
    fun i : Fin 2 => hContinuity hρ hχsmooth hχ hSupp ε (N i) (hN i) (x i)
  have hF (i : Fin 2) (t : ℝ) (ht : t ∈ D) : F i t = F' i t :=
    funext fun j => Subtype.ext (Lp.ext ((hRows i t ht j).trans (hRows' i t ht j).symm))
  let f (i : Fin 2) (t : ℝ) := cylindricalVectorTest (F i t) (innerSL ℝ (v i))
  have hfCont (i : Fin 2) : ContinuousOn (f i) D := by
    change ContinuousOn (fun t => ∑ j : I, (innerSL ℝ (v i)) (stdOrthonormalBasis ℝ Y j) •
      F i t j) D
    refine continuousOn_finsetSum _ fun j _ => ?_
    have h : ContinuousOn (fun t => F i t j) D :=
      (hCont i j).congr (fun t ht => congrFun (hF i t ht) j)
    exact h.const_smul ((innerSL ℝ (v i)) (stdOrthonormalBasis ℝ Y j))
  let V (t : ℝ) := hW.centeredPairLp (f 0 t) (f 1 t)
  have hVCont : ContinuousOn V D :=
    ((continuous_centeredPairLp hW).comp_continuousOn ((hfCont 0).prodMk (hfCont 1)))
  let A : Set (ℝ × Ω) := Prod.fst ⁻¹' Ioi (0 : ℝ)
  have hA : MeasurableSet A := measurable_fst measurableSet_Ioi
  let X (i : Fin 2) := A.indicator (X₂ i)
  let Q := A.indicator Q₂
  have hMX (i : Fin 2) : Measurable (X i) := (hMX₂ i).indicator hA
  have hMQ : Measurable Q := hMQ₂.indicator hA
  have hXpos (i : Fin 2) {t : ℝ} (ht : 0 < t) (ω : Ω) : X i (t, ω) = X₂ i (t, ω) :=
    indicator_of_mem (show (t, ω) ∈ A from ht) _
  have hQpos {t : ℝ} (ht : 0 < t) (ω : Ω) : Q (t, ω) = Q₂ (t, ω) :=
    indicator_of_mem (show (t, ω) ∈ A from ht) _
  have hQnonpos {t : ℝ} (ht : t ≤ 0) (ω : Ω) : Q (t, ω) = 0 :=
    indicator_of_notMem (show (t, ω) ∉ A from not_lt_of_ge ht) _
  let Z (i : Fin 2) (t : ℝ) (ω : Ω) := inner ℝ (v i) (X₂ i (t, ω))
  have hTest (i : Fin 2) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
      Z i t =ᵐ[P] hW.cylindricalIntegration (f i t) := by
    have ht' : t ∈ D := ⟨ht.1.le, ht.2⟩
    have hAgree : (fun ω => X₂ i (t, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F i t) := by
      filter_upwards [hRaw₂ i t ht, hRaw₁ i t ht, hFixed₁ i t ht'] with ω h₂ h₁ hω
      exact (tendsto_nhds_unique h₂ h₁).trans hω
    have hApply : Z i t =ᵐ[P] fun ω =>
        (innerSL ℝ (v i)) (hW.cylindricalVectorIntegral (F i t) ω) :=
      hAgree.mono (fun _ h => congrArg (innerSL ℝ (v i)) h)
    exact hApply.trans
      (hW.ae_apply_cylindricalVectorIntegral (F i t) (innerSL ℝ (v i)))
  have hAe (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : (fun ω => Q (t, ω)) =ᵐ[P] V t := by
    have hValue := (hFixed₂ t ⟨ht.1.le, ht.2⟩).1
    have hMean : (∫ ω, Z 0 t ω * Z 1 t ω ∂P) = inner ℝ (f 0 t) (f 1 t) :=
      (integral_congr_ae ((hTest 0 t ht).mul (hTest 1 t ht))).trans
        (hW.integral_mul_cylindricalIntegration (f 0 t) (f 1 t))
    filter_upwards [hTest 0 t ht, hTest 1 t ht, hW.ae_centeredPairLp (f 0 t) (f 1 t)]
      with ω h₀ h₁ hω
    rw [hQpos ht.1, hValue ω]
    change Z 0 t ω * Z 1 t ω - (∫ ξ, Z 0 t ξ * Z 1 t ξ ∂P) = _
    rw [h₀, h₁, hMean, hω]
  refine ⟨X, Q, hMX, hMQ, ?_, ?_, ?_⟩
  · intro i t ht
    filter_upwards [hRaw₂ i t ht] with ω hω
    rw [hXpos i ht.1]
    exact hω
  · intro t ht
    have ht' : t ∈ D := ht
    by_cases hpos : 0 < t
    · have h := hFixed₂ t ht'
      refine ⟨fun ω => ?_, fun p hp => ?_⟩
      · simp only [hXpos _ hpos, hQpos hpos]
        exact h.1 ω
      · apply higherMoments_of_ae_eq_secondChaos hW (hAe t ⟨hpos, ht.2⟩)
          (hW.centeredPairLp_mem_secondChaos (f 0 t) (f 1 t)) _ hp
        simpa only [hQpos hpos] using h.2.2
    · have hz : ∀ i ω, X i (t, ω) = 0 := fun i ω =>
        indicator_of_notMem (show (t, ω) ∉ A from hpos) _
      have hQz := hQnonpos (le_of_not_gt hpos)
      refine ⟨fun ω => ?_, fun p hp => ?_⟩
      · simp only [hz, hQz, inner_zero_right, mul_zero, integral_zero, sub_zero]
      · simp only [hQz]
        exact And.intro (memLp_const (0 : ℝ)) (by simp)
  · intro a b ha hab hb
    let η : Measure ℝ := volume.restrict (Ioc a b)
    have htSub (t : ℝ) (ht : t ∈ Ioc a b) : t ∈ Ioc (0 : ℝ) T :=
      ⟨ha.trans_lt ht.1, ht.2.trans hb⟩
    have hInt : Integrable V η :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
        ((hVCont.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab)
    have hAeη : ∀ᵐ t ∂η, (fun ω => Q (t, ω)) =ᵐ[P] V t := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
        with t ht
      exact hAe t (htSub t ht)
    obtain ⟨hProd, hEq⟩ := integrable_and_ae_integral_eq_integral_Lp_two_of_joint hInt hMQ hAeη
    have hTimeEq : (fun ω => ∫ t in a..b, Q (t, ω)) =ᵐ[P]
        ((∫ t, V t ∂η : Lp ℝ 2 P) : Ω → ℝ) := by
      simpa only [intervalIntegral.integral_of_le hab] using hEq
    have hChaos := hW.integral_mem_secondChaos hInt
      (ae_of_all η fun t => hW.centeredPairLp_mem_secondChaos (f 0 t) (f 1 t))
    have hCut (ω : Ω) : (∫ t in a..b, Q (t, ω)) = ∫ t in a..b, Q₂ (t, ω) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => hQpos (htSub t ht).1 ω)
    refine ⟨hProd.prod_left_ae.mono fun _ h =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h, fun p hp => ?_⟩
    apply higherMoments_of_ae_eq_secondChaos hW hTimeEq hChaos _ hp
    simpa only [hCut] using (hI₂ ha hab hb).2.2

end Curvature

end YangMillsGlobal
