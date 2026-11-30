/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.DerivativeDuhamelClosedRows
public import YangMillsGlobal.Stochastic.SecondChaosMoments

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.LocalAtTarget

/-!
# Fixed-time moments of the tested two-derivative Wick product

Both factors use adjoint tests of the supplied kernels in the original
cylindrical integration domain. The second-chaos estimate then has the
product of their deterministic time-space norms as its scale.
-/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace YangMillsGlobal

section CenteredProduct

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual Y}

/-- The real second-chaos moment bound for one tested same-noise pair. -/
theorem IsCylindricalWiener.eLpNorm_centeredCylindricalPair_le
    (hW : IsCylindricalWiener 𝓕 P w) (a b : cylindricalIntervalClosure Y)
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun ω => hW.cylindricalIntegration a ω * hW.cylindricalIntegration b ω -
      inner ℝ a b) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (24 * p * (Real.sqrt 2 * (‖a‖ * ‖b‖))) := by
  let Z := hW.centeredPairLp a b
  have hZ : Z ∈ hW.secondChaos := hW.centeredPairLp_mem_secondChaos a b
  have hRep := hW.ae_centeredPairLp a b
  have hSq : ‖Z‖ ^ 2 ≤ 2 * (‖a‖ * ‖b‖) ^ 2 := by
    let F : Fin 4 → cylindricalIntervalClosure Y := ![a, b, a, b]
    have hCov := hW.abs_integral_centeredPair_mul_centeredPair_le F
    have hSq' : ‖Z‖ ^ 2 = ∫ ω,
        (hW.cylindricalIntegration a ω * hW.cylindricalIntegration b ω - inner ℝ a b) *
        (hW.cylindricalIntegration a ω * hW.cylindricalIntegration b ω - inner ℝ a b) ∂P := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hRep] with ω h
      change inner ℝ (Z ω) (Z ω) = _
      rw [h, RCLike.inner_apply, conj_trivial]
    rw [hSq']
    exact (le_abs_self _).trans (by simpa [F, pow_two] using hCov)
  have hNorm : ‖Z‖ ≤ Real.sqrt 2 * (‖a‖ * ‖b‖) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [eLpNorm_congr_ae hRep.symm]
  exact (hW.eLpNorm_le_of_mem_secondChaos hZ hp).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hNorm (by positivity)))

end CenteredProduct

section RowNorm

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem lintegral_enorm_sq_indicator_adjoint_le
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (t : ℝ) (u : Y) :
    let R := (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K z.1 z.2).adjoint u)
    (∫⁻ z : ℝ × Torus2, ‖R z‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal (‖u‖ ^ 2) * ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ) := by
  intro R
  let D := Ioc (0 : ℝ) t
  let c := ENNReal.ofReal (‖u‖ ^ 2)
  let F (s : ℝ) := ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ)
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  rw [Measure.volume_eq_prod]
  refine (lintegral_prod_le (fun z : ℝ × Torus2 => ‖R z‖ₑ ^ (2 : ℕ))).trans ?_
  calc
    _ ≤ ∫⁻ s, D.indicator (fun s => c * F s) s := by
      apply lintegral_mono
      intro s
      by_cases hs : s ∈ D
      · rw [indicator_of_mem hs, ← lintegral_const_mul' c _ hc]
        apply lintegral_mono
        intro y
        change ‖R (s, y)‖ₑ ^ (2 : ℕ) ≤ c * ‖K s y‖ₑ ^ (2 : ℕ)
        have ha : R (s, y) = (K s y).adjoint u :=
          indicator_of_mem (show (s, y) ∈ Prod.fst ⁻¹' D from hs) _
        rw [ha, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_pow (norm_nonneg _)]
        dsimp only [c]
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, mul_comm ‖u‖]
        apply ENNReal.ofReal_le_ofReal
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [ContinuousLinearMap.adjoint.norm_map] using (K s y).adjoint.le_opNorm u
      · rw [indicator_of_notMem hs]
        have hz (y : Torus2) : R (s, y) = 0 :=
          indicator_of_notMem (show (s, y) ∉ Prod.fst ⁻¹' D from hs) _
        simp only [hz, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, le_refl]
    _ = _ := by rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul' c _ hc]

private theorem norm_sq_closed_test_le
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (t : ℝ) (u : Y)
    (a : cylindricalIntervalClosure Y)
    (ha : (a : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K z.1 z.2).adjoint u))
    {C : ℝ} (hC : 0 ≤ C)
    (hK : (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal C) :
    ‖a‖ ^ 2 ≤ ‖u‖ ^ 2 * C := by
  let μ : Measure (ℝ × Torus2) := volume
  let f : Lp Y 2 μ := a
  let R := (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K z.1 z.2).adjoint u)
  have hR : AEStronglyMeasurable R μ := (Lp.aestronglyMeasurable f).congr ha
  have hF₂ : ‖f‖ₑ ^ (2 : ℕ) = ∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ) ∂μ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae ha,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hR,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R z‖ₑ 2
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hC)).1
  change ENNReal.ofReal (‖f‖ ^ 2) ≤ _
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hF₂, ENNReal.ofReal_mul (sq_nonneg _)]
  exact (lintegral_enorm_sq_indicator_adjoint_le K t u).trans (by gcongr)

private theorem memLp_cylindricalKernelRowOn_of_positiveSmooth_lintegral
    {K : ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Ioi 0 ×ˢ univ)) (t : ℝ)
    (hV : (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ)) < ∞)
    (j : Fin (Module.finrank ℝ Y)) :
    MemLp (cylindricalKernelRowOn K j 0 t) 2 (volume : Measure (ℝ × Torus2)) := by
  classical
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let Z := ℝ × Torus2
  let D : Set Z := Prod.fst ⁻¹' Ioc (0 : ℝ) t
  let b := stdOrthonormalBasis ℝ Y j
  have hC : ContinuousOn (fun z : Z => K z.1 z.2) (Ioi 0 ×ˢ univ) := by
    let π : (ℝ × (Fin 2 → ℝ)) → Z := Prod.map id torusProj
    have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
    apply continuousOn_iff_continuous_domRestrict.2
    apply (hπ.restrictPreimage (Ioi 0 ×ˢ univ)).continuous_comp_iff.1
    exact continuousOn_iff_continuous_domRestrict.1 hK
  have hEq : cylindricalKernelRow K j = fun z => (K z.1 z.2).adjoint b :=
    funext (cylindricalKernelRow_eq_adjoint K j)
  have hRow : ContinuousOn (cylindricalKernelRow K j) D := by
    rw [hEq]
    have hs : D ⊆ Ioi 0 ×ˢ (univ : Set Torus2) := fun _ h => ⟨h.1, mem_univ _⟩
    exact ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn
      (hC.mono hs)).clm_apply (continuousOn_const (c := b))
  have hR : Measurable (cylindricalKernelRowOn K j 0 t) :=
    hRow.measurable_piecewise continuousOn_const (measurableSet_Ioc.preimage measurable_fst)
  have hI := lintegral_enorm_sq_indicator_adjoint_le K t b
  have hI' : (∫⁻ z, ‖cylindricalKernelRowOn K j 0 t z‖ₑ ^ (2 : ℕ)) < ∞ := by
    rw [cylindricalKernelRowOn, hEq]
    exact hI.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV)
  apply memLp_iff.2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hR.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
  have he : (∫⁻ z, ‖cylindricalKernelRowOn K j 0 t z‖ₑ ^ (2 : ℝ)) =
      ∫⁻ z, ‖cylindricalKernelRowOn K j 0 t z‖ₑ ^ (2 : ℕ) :=
    lintegral_congr (fun z => by
      exact_mod_cast ENNReal.rpow_natCast ‖cylindricalKernelRowOn K j 0 t z‖ₑ 2)
  rw [he]
  exact hI'.ne

end RowNorm

section GradientRows

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem contDiffOn_lift_curvatureTerminalGradient_at
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {T t : ℝ} (ht : t ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (j : Fin 2) (x : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      curvatureTerminalGradientKernel S B q j z.1 (torusProj z.2) t x)
      (Ioo 0 t ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let X := Fin 2 → ℝ
  let Y := OneFormVal 𝔤
  let U : Set (ℝ × X × X) := Ioo 0 t ×ˢ univ
  let Q (a : ℝ × X × X) := q a.1 (torusProj a.2.1) t (torusProj a.2.2)
  let L (a : ℝ × X × X) : ℝ × X × ℝ × X := (a.1, a.2.1, t, a.2.2)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)))
  have hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q U :=
    hq.1.comp hL.contDiffOn (fun a ha => ⟨ha.1.1, ha.1.2, ht⟩)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  let b : ℝ × X × X := (0, 0, Pi.single j 1)
  let P (z : ℝ × X) : ℝ × X × X := (z.1, z.2, ξ)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hPar : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × X =>
      torusPartial j (q z.1 (torusProj z.2) t) (torusProj ξ)) (Ioo 0 t ×ˢ univ) := by
    have hF : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Q ∘ P) (Ioo 0 t ×ˢ univ) :=
      (hQ.fderiv_of_isOpen hU (by simp)).comp hP.contDiffOn (fun _ hz => ⟨hz.1, mem_univ _⟩)
    refine ((ContinuousLinearMap.apply ℝ (Y →L[ℝ] Y) b).contDiff.comp_contDiffOn hF).congr ?_
    intro z hz
    let f (v : X) : ℝ × X × X := (z.1, z.2, v)
    let A : X →L[ℝ] ℝ × X × X :=
      (0 : X →L[ℝ] ℝ).prod ((0 : X →L[ℝ] X).prod (ContinuousLinearMap.id ℝ X))
    have hf : HasFDerivAt f A ξ :=
      (hasFDerivAt_const z.1 ξ).prodMk ((hasFDerivAt_const z.2 ξ).prodMk (hasFDerivAt_id ξ))
    have hz' : f ξ ∈ U := ⟨hz.1, mem_univ _⟩
    have hd := ((hQ.differentiableOn (by simp) _ hz').differentiableAt
      (hU.mem_nhds hz')).hasFDerivAt.comp ξ hf
    change HasFDerivAt (q z.1 (torusProj z.2) t ∘ torusProj) _ ξ at hd
    change torusPartial j (q z.1 (torusProj z.2) t) (torusProj ξ) = fderiv ℝ Q (P z) b
    rw [torusPartial_torusProj hd.differentiableAt, hd.fderiv]
    rfl
  have hSlice : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × X =>
      q z.1 (torusProj z.2) t (torusProj ξ)) (Ioo 0 t ×ˢ univ) :=
    hQ.comp hP.contDiffOn (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have hConnection : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun _ : ℝ × X => oneFormKernelConnection S.bracket (B t) j (torusProj ξ))
      (Ioo (0 : ℝ) t ×ˢ univ) := contDiffOn_const
  exact hPar.add (hConnection.clm_comp hSlice)

private theorem contDiffOn_lagLocalizedCurvatureGradient_positive
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {T t : ℝ} (ht : t ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (j : Fin 2)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) (x : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
        ρ χ ε N t x z.1 (torusProj z.2)) (Ioi 0 ×ˢ univ) := by
  let X := Fin 2 → ℝ
  let Y := OneFormVal 𝔤
  let K := curvatureTerminalGradientKernel S B q j
  let J (z : ℝ × X) := lagLocalizedCovariantHeatKernel K ρ χ ε N t x z.1 (torusProj z.2)
  let δ := (N ^ 2)⁻¹ / 32
  let A : Set (ℝ × X) := Ioo 0 t ×ˢ univ
  let D : Set (ℝ × X) := Ioi (t - δ) ×ˢ univ
  have hn : 0 < N ^ 2 := pow_pos hN 2
  have hδ : 0 < δ := div_pos (inv_pos.2 hn) (by norm_num)
  have hρ' : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
    hρ.1.comp (contDiff_const.mul contDiff_id)
  have hLag : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × X => t - z.1) :=
    contDiff_const.sub contDiff_fst
  have hCoeff : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × X =>
      rhoEps ρ ε (t - z.1) * χ (N ^ 2 * (t - z.1))) :=
    (hρ'.comp hLag).mul (hχ.comp (contDiff_const.mul hLag))
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) J A :=
    hCoeff.contDiffOn.smul (contDiffOn_lift_curvatureTerminalGradient_at S ht hq j x)
  have hD : ContDiffOn ℝ (⊤ : ℕ∞) J D := by
    refine (contDiffOn_const (c := (0 : Y →L[ℝ] Y))).congr ?_
    intro z hz
    have hδ' : N ^ 2 * δ = 1 / 32 := by
      dsimp only [δ]
      rw [← mul_div_assoc, mul_inv_cancel₀ hn.ne']
    have hs : t - z.1 < δ := by
      have h' : t - δ < z.1 := hz.1
      linarith only [h']
    have hsmall : N ^ 2 * (t - z.1) < 1 / 16 :=
      (mul_lt_mul_of_pos_left hs hn).trans (by rw [hδ']; norm_num)
    exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x z.1
      (torusProj z.2) (fun h => (not_le_of_gt hsmall) h.1)
  refine (hA.union_of_isOpen hD (isOpen_Ioo.prod isOpen_univ)
    (isOpen_Ioi.prod isOpen_univ)).mono ?_
  intro z hz
  by_cases h : z.1 < t
  · exact Or.inl ⟨⟨hz.1, h⟩, mem_univ _⟩
  · exact Or.inr ⟨(sub_lt_self _ hδ).trans_le (le_of_not_gt h), mem_univ _⟩

private theorem exists_closed_lagLocalizedCurvatureGradient_inputs_of_lintegral
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {T t : ℝ}
    (ht₀ : 0 ≤ t) (ht : t ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (j : Fin 2)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) (x : Torus2) :
    let K := lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
      ρ χ ε N t x
    (∫⁻ r in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K r y‖ₑ ^ (2 : ℕ)) < ∞ →
      ∃ F : Fin (Module.finrank ℝ (OneFormVal 𝔤)) → cylindricalIntervalClosure (OneFormVal 𝔤),
        ∀ i, (F i : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn K i 0 t := by
  intro K hV
  by_cases ht' : 0 < t
  · let t' : ℝ≥0 := ⟨t, ht₀⟩
    have hp : 0 < t' := NNReal.coe_pos.1 ht'
    have hK := contDiffOn_lagLocalizedCurvatureGradient_positive S ht hq j hρ hχ hSupp ε hN x
    have hSmooth : KernelSmoothOnPositiveTails K t' :=
      fun _ hr => ⟨Ioi 0, isOpen_Ioi, fun _ h => hr.1.trans_le h.1, hK⟩
    let hLp i := memLp_cylindricalKernelRowOn_of_positiveSmooth_lintegral hK.continuousOn t hV i
    exact ⟨fun i => cylindricalKernelInitialInput hp hSmooth (hLp i), fun i => (hLp i).coeFn_toLp⟩
  · have hzero : t = 0 := le_antisymm (le_of_not_gt ht') ht₀
    refine ⟨fun _ => 0, fun i => ?_⟩
    rw [show cylindricalKernelRowOn K i 0 t = 0 by
      simp only [hzero, cylindricalKernelRowOn, Ioc_self, preimage_empty, indicator_empty,
        Pi.zero_def]]
    exact Lp.coeFn_zero (E := OneFormVal 𝔤) (p := 2) (μ := (volume : Measure (ℝ × Torus2)))

/-- The time-space matrix rows of a fixed localized curvature derivative
lie in the actual cylindrical integration domain. -/
theorem IsInitialClassFlow.exists_closed_lagLocalizedCurvatureGradient_inputs_at
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (j : Fin 2)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Torus2) :
    ∃ F : Fin (Module.finrank ℝ (OneFormVal 𝔤)) → cylindricalIntervalClosure (OneFormVal 𝔤),
      ∀ i, (F i : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel
          (curvatureTerminalGradientKernel S B q j) ρ χ ε N t x) i 0 t := by
  obtain ⟨_, _, _, _, _, hVar⟩ :=
    hI.exists_lintegral_sq_lagLocalizedCurvatureGradient_le hκ hT hq
  have h := hVar hρ hχ hSupp ε hN t ht j x
  exact exists_closed_lagLocalizedCurvatureGradient_inputs_of_lintegral S ht.1 ht.2
    hq j hρ hχsmooth hSupp ε hN x (h.trans_lt ENNReal.ofReal_lt_top)

end GradientRows

section WickMoments

open Proofs

variable {n : ℕ} {𝔤 V Ω : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- The actual Duhamel derivative and the localized curvature derivative
have a centered product of order `p * N₂ / max M N₁` for every real
`p ≥ 1`. The estimates apply to arbitrary fixed scalar tests of the two
one-form outputs. -/
theorem IsInitialClassFlow.exists_lagLocalized_derivativeDuhamel_wick_eLpNorm_le
    (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {p₀ : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} (hp₀ : IsCovHeatKernel S.bracket T B p₀)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let α := (1 + κ) / 2
    let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
    let H := T ^ (1 - α) / (1 - α)
    ∃ A C₀ : ℝ, 0 < A ∧ 0 < C₀ ∧ ∃ C D : ℝ≥0,
      (∀ {s t : ℝ}, 0 < s → s < t → t ≤ T →
        (∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖) ≤
          L * (C : ℝ) * H ∧
        0 ≤ weightedCurvatureGradient01L1 S S.bracket B s t ∧
        weightedCurvatureGradient01L1 S S.bracket B s t ≤ L * (D : ℝ) * H) ∧
      ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {M N₁ N₂ : ℝ}, 0 < M → 0 < N₁ → 0 < N₂ →
        ∀ t ∈ Icc 0 T, ∀ (x : Torus2) (k j : Fin 2) (u v : OneFormVal 𝔤),
        let K₁ (r : ℝ) (y : Torus2) :=
          derivativeDuhamelCurvatureKernel S B p₀ q k ρ χ ε M N₁ r y t x
        let K₂ := lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
          ρ χ ε N₂ t x
        let G := C₀ * Real.exp (4 * (L * (C : ℝ) * H)) * (1 + (L * (D : ℝ) * H) ^ 2)
        ∃ a b : cylindricalIntervalClosure (OneFormVal 𝔤),
          ((a : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K₁ z.1 z.2).adjoint u)) ∧
          ((b : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K₂ z.1 z.2).adjoint v)) ∧
          let Z (ω : Ω) := hW.cylindricalIntegration a ω * hW.cylindricalIntegration b ω -
            ∫ ω', hW.cylindricalIntegration a ω' * hW.cylindricalIntegration b ω' ∂P
          ∀ {p : ℝ}, 1 ≤ p →
            MemLp Z (ENNReal.ofReal p) P ∧
            eLpNorm Z (ENNReal.ofReal p) P ≤ ENNReal.ofReal
              (24 * p * Real.sqrt 2 * Real.sqrt A * Real.sqrt G * (N₂ / max M N₁) *
                ‖u‖ * ‖v‖) := by
  intro α L H
  obtain ⟨A, hA, hDuhamel⟩ := hI.exists_lintegral_sq_derivativeDuhamelCurvatureKernel_le
    hκ hT hp₀ hq
  obtain ⟨C₀, hC₀, C, D, hLoss, hGradient⟩ :=
    hI.exists_lintegral_sq_lagLocalizedCurvatureGradient_le hκ hT hq
  refine ⟨A, C₀, hA, hC₀, C, D, hLoss, ?_⟩
  intro ρ χ hρ hχs hχ hSupp ε M N₁ N₂ hM hN₁ hN₂ t ht x k j u v K₁ K₂ G
  have hV₂ := hGradient hρ hχ hSupp ε hN₂ t ht j x
  obtain ⟨a, ha⟩ := hI.exists_closed_derivativeDuhamel_test hκ hT hp₀ hq hρ hχs
    hχ hSupp k ε hM hN₁ ht x u
  obtain ⟨F, hF⟩ := exists_closed_lagLocalizedCurvatureGradient_inputs_of_lintegral
    S ht.1 ht.2 hq j hρ hχs hSupp ε hN₂ x (hV₂.trans_lt ENNReal.ofReal_lt_top)
  let b := cylindricalVectorTest F (innerSL ℝ v)
  have hb := ae_cylindricalVectorTest_eq_adjoint K₂ 0 t F v hF
  refine ⟨a, b, ha, hb, ?_⟩
  intro Z p hp
  have hMax : 0 < max M N₁ := hM.trans_le (le_max_left _ _)
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have h₁ := norm_sq_closed_test_le K₁ t u a ha
    (mul_nonneg hA.le (inv_nonneg.2 (sq_nonneg (max M N₁))))
    (hDuhamel k hρ hχ hSupp ε hM hN₁ t ht x)
  have h₂ := norm_sq_closed_test_le K₂ t v b hb (mul_nonneg hG (sq_nonneg N₂)) hV₂
  have ha' : ‖a‖ ≤ ‖u‖ * (Real.sqrt A / max M N₁) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [mul_pow, div_pow, Real.sq_sqrt hA.le, div_eq_mul_inv]
    exact h₁
  have hb' : ‖b‖ ≤ ‖v‖ * (Real.sqrt G * N₂) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [mul_pow, mul_pow, Real.sq_sqrt hG]
    exact h₂
  have he (ω : Ω) : Z ω = hW.cylindricalIntegration a ω * hW.cylindricalIntegration b ω -
      inner ℝ a b := by
    dsimp only [Z]
    rw [hW.integral_mul_cylindricalIntegration]
  have hLp : eLpNorm Z (ENNReal.ofReal p) P ≤ ENNReal.ofReal
      (24 * p * Real.sqrt 2 * Real.sqrt A * Real.sqrt G * (N₂ / max M N₁) * ‖u‖ * ‖v‖) := by
    rw [eLpNorm_congr_ae (ae_of_all _ he)]
    apply (hW.eLpNorm_centeredCylindricalPair_le a b hp).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 24 * p * (Real.sqrt 2 *
          ((‖u‖ * (Real.sqrt A / max M N₁)) * (‖v‖ * (Real.sqrt G * N₂)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul ha' hb' (norm_nonneg _) (by positivity)) (Real.sqrt_nonneg _)) (by positivity)
      _ = _ := by ring
  exact ⟨memLp_iff.2 (hLp.trans_lt ENNReal.ofReal_lt_top), hLp⟩

end WickMoments

end YangMillsGlobal
