module

public import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion
public import YangMillsGlobal.Frozen.SYMHEps.NoiseHiggs

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Probability.Independence.Basic
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeL1Smoothing
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison

/-!
# The time-localized linear Higgs stochastic integral

The Higgs component of the product noise has the cylindrical Wiener
law on the same filtered probability space. The scalar covariant
kernel acts on that component.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

section Noise

variable {𝔤 V Ω : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The frozen Higgs projection is a cylindrical Wiener process
with respect to the original filtration and probability measure. -/
theorem IsCylindricalWiener.noiseHiggs (hW : IsCylindricalWiener 𝓕 P w) :
    IsCylindricalWiener 𝓕 P (fun ω t => YangMillsGlobal.noiseHiggs (w ω t)) := by
  let π : NoiseSpace 𝔤 V →ₗ[ℝ] V := WithLp.sndₗ 2 ℝ (OneFormVal 𝔤) V
  let I : V →ₗ[ℝ] NoiseSpace 𝔤 V :=
    (WithLp.linearEquiv 2 ℝ (OneFormVal 𝔤 × V)).symm.toLinearMap.comp
      (LinearMap.inr ℝ (OneFormVal 𝔤) V)
  have hI (v : V) : I v = WithLp.toLp 2 ((0 : OneFormVal 𝔤), v) := rfl
  have hπ (d : TestDual (NoiseSpace 𝔤 V)) (φ : testFunctions) :
      YangMillsGlobal.noiseHiggs d φ = π (d φ) := rfl
  have hCont : Continuous π := WithLp.continuous_snd 2 (OneFormVal 𝔤) V
  let : MeasurableSpace (NoiseSpace 𝔤 V) := borel (NoiseSpace 𝔤 V)
  let : BorelSpace (NoiseSpace 𝔤 V) := ⟨rfl⟩
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  have hMeas : Measurable π := hCont.measurable
  constructor
  · intro ω T
    obtain ⟨k, C, hC⟩ := hW.isDistribution ω T
    exact ⟨k, C, fun t ht φ => (WithLp.norm_snd_le (OneFormVal 𝔤) (w ω t φ)).trans
      (hC t ht φ)⟩
  · intro ω
    ext φ
    simp only [hπ, hW.zero, LinearMap.zero_apply, map_zero]
  · intro ω φ
    simpa only [hπ, Function.comp_def] using hCont.comp (hW.continuous ω φ)
  · intro t φ
    simpa only [hπ, Function.comp_def] using hMeas.comp (hW.adapted t φ)
  · intro s t hst m φ v
    have hpair (x : NoiseSpace 𝔤 V) (y : V) :
        inner ℝ (π x) y = inner ℝ x (I y) := by
      rw [hI, WithLp.prod_inner_apply]
      simp [π]
    simp_rw [hπ, ← map_sub, hpair]
    rw [hW.gaussian s t hst]
    congr 3
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hsum : (∑ i, (φ i : Torus2 → ℝ) x • I (v i)) =
        I (∑ i, (φ i : Torus2 → ℝ) x • v i) := by
      simp only [map_sum, map_smul]
    change ‖∑ i, (φ i : Torus2 → ℝ) x • I (v i)‖ ^ 2 =
      ‖∑ i, (φ i : Torus2 → ℝ) x • v i‖ ^ 2
    rw [hsum, hI, WithLp.norm_toLp_snd]
  · intro s t hst
    apply indep_of_indep_of_le_left (hW.indep s t hst)
    refine iSup_le fun φ => ?_
    let m (ψ : testFunctions) : MeasurableSpace Ω :=
      (borel (NoiseSpace 𝔤 V)).comap (fun ω => w ω t ψ - w ω s ψ)
    have hφ : Measurable[⨆ ψ, m ψ, borel (NoiseSpace 𝔤 V)]
        (fun ω => w ω t φ - w ω s φ) :=
      measurable_iff_comap_le.2 (le_iSup m φ)
    refine measurable_iff_comap_le.1 ?_
    simpa only [hπ, ← map_sub, Function.comp_def] using hMeas.comp hφ

end Noise
section ClosedRows

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem norm_sq_closedKernelRow_le [FiniteDimensional ℝ Y]
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {t U : ℝ}
    (hU : 0 ≤ U) {F : cylindricalIntervalClosure Y}
    (hF : (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j 0 t)
    (hvar : (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ 2) ≤
      ENNReal.ofReal U) :
    ‖F‖ ^ 2 ≤ U := by
  let μ : Measure (ℝ × Torus2) := volume
  let f : Lp Y 2 μ := F
  let R := cylindricalKernelRowOn K j 0 t
  have hR : AEStronglyMeasurable R μ := (Lp.aestronglyMeasurable f).congr hF
  have hF₂ : ‖f‖ₑ ^ (2 : ℕ) = ∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ) ∂μ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hF,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hR,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R z‖ₑ 2
  have hm : μ = (volume : Measure ℝ).prod (volume : Measure Torus2) :=
    Measure.volume_eq_prod _ _
  have hProd : AEMeasurable (fun z => ‖R z‖ₑ ^ (2 : ℕ))
      ((volume : Measure ℝ).prod (volume : Measure Torus2)) := by
    rw [← hm]
    exact (hR.enorm : AEMeasurable (fun z => ‖R z‖ₑ) μ).pow_const _
  have hpt (s : ℝ) :
      (∫⁻ y : Torus2, ‖R (s, y)‖ₑ ^ (2 : ℕ)) ≤
        (Ioc (0 : ℝ) t).indicator (fun s => ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ)) s := by
    by_cases hs : s ∈ Ioc (0 : ℝ) t
    · rw [indicator_of_mem hs]
      apply lintegral_mono
      intro y
      change ‖(Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator
        (cylindricalKernelRow K j) (s, y)‖ₑ ^ 2 ≤ _
      rw [indicator_of_mem (show (s, y) ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hs)]
      have hn : ‖cylindricalKernelRow K j (s, y)‖ ≤ ‖K s y‖ := by
        rw [cylindricalKernelRow_eq_adjoint]
        calc
          _ ≤ ‖(K s y).adjoint‖ * ‖stdOrthonormalBasis ℝ Y j‖ :=
            (K s y).adjoint.le_opNorm _
          _ = _ := by rw [ContinuousLinearMap.adjoint.norm_map,
            (stdOrthonormalBasis ℝ Y).norm_eq_one j, mul_one]
      exact pow_le_pow_left' (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hn) 2
    · rw [indicator_of_notMem hs]
      have hzero (y : Torus2) : R (s, y) = 0 :=
        indicator_of_notMem (show (s, y) ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hs) _
      simp only [hzero, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, le_refl]
  have hbound : ‖f‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal U := by
    rw [hF₂, hm, lintegral_prod _ hProd]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_indicator measurableSet_Ioc]
    exact hvar
  apply (ENNReal.ofReal_le_ofReal_iff hU).1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact hbound

private theorem norm_lagLocalizedCovariantHeatKernel_le
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (ε N t s : ℝ) (hst : s ≤ t) (x y : Torus2) :
    ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y‖ ≤ ‖K s y t x‖ := by
  have hr : rhoEps ρ ε (t - s) ∈ Icc (0 : ℝ) 1 :=
    hρ.2.1 _ (by
      rw [zpow_neg, zpow_ofNat]
      exact mul_nonneg (inv_nonneg.2 (sq_nonneg ε)) (sub_nonneg.2 hst))
  have hc := hχ (N ^ 2 * (t - s)) (mul_nonneg (sq_nonneg N) (sub_nonneg.2 hst))
  rw [lagLocalizedCovariantHeatKernel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hr.1 hc.1)]
  have hmul : rhoEps ρ ε (t - s) * χ (N ^ 2 * (t - s)) ≤ 1 := calc
    _ ≤ 1 * χ (N ^ 2 * (t - s)) := mul_le_mul_of_nonneg_right hr.2 hc.1
    _ ≤ 1 := by simpa only [one_mul] using hc.2
  exact mul_le_of_le_one_left (norm_nonneg _) hmul

variable [FiniteDimensional ℝ Y]

private theorem kernelSmoothOnPositiveTails_lagLocalizedCovariantHeatKernel
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : IsFundamentalSolOn L T K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) (x : Torus2) :
    KernelSmoothOnPositiveTails (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) t := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let X := Fin 2 → ℝ
  let δ := (N ^ 2)⁻¹ / 32
  let A : Set (ℝ × X) := Ioo 0 (t : ℝ) ×ˢ univ
  let B : Set (ℝ × X) := Ioi ((t : ℝ) - δ) ×ˢ univ
  let J (z : ℝ × X) := lagLocalizedCovariantHeatKernel K ρ χ ε N t
    (torusProj ξ) z.1 (torusProj z.2)
  have hn : 0 < N ^ 2 := pow_pos hN _
  have hδ : 0 < δ := div_pos (inv_pos.2 hn) (by norm_num)
  have hS : Ioi (0 : ℝ) ×ˢ (univ : Set X) ⊆ A ∪ B := by
    intro z hz
    by_cases h : z.1 < (t : ℝ)
    · exact Or.inl ⟨⟨hz.1, h⟩, mem_univ _⟩
    · exact Or.inr ⟨(sub_lt_self _ hδ).trans_le (le_of_not_gt h), mem_univ _⟩
  have htρ : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
    hρ.1.comp (contDiff_const.mul contDiff_id)
  have hlag : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × X => (t : ℝ) - z.1) :=
    contDiff_const.sub contDiff_fst
  have hcoeff : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × X =>
      rhoEps ρ ε ((t : ℝ) - z.1) * χ (N ^ 2 * ((t : ℝ) - z.1))) :=
    (htρ.comp hlag).mul (hχ.comp (contDiff_const.mul hlag))
  let g (z : ℝ × X) : ℝ × X × ℝ × X := (z.1, z.2, t, ξ)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hraw := hK.1.comp (s := A) hg.contDiffOn
    (fun _ hz => ⟨hz.1.1, hz.1.2, ht⟩)
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) J A := hcoeff.contDiffOn.smul hraw
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) J B := by
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℝ × X => (0 : Y →L[ℝ] Y)) B :=
      contDiffOn_const
    refine hc.congr ?_
    intro z hz
    have hδ' : N ^ 2 * δ = 1 / 32 := by
      dsimp only [δ]
      rw [← mul_div_assoc, mul_inv_cancel₀ hn.ne']
    have hs : (t : ℝ) - z.1 < δ := by
      have hl : (t : ℝ) - δ < z.1 := hz.1
      linarith
    have hsmall : N ^ 2 * ((t : ℝ) - z.1) < 1 / 16 := by
      calc
        _ < N ^ 2 * δ := mul_lt_mul_of_pos_left hs hn
        _ < _ := by rw [hδ']; norm_num
    exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t (torusProj ξ)
      z.1 (torusProj z.2) fun h => (not_le_of_gt hsmall) h.1
  intro r hr
  exact ⟨Ioi 0, isOpen_Ioi, fun _ hu => hr.1.trans_le hu.1,
    (hA.union_of_isOpen hB (isOpen_Ioo.prod isOpen_univ)
      (isOpen_Ioi.prod isOpen_univ)).mono hS⟩

private theorem continuous_terminal_lagLocalizedKernelRow
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) (x : Torus2) (j : Fin (Module.finrank ℝ Y))
    (z : ℝ × Torus2) :
    Continuous (fun t : Icc (0 : ℝ) T => cylindricalKernelRowOn
      (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) j 0 t z) := by
  let X := Icc (0 : ℝ) T
  let f (t : X) :=
    cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) j 0 t z
  by_cases hz : 0 < z.1
  · obtain ⟨ξ, hξ⟩ := torusProj_surjective x
    obtain ⟨η, hη⟩ := torusProj_surjective z.2
    let δ := (N ^ 2)⁻¹ / 32
    have hn : 0 < N ^ 2 := pow_pos hN _
    have hδ : 0 < δ := div_pos (inv_pos.2 hn) (by norm_num)
    let A : Set X := Subtype.val ⁻¹' Ioi z.1
    let B : Set X := Subtype.val ⁻¹' Iio (z.1 + δ)
    have hA : IsOpen A := isOpen_Ioi.preimage continuous_subtype_val
    have hB : IsOpen B := isOpen_Iio.preimage continuous_subtype_val
    have hU : A ∪ B = univ := by
      apply eq_univ_of_forall
      intro t
      by_cases h : z.1 < (t : ℝ)
      · exact Or.inl h
      · exact Or.inr ((le_of_not_gt h).trans_lt (lt_add_of_pos_right _ hδ))
    let g (t : X) : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (z.1, η, t, ξ)
    have hg : Continuous g := continuous_const.prodMk
      (continuous_const.prodMk (continuous_subtype_val.prodMk continuous_const))
    have hBase : ContinuousOn (fun t : X => K z.1 z.2 t x) A := by
      rw [← hξ, ← hη]
      exact hK.1.continuousOn.comp hg.continuousOn fun t ht => ⟨hz, ht, t.2.2⟩
    have hLag : Continuous (fun t : X => (t : ℝ) - z.1) :=
      continuous_subtype_val.sub continuous_const
    have hRho : Continuous (rhoEps ρ ε) :=
      hρ.1.continuous.comp (continuous_const.mul continuous_id)
    have hCoeff : Continuous (fun t : X => rhoEps ρ ε ((t : ℝ) - z.1) *
        χ (N ^ 2 * ((t : ℝ) - z.1))) :=
      (hRho.comp hLag).mul (hχ.continuous.comp (continuous_const.mul hLag))
    have hOp : ContinuousOn
        (fun t : X => lagLocalizedCovariantHeatKernel K ρ χ ε N t x z.1 z.2) A :=
      hCoeff.continuousOn.smul hBase
    have hAdj := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Y) (F := Y)).continuous
      |>.comp_continuousOn hOp
    have h₁ : ContinuousOn f A := by
      refine (hAdj.clm_apply (continuousOn_const (c := stdOrthonormalBasis ℝ Y j))).congr ?_
      intro t ht
      have hm : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) := ⟨hz, ht.le⟩
      change (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
        (cylindricalKernelRow (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) j) z = _
      rw [indicator_of_mem hm, cylindricalKernelRow_eq_adjoint]
      rfl
    have h₂ : ContinuousOn f B := by
      refine (continuousOn_const (c := (0 : Y))).congr ?_
      intro t ht
      have hd : N ^ 2 * δ = 1 / 32 := by
        dsimp only [δ]
        rw [← mul_div_assoc, mul_inv_cancel₀ hn.ne']
      have hs : (t : ℝ) - z.1 < δ := by have hh : (t : ℝ) < z.1 + δ := ht; linarith
      have hsmall : N ^ 2 * ((t : ℝ) - z.1) < 1 / 16 :=
        (mul_lt_mul_of_pos_left hs hn).trans (by rw [hd]; norm_num)
      have hzero := lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x
        z.1 z.2 (fun h => (not_le_of_gt hsmall) h.1)
      change (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
        (cylindricalKernelRow (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) j) z = 0
      by_cases h : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)
      · rw [indicator_of_mem h, cylindricalKernelRow_eq_adjoint, hzero]
        simp
      · exact indicator_of_notMem h _
    exact continuousOn_univ.mp (hU ▸ h₁.union_of_isOpen h₂ hA hB)
  · have h : f = fun _ => 0 := by
      funext t
      exact indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) from
        fun h => hz h.1) _
    change Continuous f
    rw [h]
    exact continuous_const

private theorem continuous_lagLocalized_closedRows
    {T : ℝ} {K : Icc (0 : ℝ) T → ℝ → Torus2 → Y →L[ℝ] Y}
    {j : Fin (Module.finrank ℝ Y)}
    (F : Icc (0 : ℝ) T → cylindricalIntervalClosure Y)
    (hF : ∀ t, (F t : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K t) j 0 t)
    (C : ℝ≥0)
    (hC : ∀ (t : Icc (0 : ℝ) T) s, s ∈ Ioc (0 : ℝ) (t : ℝ) →
      ∀ y, ‖K t s y‖ ≤ (C : ℝ))
    (hCont : ∀ z : ℝ × Torus2,
      Continuous (fun t : Icc (0 : ℝ) T => cylindricalKernelRowOn (K t) j 0 t z)) :
    Continuous F := by
  let μ : Measure (ℝ × Torus2) := volume
  let f (t : Icc (0 : ℝ) T) : Lp Y 2 μ := F t
  let R (t : Icc (0 : ℝ) T) := cylindricalKernelRowOn (K t) j 0 t
  let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) T
  have hA : MeasurableSet A := measurableSet_Ioc.preimage measurable_fst
  let D := A.indicator (fun _ => ENNReal.ofReal ((2 * (C : ℝ)) ^ 2))
  have hz (t : Icc (0 : ℝ) T) (z : ℝ × Torus2) (hn : z ∉ A) : R t z = 0 := by
    have hn' : z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) :=
      fun hm => hn ⟨hm.1, hm.2.trans t.2.2⟩
    exact indicator_of_notMem hn' _
  have hM (t : Icc (0 : ℝ) T) (z : ℝ × Torus2) : ‖R t z‖ ≤ (C : ℝ) := by
    change ‖(Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
      (cylindricalKernelRow (K t) j) z‖ ≤ _
    by_cases h : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)
    · rw [indicator_of_mem h, cylindricalKernelRow_eq_adjoint]
      calc
        _ ≤ ‖(K t z.1 z.2).adjoint‖ * ‖stdOrthonormalBasis ℝ Y j‖ :=
          (K t z.1 z.2).adjoint.le_opNorm _
        _ = ‖K t z.1 z.2‖ := by rw [ContinuousLinearMap.adjoint.norm_map,
          (stdOrthonormalBasis ℝ Y).norm_eq_one j, mul_one]
        _ ≤ _ := hC t z.1 h z.2
    · rw [indicator_of_notMem h, norm_zero]
      exact C.coe_nonneg
  have hFin : (∫⁻ z, D z ∂μ) ≠ ∞ := by
    have hμ : μ A ≠ ∞ := by
      have he : A = Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2) := by
        ext z
        simp [A]
      change (volume : Measure (ℝ × Torus2)) A ≠ ∞
      rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    change (∫⁻ z, A.indicator (fun _ => ENNReal.ofReal ((2 * (C : ℝ)) ^ 2)) z ∂μ) ≠ ∞
    rw [lintegral_indicator_const hA]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ
  apply continuous_induced_rng.2
  change Continuous f
  apply continuous_iff_continuousAt.2
  intro t
  change Tendsto f (𝓝 t) (𝓝 (f t))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm' f (f t)]
  have hMeas (u : Icc (0 : ℝ) T) : AEStronglyMeasurable (R u - R t) μ :=
    ((Lp.aestronglyMeasurable (f u)).congr (hF u)).sub
      ((Lp.aestronglyMeasurable (f t)).congr (hF t))
  let g (u : Icc (0 : ℝ) T) (z : ℝ × Torus2) := ‖R u z - R t z‖ₑ ^ (2 : ℕ)
  have hlim : Tendsto (fun u => ∫⁻ z, g u z ∂μ) (𝓝 t) (𝓝 0) := by
    rw [← lintegral_zero (α := ℝ × Torus2) (μ := μ)]
    apply tendsto_lintegral_filter_of_dominated_convergence' D ?_ ?_ hFin ?_
    · exact Eventually.of_forall fun u =>
        (show AEMeasurable (fun z => ‖(R u - R t) z‖ₑ) μ from (hMeas u).enorm).pow_const _
    · refine Eventually.of_forall fun u => ae_of_all _ fun z => ?_
      by_cases h : z ∈ A
      · change ‖R u z - R t z‖ₑ ^ (2 : ℕ) ≤ A.indicator
          (fun _ => ENNReal.ofReal ((2 * (C : ℝ)) ^ 2)) z
        rw [indicator_of_mem h, ENNReal.ofReal_pow (by positivity)]
        refine pow_le_pow_left' (b := ENNReal.ofReal (2 * (C : ℝ))) ?_ 2
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        exact (norm_sub_le _ _).trans (by linarith [hM u z, hM t z])
      · simp only [g, hz u z h, hz t z h, sub_zero, enorm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0), zero_le]
    · refine ae_of_all _ fun z => ?_
      have hp (s : ℝ≥0∞) : s ^ (2 : ℝ) = s ^ (2 : ℕ) := by
        exact_mod_cast ENNReal.rpow_natCast s 2
      have hc : Continuous (fun u : Icc (0 : ℝ) T => ‖R u z - R t z‖ₑ ^ (2 : ℝ)) :=
        (ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp
          ((hCont z).sub (continuous_const (y := R t z))).enorm
      simpa only [g, sub_self, enorm_zero, hp,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using hc.tendsto t
  have hnorm (u : Icc (0 : ℝ) T) :
      eLpNorm (⇑(f u) - ⇑(f t)) 2 μ = (∫⁻ z, g u z ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_congr_ae ((hF u).sub (hF t)),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hMeas u),
      ENNReal.toReal_ofNat]
    simp only [g, Pi.sub_apply]
    congr 1
    exact lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R u z - R t z‖ₑ 2
  simp_rw [hnorm]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    (((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim)

end ClosedRows

section Higgs

variable {n : ℕ} {𝔤 V Ω : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
  {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
  {B : ℝ → Torus2 → OneFormVal 𝔤}
  {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}

private theorem contDiff_higgsBackground_slice (hI : IsInitialClassFlow S κ T A₀ B)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T) : ContDiff ℝ 1 (B s ∘ torusProj) := by
  have hf : ContDiff ℝ 1 (fun x : Fin 2 → ℝ => (s, x)) :=
    contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.mp ((hI.1.2.1.1.of_le (by simp)).comp hf.contDiffOn
    (fun _ _ => ⟨hs, mem_univ _⟩))

private theorem exists_norm_lagLocalizedHiggs_le
    (hI : IsInitialClassFlow S κ T A₀ B) (hT : T ≤ 1)
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε N : ℝ) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Ioc (0 : ℝ) t, ∀ x y,
      ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y‖ ≤ (M : ℝ) := by
  obtain ⟨C, hC, hSup⟩ := exists_norm_torusHeatKernel_le_small
  refine ⟨⟨C * (16 * N ^ 2), by positivity⟩, fun t ht s hs x y => ?_⟩
  by_cases hband : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
  · have hlag : 0 < t - s := by
      by_contra! h
      exact (not_le_of_gt (by norm_num : 0 < (1 / 16 : ℝ)))
        (hband.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) h))
    have hlag₁ : t - s ≤ 1 := (sub_le_self _ hs.1.le).trans (ht.2.trans hT)
    have hInv : (t - s)⁻¹ ≤ 16 * N ^ 2 := by
      rw [← one_div]
      exact (div_le_iff₀ hlag).2 (by nlinarith [hband.1])
    calc
      _ ≤ ‖K s y t x‖ := norm_lagLocalizedCovariantHeatKernel_le K hρ hχ ε N t s hs.2 x y
      _ ≤ torusHeatKernel (t - s) (x - y) :=
        Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew _ S.inner_rhoStar_left
          hK hs.1 (sub_pos.1 hlag) ht.2
          (fun _ hr => contDiff_higgsBackground_slice hI ⟨hs.1.trans hr.1, hr.2.le.trans ht.2⟩)
          y x
      _ ≤ C * (16 * N ^ 2) :=
        (le_abs_self _).trans ((hSup _ hlag hlag₁ _).trans
          (mul_le_mul_of_nonneg_left hInv hC))
  · rw [lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x s y hband,
      norm_zero]
    exact NNReal.coe_nonneg _

/-- The operator kernel of a localized Higgs band has a uniform squared row bound. -/
theorem IsInitialClassFlow.exists_lintegral_sq_lagLocalizedHiggs_le
    (hI : IsInitialClassFlow S κ T A₀ B) (hT : T ≤ 1)
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
      (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ {ε N : ℝ}, 0 < ε → 0 < N → ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
        ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y‖ₑ ^ 2) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hDiff⟩ := IsCovHeatKernel.exists_lintegral_sq_sub_lagLocalized_le
    ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) S.inner_rhoStar_left hT hK
      (fun _ hs => contDiff_higgsBackground_slice hI hs)
  refine ⟨C * 256, by positivity, ?_⟩
  intro ρ χ hρ hχ hSupp ε N hε hN t ht x
  let l := max ((N ^ 2)⁻¹ / 16) (min (ε ^ 2) ((1 : ℝ) ^ 2))
  let u := min (16 * (N ^ 2)⁻¹) (2 * max (ε ^ 2) ((1 : ℝ) ^ 2))
  have hl₀ : 0 < (N ^ 2)⁻¹ / 16 := by positivity
  have hl' : (N ^ 2)⁻¹ / 16 ≤ l := le_max_left _ _
  have hl : 0 < l := hl₀.trans_le hl'
  have hu : u ≤ 16 * (N ^ 2)⁻¹ := min_le_left _ _
  have hw : max 0 (u - l) ≤ 16 * (N ^ 2)⁻¹ := max_le (by positivity) (by linarith)
  have hRatio : max 0 (u - l) / l ≤ 256 := by
    apply (div_le_iff₀ hl).2
    linarith only [hw, hl']
  have hZero (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) (y : Torus2) :
      lagLocalizedCovariantHeatKernel K ρ χ 1 N t x s y = 0 := by
    have hLag : t - s ∈ Icc (0 : ℝ) ((1 : ℝ) ^ 2) :=
      ⟨sub_nonneg.2 hs.2, by simpa only [one_pow] using
        ((sub_le_self t hs.1.le).trans (ht.2.trans hT))⟩
    simp only [lagLocalizedCovariantHeatKernel,
      rhoEps_eq_zero_of_mem_Icc_lag hρ zero_lt_one hLag, zero_mul, zero_smul]
  calc
    _ = ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
        ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y -
          lagLocalizedCovariantHeatKernel K ρ χ 1 N t x s y‖ₑ ^ 2 := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with s hs
      exact lintegral_congr fun y => by rw [hZero s hs y, sub_zero]
    _ ≤ ENNReal.ofReal (C * (max 0 (u - l) / l)) :=
      hDiff hρ hρ hχ hSupp hε zero_lt_one hN t ht.2 x
    _ ≤ ENNReal.ofReal (C * 256) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRatio hC.le)

/-- The deterministic Higgs band rows are continuous in the terminal time and their
cylindrical integrals give the pathwise lower-cutoff limits. -/
theorem IsInitialClassFlow.exists_lagLocalizedHiggs_closedRows
    [MeasurableSpace V] [BorelSpace V] (hW : IsCylindricalWiener 𝓕 P w)
    (hI : IsInitialClassFlow S κ T A₀ B) (hT : T ≤ 1)
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) (x : Torus2) :
    let J t := lagLocalizedCovariantHeatKernel K ρ χ ε N t x
    ∃ F : ℝ → Fin (Module.finrank ℝ V) → cylindricalIntervalClosure V,
      (∀ j, ContinuousOn (fun t => F t j) (Icc (0 : ℝ) T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j, (F t j : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (J t) j 0 t) ∧
      ∀ t ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral (fun s => YangMillsGlobal.noiseHiggs (w ω s)) (J t) r t)
          (𝓝[>] (0 : ℝ)) (𝓝 (hW.noiseHiggs.cylindricalVectorIntegral (F t) ω)) := by
  intro J
  let D := Icc (0 : ℝ) T
  let I := Fin (Module.finrank ℝ V)
  obtain ⟨M, hM⟩ := exists_norm_lagLocalizedHiggs_le hI hT hK hρ hχ hSupp ε N
  have hRow (t : D) : ∃ F : I → cylindricalIntervalClosure V,
      (∀ j, (F j : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (J t) j 0 t) ∧
      (0 < (t : ℝ) → ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral (fun s => YangMillsGlobal.noiseHiggs (w ω s)) (J t) r t)
          (𝓝[>] (0 : ℝ)) (𝓝 (hW.noiseHiggs.cylindricalVectorIntegral F ω))) := by
    by_cases ht : 0 < (t : ℝ)
    · let u : ℝ≥0 := ⟨t, t.2.1⟩
      have hu : 0 < u := NNReal.coe_pos.1 ht
      have hSmooth : KernelSmoothOnPositiveTails (J t) u :=
        kernelSmoothOnPositiveTails_lagLocalizedCovariantHeatKernel hK hρ hχsmooth
          hSupp ε hN (t := u) t.2.2 x
      have hEnv (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (u : ℝ)) (y : Torus2) :
          ‖J t s y‖ ≤ (M : ℝ) * s ^ (-(0 : ℝ)) := by
        simpa only [neg_zero, Real.rpow_zero, mul_one] using hM t t.2 s hs x y
      let hLp (j : I) := memLp_cylindricalKernelInitialRow_of_power hu hSmooth j
        (γ := 0) le_rfl (by norm_num) M hEnv
      let F (j : I) := cylindricalKernelInitialInput hu hSmooth (hLp j)
      refine ⟨F, fun j => (hLp j).coeFn_toLp, fun _ => ?_⟩
      obtain ⟨_, _, _, _, _, hLim⟩ :=
        hW.noiseHiggs.exists_continuous_lowerCutoff_noisePathIntegral_of_power hu hSmooth
          (γ := 0) le_rfl (by norm_num) M hEnv
      exact hLim.mono (fun _ hω => hω.2)
    · have ht' : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.2.1
      refine ⟨fun _ => 0, fun j => ?_, fun h => (ht h).elim⟩
      rw [show cylindricalKernelRowOn (J t) j 0 t = 0 by
        simp only [ht', cylindricalKernelRowOn, Ioc_self, preimage_empty, indicator_empty,
          Pi.zero_def]]
      exact Lp.coeFn_zero (E := V) (p := 2) (μ := (volume : Measure (ℝ × Torus2)))
  choose F hF hPath using hRow
  have hc (j : I) : Continuous (fun t => F t j) :=
    continuous_lagLocalized_closedRows (K := fun t => J t) (fun t => F t j)
      (fun t => hF t j) M (fun t s hs y => hM t t.2 s hs x y)
      (continuous_terminal_lagLocalizedKernelRow hK hρ hχsmooth hSupp ε hN x j)
  let F' (t : ℝ) (j : I) := if ht : t ∈ D then F ⟨t, ht⟩ j else 0
  refine ⟨F', fun j => ?_, fun t ht j => ?_, fun t ht => ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.2
    convert hc j using 1
    funext t
    change F' t j = F t j
    exact dite_eq_left (show (t : ℝ) ∈ D from t.2)
  · have he : F' t j = F ⟨t, ht⟩ j := dite_eq_left (show t ∈ D from ht)
    rw [he]
    exact hF ⟨t, ht⟩ j
  · have ht' : t ∈ D := ⟨ht.1.le, ht.2⟩
    have hEq : F' t = F ⟨t, ht'⟩ := funext fun j => dite_eq_left ht'
    rw [hEq]
    exact hPath ⟨t, ht'⟩ ht.1

/-- The localized scalar covariant kernel acts on the Higgs projection
of the original product noise. Its fixed-time moments and the moments
of its samplewise time integral have the undifferentiated bounds of
the linear object estimates. -/
theorem IsInitialClassFlow.exists_measurable_timeIntegral_lagLocalizedHiggs_le
    [MeasurableSpace V] [BorelSpace V] (hW : IsCylindricalWiener 𝓕 P w)
    (hI : IsInitialClassFlow S κ T A₀ B) (hT : T ≤ 1)
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
      ContDiff ℝ (⊤ : ℕ∞) χ → (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ {ε N : ℝ}, 0 < ε → 0 < N → ∀ x,
      let J t := lagLocalizedCovariantHeatKernel K ρ χ ε N t x
      ∃ (F : ℝ → Fin (Module.finrank ℝ V) → cylindricalIntervalClosure V) (X : ℝ × Ω → V),
        Measurable X ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ j,
          (F t j : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            cylindricalKernelRowOn (J t) j 0 t) ∧
        (∀ t ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P,
          Tendsto (fun r => noisePathIntegral
            (fun s => YangMillsGlobal.noiseHiggs (w ω s)) (J t) r t)
            (𝓝[>] (0 : ℝ)) (𝓝 (X (t, ω)))) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          ((fun ω => X (t, ω)) =ᵐ[P] hW.noiseHiggs.cylindricalVectorIntegral (F t)) ∧
          (∀ L : V →L[ℝ] ℝ, HasLaw (fun ω => L (X (t, ω)))
            (gaussianReal 0 (Real.toNNReal (‖cylindricalVectorTest (F t) L‖ ^ 2))) P) ∧
          ∀ p : ℝ, 2 ≤ p →
            eLpNorm (fun ω => X (t, ω)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (Real.sqrt ((p + 2) * (Module.finrank ℝ V : ℝ) * C))) ∧
        ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
          let H j := ∫ t in Ioc a b, F t j
          (∀ᵐ ω ∂P, IntervalIntegrable (fun t => X (t, ω)) volume a b ∧
            (∫ t in a..b, X (t, ω)) = hW.noiseHiggs.cylindricalVectorIntegral H ω) ∧
          ∀ p : ℝ, 2 ≤ p →
            eLpNorm (fun ω => ∫ t in a..b, X (t, ω)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (Real.sqrt ((p + 2) * (Module.finrank ℝ V : ℝ) *
                (32 * C) * (b - a) * min (b - a) ((N ^ 2)⁻¹))) := by
  obtain ⟨C, hC, hVar⟩ := hI.exists_lintegral_sq_lagLocalizedHiggs_le hT hK
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχsmooth hχ hSupp ε N hε hN x J
  let I := Fin (Module.finrank ℝ V)
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let : CompleteSpace (cylindricalIntervalClosure V) :=
    (cylindricalIntervalSteps V).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨F, hCont, hF, hRaw⟩ :=
    hI.exists_lagLocalizedHiggs_closedRows hW hT hK hρ hχsmooth hχ hSupp ε hN x
  obtain ⟨X, hX, hFixed, hTime⟩ :=
    hW.noiseHiggs.exists_measurable_cylindricalVectorIntegral_timeIntegral hI.1.1.le F hCont
  have hSq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : I) : ‖F t j‖ ^ 2 ≤ C :=
    norm_sq_closedKernelRow_le hC.le (hF t ht j) (hVar hρ hχ hSupp hε hN t ht x)
  have hZero : hW.noiseHiggs.cylindricalVectorIntegral (fun _ => 0) =ᵐ[P] 0 := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω
    simp only [IsCylindricalWiener.cylindricalVectorIntegral, map_zero, hω, Pi.zero_apply,
      zero_smul, Finset.sum_const_zero]
  have hMoment (A : I → cylindricalIntervalClosure V) {Q p : ℝ} (hp : 2 ≤ p)
      (hA : ∀ j, ‖A j‖ ^ 2 ≤ Q) :
      eLpNorm (hW.noiseHiggs.cylindricalVectorIntegral A) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Real.sqrt ((p + 2) * (Module.finrank ℝ V : ℝ) * Q)) := by
    have h := hW.noiseHiggs.eLpNorm_sub_cylindricalVectorIntegral_le_trace_add_two
      A (fun _ => 0) hp
    have he : (fun ω => hW.noiseHiggs.cylindricalVectorIntegral A ω -
        hW.noiseHiggs.cylindricalVectorIntegral (fun _ => 0) ω) =ᵐ[P]
        hW.noiseHiggs.cylindricalVectorIntegral A := by
      filter_upwards [hZero] with ω hz
      simp only [hz, Pi.zero_apply, sub_zero]
    rw [eLpNorm_congr_ae he] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
    have hSum : (∑ j, ‖A j‖ ^ 2) ≤ (Module.finrank ℝ V : ℝ) * Q := by
      calc
        _ ≤ ∑ _j : I, Q := Finset.sum_le_sum (fun j _ => hA j)
        _ = _ := by simp [I]
    rw [mul_assoc]
    simpa only [sub_zero] using mul_le_mul_of_nonneg_left hSum (by linarith : 0 ≤ p + 2)
  refine ⟨F, X, hX, hF, ?_, ?_, ?_⟩
  · intro t ht
    filter_upwards [hRaw t ht, hFixed t ⟨ht.1.le, ht.2⟩] with ω hω he
    rw [he]
    exact hω
  · intro t ht
    refine ⟨hFixed t ht, fun L => ?_, fun p hp => ?_⟩
    · exact (hW.noiseHiggs.hasLaw_apply_cylindricalVectorIntegral (F t) L).congr
        ((hFixed t ht).mono fun _ h => congrArg L h)
    · rw [eLpNorm_congr_ae (hFixed t ht)]
      exact hMoment (F t) hp (hSq t ht)
  · intro a b ha hab hb H
    have hA (t : ℝ) (ht : t ∈ Ioc a b) : t ∈ Icc (0 : ℝ) T :=
      ⟨ha.trans ht.1.le, ht.2.trans hb⟩
    have hInt (j : I) : IntegrableOn (fun t => F t j) (Ioc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
        (((hCont j).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab)
    have hCut : min (b - a) (2 * (16 * (N ^ 2)⁻¹)) ≤
        32 * min (b - a) ((N ^ 2)⁻¹) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (32 : ℝ))]
      refine le_min ((min_le_left _ _).trans
        (le_mul_of_one_le_left (sub_nonneg.2 hab) (by norm_num))) ?_
      exact (min_le_right _ _).trans_eq (by ring)
    have hIntegrated (j : I) :
        ‖H j‖ ^ 2 ≤ (32 * C) * (b - a) * min (b - a) ((N ^ 2)⁻¹) := by
      calc
        _ ≤ (b - a) * min (b - a) (2 * (16 * (N ^ 2)⁻¹)) * C :=
          norm_setIntegral_Ioc_sq_le_of_inner_eq_zero hab (by positivity) hC.le
            (hInt j) (fun t ht => hSq t (hA t ht) j)
            (fun s hs t ht hgap => inner_eq_zero_of_lagLocalizedCovariantHeatKernel_rows K hSupp
              ρ ε hN x (hF s (hA s hs) j) (hF t (hA t ht) j) hgap)
        _ ≤ (b - a) * (32 * min (b - a) ((N ^ 2)⁻¹)) * C :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCut (sub_nonneg.2 hab)) hC.le
        _ = _ := by ring
    refine ⟨hTime ha hab hb, fun p hp => ?_⟩
    rw [eLpNorm_congr_ae ((hTime ha hab hb).mono fun _ h => h.2)]
    have he : (p + 2) * (Module.finrank ℝ V : ℝ) *
        ((32 * C) * (b - a) * min (b - a) ((N ^ 2)⁻¹)) =
        (p + 2) * (Module.finrank ℝ V : ℝ) * (32 * C) * (b - a) *
          min (b - a) ((N ^ 2)⁻¹) := by ring
    rw [← he]
    exact hMoment H hp hIntegrated

end Higgs

end YangMillsGlobal
