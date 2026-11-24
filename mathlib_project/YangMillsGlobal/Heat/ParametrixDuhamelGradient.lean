module

public import YangMillsGlobal.Heat.ParametrixDuhamelInterior
public import YangMillsGlobal.Heat.MixedFirstKernelGradients

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import YangMillsGlobal.Heat.KernelCurvatureDifference
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Terminal derivative of the actual parametrix Duhamel identity -/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace YangMillsGlobal

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Differentiate a torus integral along a parameter, using joint continuity. -/
private theorem hasDerivAt_integral_torus_of_continuous {f D : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : ℝ × Torus2 => f q.1 q.2))
    (hD : Continuous (fun q : ℝ × Torus2 => D q.1 q.2))
    (hDer : ∀ v z, HasDerivAt (fun v => f v z) (D v z) v) (v₀ : ℝ) :
    HasDerivAt (fun v => ∫ z, f v z) (∫ z, D v₀ z) v₀ := by
  have hv₀ : v₀ ∈ interior (Icc (v₀ - 1) (v₀ + 1)) := by
    rw [interior_Icc]; constructor <;> linarith
  have hsub : Continuous (fun q : Icc (v₀ - 1) (v₀ + 1) × Torus2 => ((q.1 : ℝ), q.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact Proofs.curvature_difference_integral_derivative (I := Icc (v₀ - 1) (v₀ + 1))
    (f := f) (df := D) (hf.comp hsub) (hD.comp hsub) (fun v _ z => hDer v z) hv₀

/-- differentiate `v ↦ ∫ r in s..t, ∫ z, f r v z` at `0` under a
uniform-in-`v` row majorant `hMaj` for the differentiated spatial integrals. -/
private theorem hasDerivAt_intervalIntegral_integral_torus_of_row_bound
    {s t : ℝ} (hst : s ≤ t) {f D : ℝ → ℝ → Torus2 → ℝ}
    (hfr : ∀ v, ContinuousOn (fun q : ℝ × Torus2 => f q.1 v q.2) (Ioo s t ×ˢ univ))
    (hD₀ : ContinuousOn (fun q : ℝ × Torus2 => D q.1 0 q.2) (Ioo s t ×ˢ univ))
    (hfv : ∀ r ∈ Ioo s t, Continuous (fun q : ℝ × Torus2 => f r q.1 q.2))
    (hDv : ∀ r ∈ Ioo s t, Continuous (fun q : ℝ × Torus2 => D r q.1 q.2))
    (hDer : ∀ r ∈ Ioo s t, ∀ v z, HasDerivAt (fun v => f r v z) (D r v z) v)
    (hInt : IntervalIntegrable (fun r => ∫ z, f r 0 z) volume s t)
    {bound : ℝ → ℝ} (hbound : IntervalIntegrable bound volume s t)
    (hMaj : ∀ r ∈ Ioo s t, ∀ v, ‖∫ z, D r v z‖ ≤ bound r) :
    IntervalIntegrable (fun r => ∫ z, D r 0 z) volume s t ∧
      HasDerivAt (fun v => ∫ r in s..t, ∫ z, f r v z) (∫ r in s..t, ∫ z, D r 0 z) 0 := by
  have hΙ : Ι s t = Ioc s t := uIoc_of_le hst
  have hmeas (g : ℝ → ℝ) (hg : ContinuousOn g (Ioo s t)) :
      AEStronglyMeasurable g (volume.restrict (Ι s t)) := by
    rw [hΙ, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hg.aestronglyMeasurable measurableSet_Ioo
  have hslice (g : ℝ × Torus2 → ℝ) (hg : ContinuousOn g (Ioo s t ×ˢ univ)) :
      ContinuousOn (fun r => ∫ z, g (r, z)) (Ioo s t) := by
    let : LocallyCompactSpace (Ioo s t) := (isOpen_Ioo : IsOpen (Ioo s t)).locallyCompactSpace
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Ioo s t => ∫ z, g ((r : ℝ), z))
    have hc : Continuous (fun q : Ioo s t × Torus2 => g ((q.1 : ℝ), q.2)) :=
      hg.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun q => ⟨q.1.2, mem_univ _⟩
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (f := fun (r : Ioo s t) (z : Torus2) => g ((r : ℝ), z))
      (μ := (volume : Measure Torus2)) hc (s := univ) isCompact_univ
  have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t := compl_mem_ae_iff.2 (measure_singleton t)
  have hIoo {r : ℝ} (hr : r ∈ Ι s t) (hrt : r ≠ t) : r ∈ Ioo s t := by
    rw [hΙ] at hr
    exact ⟨hr.1, lt_of_le_of_ne hr.2 hrt⟩
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun v r => ∫ z, f r v z) (F' := fun v r => ∫ z, D r v z) (x₀ := 0)
    (s := univ) (bound := bound) univ_mem
    (Eventually.of_forall fun v => hmeas _ (hslice _ (hfr v)))
    hInt (hmeas _ (hslice _ hD₀))
    (hne.mono fun r hrt hr v _ => hMaj r (hIoo hr hrt) v) hbound
    (hne.mono fun r hrt hr v _ => hasDerivAt_integral_torus_of_continuous
      (hfv r (hIoo hr hrt)) (hDv r (hIoo hr hrt)) (hDer r (hIoo hr hrt)) v)

omit [FiniteDimensional ℝ 𝔤] in
/-- The actual kernel with terminal time `t`, lifted in both points. -/
private theorem contDiffOn_isCovHeatKernel_terminal_lift
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {t T : ℝ} (ht : t ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      p q.1 (torusProj q.2.1) t (torusProj q.2.2)) (Ioo 0 t ×ˢ univ) :=
  hp.1.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)))).contDiffOn
    (fun _ hq => ⟨hq.1.1, hq.1.2, ht⟩)

private theorem torusPartial_isCovHeatKernel_terminal_eq_fderiv
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {t T : ℝ} (ht : t ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (j : Fin 2) {r : ℝ} (hr : r ∈ Ioo 0 t) (ζ ξ : Fin 2 → ℝ) :
    torusPartial j (p r (torusProj ζ) t) (torusProj ξ) =
      fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        p q.1 (torusProj q.2.1) t (torusProj q.2.2)) (r, ζ, ξ) (0, 0, Pi.single j 1) := by
  have hO : IsOpen (Ioo (0 : ℝ) t ×ˢ (univ : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)))) :=
    isOpen_Ioo.prod isOpen_univ
  have hKd := ((contDiffOn_isCovHeatKernel_terminal_lift act ht hp).contDiffAt
    (hO.mem_nhds (show (r, ζ, ξ) ∈ Ioo (0 : ℝ) t ×ˢ
      (univ : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))) from ⟨hr, mem_univ _⟩))).differentiableAt
    (by simp)
  have hg : HasFDerivAt (fun ξ' : Fin 2 → ℝ => (r, ζ, ξ'))
      ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod ((0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)).prod
        (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)))) ξ :=
    (hasFDerivAt_const r ξ).prodMk ((hasFDerivAt_const ζ ξ).prodMk (hasFDerivAt_id ξ))
  have h := hKd.hasFDerivAt.comp ξ hg
  change HasFDerivAt ((p r (torusProj ζ) t) ∘ torusProj) _ ξ at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

private theorem continuousOn_torusPartial_isCovHeatKernel_terminal_lift
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {t T : ℝ} (ht : t ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p) (j : Fin 2) :
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      torusPartial j (p q.1 (torusProj q.2.1) t) (torusProj q.2.2)) (Ioo 0 t ×ˢ univ) := by
  have hO : IsOpen (Ioo (0 : ℝ) t ×ˢ (univ : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)))) :=
    isOpen_Ioo.prod isOpen_univ
  refine (((contDiffOn_isCovHeatKernel_terminal_lift act ht hp).continuousOn_fderiv_of_isOpen
    hO (by simp)).clm_apply (continuousOn_const
      (c := ((0 : ℝ), (0 : Fin 2 → ℝ), (Pi.single j (1 : ℝ) : Fin 2 → ℝ))))).congr ?_
  intro q hq
  exact torusPartial_isCovHeatKernel_terminal_eq_fderiv act ht hp j hq.1 q.2.1 q.2.2

private theorem hasDerivAt_isCovHeatKernel_terminal_line
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {t T : ℝ} (ht : t ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (j : Fin 2) {r : ℝ} (hr : r ∈ Ioo 0 t) (ζ ξ : Fin 2 → ℝ) (v : ℝ) :
    HasDerivAt (fun v : ℝ => p r (torusProj ζ) t (torusProj (ξ + v • Pi.single j (1 : ℝ))))
      (torusPartial j (p r (torusProj ζ) t) (torusProj (ξ + v • Pi.single j (1 : ℝ)))) v := by
  have hslice : ContDiff ℝ (⊤ : ℕ∞) ((p r (torusProj ζ) t) ∘ torusProj) :=
    (contDiffOn_isCovHeatKernel_terminal_lift act ht hp).comp_contDiff
      ((contDiff_const (c := r)).prodMk ((contDiff_const (c := ζ)).prodMk contDiff_id))
      fun _ => ⟨hr, mem_univ _⟩
  have hd := hslice.differentiable (by simp)
  have h := (hd (ξ + v • Pi.single j (1 : ℝ))).hasFDerivAt.comp_hasDerivAt v
    (show HasDerivAt (fun v : ℝ => ξ + v • Pi.single j (1 : ℝ)) (Pi.single j 1) v by
      simpa only [id, one_smul] using
        ((hasDerivAt_id v).smul_const (Pi.single j (1 : ℝ))).const_add ξ)
  rw [← torusPartial_torusProj (hd _) j] at h
  exact h

omit [FiniteDimensional ℝ E] in
private theorem continuousOn_terminal_pairing_lift {s t : ℝ} (hs : 0 ≤ s)
    (ξ e₁ : Fin 2 → ℝ) (w : E) {R : ℝ → Torus2 → E}
    (hR : ContinuousOn (fun q : ℝ × Torus2 => R q.1 q.2) (Ioo s t ×ˢ univ))
    {K : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) → E →L[ℝ] E}
    (hK : ContinuousOn K (Ioo 0 t ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × ℝ × (Fin 2 → ℝ) =>
      inner ℝ w (K (q.1, q.2.2, ξ + q.2.1 • e₁) (R q.1 (torusProj q.2.2))))
      (Ioo s t ×ˢ univ) := by
  let X := ℝ × ℝ × (Fin 2 → ℝ)
  let J : Set X := Ioo s t ×ˢ univ
  let κ (q : X) := (q.1, q.2.2, ξ + q.2.1 • e₁)
  let γ (q : X) := (q.1, torusProj q.2.2)
  have hsource : Continuous (fun q : X => q.2.2) := continuous_snd.comp continuous_snd
  have hparam : Continuous (fun q : X => q.2.1) := continuous_fst.comp continuous_snd
  have hκ : Continuous κ := continuous_fst.prodMk
    (hsource.prodMk (continuous_const.add (hparam.smul continuous_const)))
  have hγ : Continuous γ :=
    continuous_fst.prodMk (torusProj_isOpenQuotientMap.continuous.comp hsource)
  have hκJ : MapsTo κ J (Ioo 0 t ×ˢ univ) :=
    fun q hq => ⟨⟨hs.trans_lt hq.1.1, hq.1.2⟩, mem_univ _⟩
  have hγJ : MapsTo γ J (Ioo s t ×ˢ univ) :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  have hKκ : ContinuousOn (K ∘ κ) J := hK.comp hκ.continuousOn hκJ
  have hRγ : ContinuousOn ((fun q : ℝ × Torus2 => R q.1 q.2) ∘ γ) J :=
    hR.comp hγ.continuousOn hγJ
  exact continuousOn_const.inner (hKκ.clm_apply hRγ)

/-- Internal (TeX L5267–5271): the terminal covariant derivative of the full actual
scalar parametrix Duhamel identity. `hInt0` (zeroth-order integrability at every
terminal point) and `hRow` (uniform-in-terminal-point row majorant) are internal
hypotheses. -/
theorem inner_covD_localizedRayParametrix_sub_isCovHeatKernel_eq_integral_of_row_bound
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (y : Fin 2 → ℝ) (e : E) {c ρ : ℝ} (hc : 0 < c)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1)
    (j : Fin 2) {bound : ℝ → ℝ} (hbound : IntervalIntegrable bound volume s t) :
    let U := localizedRayParametrix act hSkew hB.continuousOn ψ χ y e
    let R (r : ℝ) (z : Torus2) := deriv (fun v => U v z) r - covLap act (B r) (U r) z
    (∀ x w, IntervalIntegrable
      (fun r => ∫ z, inner ℝ ((p r z t x).adjoint w) (R r z)) volume s t) →
    (∀ r ∈ Ioo s t, ∀ x w,
      ‖∫ z, inner ℝ w (torusPartial j (p r z t) x (R r z))‖ ≤ bound r * ‖w‖) →
    ∀ x w, inner ℝ w (covD act (B t) j (fun x' => U t x' - p s (torusProj y) t x' e) x) =
      ∫ r in s..t, ∫ z, inner ℝ w
        (covDTerminalKernel (kernelConnection act (B t) j) j (p r z t) x (R r z)) := by
  intro U R hInt0 hRow x w
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let g (x' : Torus2) : E := U t x' - p s (torusProj y) t x' e
  let Φ (w' : E) (x' : Torus2) : ℝ := ∫ r in s..t, ∫ z, inner ℝ w' (p r z t x' (R r z))
  let Φ' (w' : E) : ℝ :=
    ∫ r in s..t, ∫ z, inner ℝ w' (torusPartial j (p r z t) (torusProj ξ) (R r z))
  let e₁ : Fin 2 → ℝ := Pi.single j 1
  have hInt0' (x' : Torus2) (w' : E) :
      IntervalIntegrable (fun r => ∫ z, inner ℝ w' (p r z t x' (R r z))) volume s t := by
    simpa only [ContinuousLinearMap.adjoint_inner_left] using hInt0 x' w'
  have hDuhamel (x' : Torus2) (w' : E) : inner ℝ w' (g x') = Φ w' x' := by
    have h :=
      integral_inner_adjoint_kernel_localizedRayParametrix_residual_eq_sub_of_intervalIntegrable
        act hSkew hs hst ht hB hp y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁ x' w' (hInt0 x' w')
    calc inner ℝ w' (g x')
        = inner ℝ w' (U t x') - inner ℝ w' (p s (torusProj y) t x' e) := inner_sub_right _ _ _
      _ = ∫ r in s..t, ∫ z, inner ℝ ((p r z t x').adjoint w') (R r z) := h.symm
      _ = Φ w' x' := by simp only [Φ, ContinuousLinearMap.adjoint_inner_left]
  have hR : ContinuousOn (fun q : ℝ × Torus2 => R q.1 q.2) (Ioo s t ×ˢ univ) := by
    have hLiftB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
        (Ioo s t ×ˢ univ) :=
      hB.mono (prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht)) Subset.rfl)
    exact continuousOn_time_derivative_sub_covLap_of_contDiffOn_lift act
      (hLiftB.of_le (by simp)) (((contDiffOn_localizedRayParametrix_torusProj act hSkew hB
        y e hψ hρ hψρ hχs hχ).mono (prod_mono (Ioo_subset_Ioo_right ht) Subset.rfl)).of_le
          (by simp))
  have hline (v : ℝ) : torusProj (ξ + v • e₁) =
      torusProj ξ + Pi.single j (v : AddCircle (2 * Real.pi)) := by
    ext k
    by_cases hj : k = j
    · subst k
      simp [e₁, torusProj]
    · simp [e₁, torusProj, hj]
  have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t := compl_mem_ae_iff.2 (measure_singleton t)
  have hTorus {h : ℝ × Torus2 → ℝ}
      (hh : Continuous (fun q : ℝ × (Fin 2 → ℝ) => h (q.1, torusProj q.2))) : Continuous h :=
    (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp hh
  have hJoint (w' : E) (Kf : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) → E →L[ℝ] E)
      (hKf : ContinuousOn Kf (Ioo 0 t ×ˢ univ)) :
      ContinuousOn (fun q : ℝ × ℝ × (Fin 2 → ℝ) =>
        inner ℝ w' (Kf (q.1, q.2.2, ξ + q.2.1 • e₁) (R q.1 (torusProj q.2.2))))
        (Ioo s t ×ˢ univ) :=
    continuousOn_terminal_pairing_lift hs.le ξ e₁ w' hR hKf
  have hKc := (contDiffOn_isCovHeatKernel_terminal_lift act ht hp).continuousOn
  have hPc := continuousOn_torusPartial_isCovHeatKernel_terminal_lift act ht hp j
  let fW (w' : E) (r v : ℝ) (z : Torus2) := inner ℝ w' (p r z t (torusProj (ξ + v • e₁)) (R r z))
  let DW (w' : E) (r v : ℝ) (z : Torus2) :=
    inner ℝ w' (torusPartial j (p r z t) (torusProj (ξ + v • e₁)) (R r z))
  have hfv (w' : E) (r : ℝ) (hr : r ∈ Ioo s t) :
      Continuous (fun q : ℝ × Torus2 => fW w' r q.1 q.2) :=
    hTorus (h := fun q => fW w' r q.1 q.2) ((hJoint w' _ hKc).comp_continuous
      ((continuous_const (y := r)).prodMk continuous_id) fun _ => ⟨hr, mem_univ _⟩)
  have hDv (w' : E) (r : ℝ) (hr : r ∈ Ioo s t) :
      Continuous (fun q : ℝ × Torus2 => DW w' r q.1 q.2) :=
    hTorus (h := fun q => DW w' r q.1 q.2) ((hJoint w' _ hPc).comp_continuous
      ((continuous_const (y := r)).prodMk continuous_id) fun _ => ⟨hr, mem_univ _⟩)
  have hΦ (w' : E) :
      IntervalIntegrable
        (fun r => ∫ z, inner ℝ w' (torusPartial j (p r z t) (torusProj ξ) (R r z))) volume s t ∧
      HasDerivAt (fun v : ℝ => Φ w' (torusProj ξ + Pi.single j (v : AddCircle (2 * Real.pi))))
        (Φ' w') 0 := by
    have h := hasDerivAt_intervalIntegral_integral_torus_of_row_bound hst.le
      (f := fW w') (D := DW w')
      (fun v => continuousOn_torus_slab_of_lift (f := fun q : ℝ × Torus2 => fW w' q.1 v q.2)
        ((hJoint w' _ hKc).comp (continuous_fst.prodMk
          ((continuous_const (y := v)).prodMk continuous_snd)).continuousOn
          fun q hq => ⟨hq.1, mem_univ _⟩))
      (continuousOn_torus_slab_of_lift (f := fun q : ℝ × Torus2 => DW w' q.1 0 q.2)
        ((hJoint w' _ hPc).comp (continuous_fst.prodMk
          ((continuous_const (y := (0 : ℝ))).prodMk continuous_snd)).continuousOn
          fun q hq => ⟨hq.1, mem_univ _⟩))
      (hfv w') (hDv w')
      (fun r hr v z => by
        obtain ⟨ζ, rfl⟩ := torusProj_surjective z
        have hK := hasDerivAt_isCovHeatKernel_terminal_line act ht hp j
          ⟨hs.trans hr.1, hr.2⟩ ζ ξ v
        have hI := (hasDerivAt_const v w').inner ℝ
          (hK.clm_apply (hasDerivAt_const v (R r (torusProj ζ))))
        simpa only [fW, DW, e₁, map_zero, add_zero, inner_zero_left] using hI)
      (by simpa only [fW, zero_smul, add_zero] using hInt0' (torusProj ξ) w')
      (hbound.mul_const ‖w'‖) (fun r hr v => hRow r hr _ w')
    have hfun : (fun v => ∫ r in s..t, ∫ z, fW w' r v z) =
        fun v : ℝ => Φ w' (torusProj ξ + Pi.single j (v : AddCircle (2 * Real.pi))) := by
      funext v
      simp only [fW, Φ, hline]
    have hD0 : (fun r => ∫ z, DW w' r 0 z) =
        fun r => ∫ z, inner ℝ w' (torusPartial j (p r z t) (torusProj ξ) (R r z)) := by
      funext r
      simp only [DW, zero_smul, add_zero]
    rw [hfun, hD0] at h
    exact h
  let gl (v : ℝ) : E := g (torusProj ξ + Pi.single j (v : AddCircle (2 * Real.pi)))
  have hgl (w' : E) : HasDerivAt (fun v => inner ℝ w' (gl v)) (Φ' w') 0 :=
    (hΦ w').2.congr_of_eventuallyEq (Eventually.of_forall fun _ => hDuhamel _ w')
  have hgd : DifferentiableAt ℝ gl 0 := by
    let b := stdOrthonormalBasis ℝ E
    have hsum : gl = fun v => ∑ i, inner ℝ (b i) (gl v) • b i :=
      funext fun v => (b.sum_repr' (gl v)).symm
    rw [hsum]
    exact DifferentiableAt.fun_sum fun i _ => (hgl (b i)).differentiableAt.smul_const (b i)
  have hpartial (w' : E) : inner ℝ w' (torusPartial j g (torusProj ξ)) = Φ' w' := by
    have h₁ := (hasDerivAt_const (0 : ℝ) w').inner ℝ hgd.hasDerivAt
    rw [inner_zero_left, add_zero] at h₁
    exact h₁.unique (hgl w')
  have hcov : inner ℝ w (covD act (B t) j g (torusProj ξ)) =
      Φ' w - Φ (act (B t (torusProj ξ) j) w) (torusProj ξ) := by
    rw [covD, inner_add_right, hpartial, ← hDuhamel (torusProj ξ) (act (B t (torusProj ξ) j) w),
      hSkew (B t (torusProj ξ) j) w]
    ring
  have hInner (r : ℝ) (hr : r ∈ Ioo s t) :
      (∫ z, inner ℝ w (torusPartial j (p r z t) (torusProj ξ) (R r z))) -
        (∫ z, inner ℝ (act (B t (torusProj ξ) j) w) (p r z t (torusProj ξ) (R r z))) =
      ∫ z, inner ℝ w (covDTerminalKernel (kernelConnection act (B t) j) j (p r z t)
        (torusProj ξ) (R r z)) := by
    have h₁ : Continuous (fun z => inner ℝ w (torusPartial j (p r z t) (torusProj ξ) (R r z))) := by
      have hc := (hDv w r hr).comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
      change Continuous (fun z : Torus2 => DW w r 0 z) at hc
      simpa only [DW, zero_smul, add_zero] using hc
    have h₂ : Continuous (fun z =>
        inner ℝ (act (B t (torusProj ξ) j) w) (p r z t (torusProj ξ) (R r z))) := by
      let w' := act (B t (torusProj ξ) j) w
      have hc := (hfv w' r hr).comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
      change Continuous (fun z : Torus2 => fW w' r 0 z) at hc
      simpa only [fW, zero_smul, add_zero, w'] using hc
    rw [← integral_sub (h₁.integrable_of_hasCompactSupport (.of_compactSpace _))
      (h₂.integrable_of_hasCompactSupport (.of_compactSpace _))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change _ - _ = inner ℝ w (torusPartial j (p r z t) (torusProj ξ) (R r z) +
      act (B t (torusProj ξ) j) (p r z t (torusProj ξ) (R r z)))
    rw [inner_add_right, hSkew (B t (torusProj ξ) j) w]
    ring
  change inner ℝ w (covD act (B t) j g (torusProj ξ)) = _
  rw [hcov]
  calc Φ' w - Φ (act (B t (torusProj ξ) j) w) (torusProj ξ)
      = ∫ r in s..t, ((∫ z, inner ℝ w (torusPartial j (p r z t) (torusProj ξ) (R r z))) -
          ∫ z, inner ℝ (act (B t (torusProj ξ) j) w) (p r z t (torusProj ξ) (R r z))) :=
        (intervalIntegral.integral_sub (hΦ w).1 (hInt0' _ _)).symm
    _ = _ := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne] with r hrt hr
        rw [uIoc_of_le hst.le] at hr
        exact hInner r ⟨hr.1, lt_of_le_of_ne hr.2 hrt⟩

end YangMillsGlobal

end
