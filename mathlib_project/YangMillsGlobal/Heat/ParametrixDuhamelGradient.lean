/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.ParametrixDuhamelInterior
public import YangMillsGlobal.Heat.MixedFirstKernelGradients
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import YangMillsGlobal.Heat.KernelCurvatureDifference
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.ParametrixGaussianConvolution
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Terminal derivative of the actual parametrix Duhamel identity -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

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

private theorem continuousOn_integral_torus_of_continuousOn_slab {s t : ℝ}
    (g : ℝ × Torus2 → ℝ) (hg : ContinuousOn g (Ioo s t ×ˢ univ)) :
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

private theorem intervalIntegrable_of_continuousOn_Ioo_of_norm_le {s t : ℝ} (hst : s ≤ t)
    {f bound : ℝ → ℝ} (hf : ContinuousOn f (Ioo s t))
    (hb : IntervalIntegrable bound volume s t) (hle : ∀ r ∈ Ioo s t, ‖f r‖ ≤ bound r) :
    IntervalIntegrable f volume s t := by
  refine hb.mono_fun' ?_ ?_ <;> rw [uIoc_of_le hst, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  · exact hf.aestronglyMeasurable measurableSet_Ioo
  · exact (ae_restrict_mem measurableSet_Ioo).mono hle

/-- Differentiate `v ↦ ∫ r in s..t, ∫ z, f r v z` at `0` under a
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
  have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t := compl_mem_ae_iff.2 (measure_singleton t)
  have hIoo {r : ℝ} (hr : r ∈ Ι s t) (hrt : r ≠ t) : r ∈ Ioo s t := by
    rw [hΙ] at hr
    exact ⟨hr.1, lt_of_le_of_ne hr.2 hrt⟩
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun v r => ∫ z, f r v z) (F' := fun v r => ∫ z, D r v z) (x₀ := 0)
    (s := univ) (bound := bound) univ_mem
    (Eventually.of_forall fun v =>
      hmeas _ (continuousOn_integral_torus_of_continuousOn_slab _ (hfr v)))
    hInt (hmeas _ (continuousOn_integral_torus_of_continuousOn_slab _ hD₀))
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

omit [FiniteDimensional ℝ 𝔤] in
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

omit [FiniteDimensional ℝ 𝔤] in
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

omit [FiniteDimensional ℝ 𝔤] in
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

/-- Differentiate the scalar Duhamel pairing once a terminal difference and its integral are
identified. -/
private theorem inner_covD_localizedRayParametrix_eq_integral_of_pairing
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (y : Fin 2 → ℝ) (e : E) {ρ : ℝ}
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    {g : Torus2 → E} (j : Fin 2) {bound : ℝ → ℝ} (hbound : IntervalIntegrable bound volume s t) :
    let U := localizedRayParametrix act hSkew hB.continuousOn ψ χ y e
    let R (r : ℝ) (z : Torus2) := deriv (fun v => U v z) r - covLap act (B r) (U r) z
    (∀ x w, IntervalIntegrable
      (fun r => ∫ z, inner ℝ ((p r z t x).adjoint w) (R r z)) volume s t) →
    (∀ r ∈ Ioo s t, ∀ x w,
      ‖∫ z, inner ℝ w (torusPartial j (p r z t) x (R r z))‖ ≤ bound r * ‖w‖) →
    (∀ x w, inner ℝ w (g x) =
      ∫ r in s..t, ∫ z, inner ℝ ((p r z t x).adjoint w) (R r z)) →
    ∀ x w, inner ℝ w (covD act (B t) j g x) =
      ∫ r in s..t, ∫ z, inner ℝ w
        (covDTerminalKernel (kernelConnection act (B t) j) j (p r z t) x (R r z)) := by
  intro U R hInt0 hRow hPairing x w
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let Φ (w' : E) (x' : Torus2) : ℝ := ∫ r in s..t, ∫ z, inner ℝ w' (p r z t x' (R r z))
  let Φ' (w' : E) : ℝ :=
    ∫ r in s..t, ∫ z, inner ℝ w' (torusPartial j (p r z t) (torusProj ξ) (R r z))
  let e₁ : Fin 2 → ℝ := Pi.single j 1
  have hInt0' (x' : Torus2) (w' : E) :
      IntervalIntegrable (fun r => ∫ z, inner ℝ w' (p r z t x' (R r z))) volume s t := by
    simpa only [ContinuousLinearMap.adjoint_inner_left] using hInt0 x' w'
  have hDuhamel (x' : Torus2) (w' : E) : inner ℝ w' (g x') = Φ w' x' := by
    simpa only [Φ, ContinuousLinearMap.adjoint_inner_left] using hPairing x' w'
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
    continuousOn_terminal_pairing_lift hs ξ e₁ w' hR hKf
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
          ⟨hs.trans_lt hr.1, hr.2⟩ ζ ξ v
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

/-- Differentiation of the actual closed-source scalar Duhamel pairing (TeX L5267–5271).
The row bound is the input to differentiation under the time integral. -/
theorem inner_covD_localizedRayParametrix_sub_isCovHeatKernel_eq_integral_of_row_bound_at_zero
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {t T : ℝ} (ht₀ : 0 < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc 0 T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (y : Fin 2 → ℝ) (e : E) {c ρ : ℝ} (hc : 0 < c)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1)
    (j : Fin 2) {bound : ℝ → ℝ} (hbound : IntervalIntegrable bound volume 0 t) :
    let U := localizedRayParametrix act hSkew hB.continuousOn ψ χ y e
    let R (r : ℝ) (z : Torus2) := deriv (fun v => U v z) r - covLap act (B r) (U r) z
    (∀ x w, IntervalIntegrable
      (fun r => ∫ z, inner ℝ ((p r z t x).adjoint w) (R r z)) volume 0 t) →
    (∀ r ∈ Ioo 0 t, ∀ x w,
      ‖∫ z, inner ℝ w (torusPartial j (p r z t) x (R r z))‖ ≤ bound r * ‖w‖) →
    ∃ K : ℝ → Torus2 → Torus2 → E →L[ℝ] E,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => K q.1 (torusProj q.2.1) (torusProj q.2.2))
        (Icc 0 (t / 2) ×ˢ univ) ∧
      (∀ r ∈ Ioc 0 (t / 2), ∀ z x, K r z x = p r z t x) ∧
      ∀ x w, inner ℝ w (covD act (B t) j (fun x' => U t x' - K 0 (torusProj y) x' e) x) =
        ∫ r in 0..t, ∫ z, inner ℝ w
          (covDTerminalKernel (kernelConnection act (B t) j) j (p r z t) x (R r z)) := by
  intro U R hInt0 hRow
  obtain ⟨K, hK, hagree, hPairing⟩ :=
    exists_integral_inner_adjoint_kernel_localizedRayParametrix_residual_eq_sub_at_zero
      act hSkew ht₀ ht hB hp y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁
  refine ⟨K, hK, hagree, ?_⟩
  refine inner_covD_localizedRayParametrix_eq_integral_of_pairing
    act hSkew le_rfl ht₀ ht hB hp y e hψ hρ hψρ hχs hχ
    (g := fun x => U t x - K 0 (torusProj y) x e) j hbound hInt0 hRow ?_
  intro x w
  rw [inner_sub_right]
  exact (hPairing x w (hInt0 x w)).symm

/-- The terminal covariant derivative of the positive-source scalar parametrix Duhamel identity. -/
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
  intro U R hInt0 hRow
  refine inner_covD_localizedRayParametrix_eq_integral_of_pairing
    act hSkew hs.le hst ht hB hp y e hψ hρ hψρ hχs hχ
    (g := fun x => U t x - p s (torusProj y) t x e) j hbound hInt0 hRow ?_
  intro x w
  rw [inner_sub_right]
  exact (integral_inner_adjoint_kernel_localizedRayParametrix_residual_eq_sub_of_intervalIntegrable
    act hSkew hs hst ht hB hp y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁ x w (hInt0 x w)).symm

section CurvatureControl

variable {n : ℕ} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem curvNorm_curvature_zero_ne_top_of_isYMFlowOn_closed
    (S : YMHSetting n 𝔤 V) {s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc s t) B) (hst : s < t) :
    curvNorm S B (fun r => curvature S (B r)) s t 0 ≠ ⊤ := by
  have hB2 : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s t ×ˢ univ) :=
    hB.1.of_le (by simp)
  obtain ⟨hfc, hfb⟩ := Proofs.continuousOn_sup_norm_and_bound
    (f := fun r z => curvature S (B r) z 0 1)
    (continuous_torusLift_slab (f := fun r z => curvature S (B r) z 0 1)
      (Proofs.backward_curvature_contDiff_one S hst hB2 0 1).continuousOn)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  have hW (c : ℝ) (hc : 0 ≤ c) (r : ℝ) (hr : r ∈ Icc s t) :
      weightedTwoFormSup S B (fun r => curvature S (B r)) [] c s r ≤
        ENNReal.ofReal ((t - s) ^ c) * ENNReal.ofReal K := by
    unfold weightedTwoFormSup
    refine mul_le_mul (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (sub_nonneg.2 hr.1) (by linarith [hr.2]) hc)) (iSup_le fun x => ?_)
      zero_le zero_le
    refine ENNReal.ofReal_le_ofReal ?_
    rw [twoFormNorm_twoFormDerivativeWord_curvature]
    simp only [covariantDerivativeWord]
    exact (hfb r hr x).trans ((Real.le_norm_self _).trans (hK r hr))
  have hvol : volume (Icc s t) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hb (c : ℝ) : ENNReal.ofReal ((t - s) ^ c) * ENNReal.ofReal K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hL1 : ∫⁻ r in Icc s t, weightedTwoFormSup S B (fun r => curvature S (B r)) [] 0 s r ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (hb 0) hvol)
      ((setLIntegral_mono' measurableSet_Icc fun r hr => hW 0 le_rfl r hr).trans_eq
        (setLIntegral_const _ _))
  have hL2 : (∫⁻ r in Icc s t, weightedTwoFormSup S B (fun r => curvature S (B r)) []
      (1 / 2) s r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (y := (1 / 2 : ℝ)) (by norm_num) ?_
    refine ne_top_of_le_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (y := 2) (by norm_num) (hb (1 / 2))) hvol) ?_
    exact (setLIntegral_mono' measurableSet_Icc fun r hr =>
      ENNReal.rpow_le_rpow (hW (1 / 2) (by norm_num) r hr) (by norm_num)).trans_eq
        (setLIntegral_const _ _)
  simp only [curvNorm, zero_add, Finset.range_one, Finset.sum_singleton,
    covariantDerivativeWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Nat.cast_zero, zero_div]
  exact ENNReal.add_ne_top.2 ⟨by simpa using hL2, by simpa using hL1⟩

private theorem exp_div_le_gaussian_div_sqrt_cube {C u a : ℝ} (hC : 0 ≤ C) (hu : 0 < u)
    (hu₁ : u ≤ 1) :
    C * Real.exp (-a ^ 2 / (8 * u)) / u ≤
      C * (Real.exp (-a ^ 2 / (16 * u)) / Real.sqrt u ^ 3) := by
  have hs₁ : Real.sqrt u ≤ 1 := (Real.sqrt_le_sqrt hu₁).trans_eq Real.sqrt_one
  have hcube : Real.sqrt u ^ 3 = u * Real.sqrt u := by
    rw [pow_succ, pow_two, Real.mul_self_sqrt hu.le]
  have hexp : Real.exp (-a ^ 2 / (8 * u)) ≤ Real.exp (-a ^ 2 / (16 * u)) := by
    refine Real.exp_le_exp.2 ((div_le_div_iff₀ (by positivity) (by positivity)).2 ?_)
    nlinarith [mul_nonneg (sq_nonneg a) hu.le]
  rw [hcube, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  calc Real.exp (-a ^ 2 / (8 * u)) / u ≤ Real.exp (-a ^ 2 / (16 * u)) / u :=
        div_le_div_of_nonneg_right hexp hu.le
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
        (mul_le_of_le_one_right hu.le hs₁)

/-- Internal: terminal operator envelope of the actual scalar kernel on a closed
YM slab: plain terminal derivative and kernel, both by `C·e^{-|x-z|²/16(t-r)}/(t-r)^{3/2}`. -/
private theorem exists_norm_torusPartial_isCovHeatKernel_terminal_le_gaussian_of_closed_slab
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (hlag : t - s ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Ioc 0 T) B)
    (hClosed : IsYMFlowOn S (Icc s t) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p) (j : Fin 2) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ r ∈ Ioo s t, ∀ z x : Torus2,
      ‖torusPartial j (p r z t) x‖ ≤
          Ck * (Real.exp (-‖x - z‖ ^ 2 / (16 * (t - r))) / Real.sqrt (t - r) ^ 3) ∧
        ‖p r z t x‖ ≤
          Ck * (Real.exp (-‖x - z‖ ^ 2 / (16 * (t - r))) / Real.sqrt (t - r) ^ 3) := by
  obtain ⟨C₁, hC₁, hWord⟩ :=
    exists_ofReal_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_curvNorm_gaussian
      S act 1
  obtain ⟨Cg, hCg, hFlat⟩ := Proofs.exists_torusHeatKernel_le_gaussian_of_le_one
  let M := curvNorm S B (fun r => curvature S (B r)) s t 0
  have hM : M ≠ ⊤ := curvNorm_curvature_zero_ne_top_of_isYMFlowOn_closed S hClosed hst
  have hBt : Continuous (B t) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (f := B) hYM.1 ⟨hs.trans_lt hst, ht⟩).continuous
  obtain ⟨β, hβ⟩ := isCompact_univ.exists_bound_of_continuousOn hBt.continuousOn
  let κ := ‖act.toContinuousBilinearMap‖
  have hM₀ : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  let C₀ := C₁ * (1 + M.toReal) + κ * max β 0 * Cg
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨C₀ + Cg, by positivity, ?_⟩
  intro r hr z x
  have hr0 : 0 < r := hs.trans_lt hr.1
  have hu : 0 < t - r := sub_pos.2 hr.2
  have hu₁ : t - r ≤ 1 := by linarith [hr.1]
  set H := Real.exp (-‖x - z‖ ^ 2 / (16 * (t - r))) / Real.sqrt (t - r) ^ 3 with hHdef
  have hH : 0 ≤ H := by positivity
  have hHeat : torusHeatKernel (t - r) (x - z) ≤ Cg * H :=
    (hFlat hu hu₁ (x - z)).trans (exp_div_le_gaussian_div_sqrt_cube hCg.le hu hu₁)
  have h0 : ‖p r z t x‖ ≤ Cg * H :=
    (Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hSkew hp hr0 hr.2 ht
      (fun b hb => (contDiff_torusLift_slice (f := B) hYM.1
        ⟨hr0.trans hb.1, hb.2.le.trans ht⟩).of_le (by simp)) z x).trans hHeat
  have hcov : ‖covariantDerivativeKernelWord act (B t) (p r z t) [j] x‖ ≤
      C₁ * (1 + M.toReal) * H := by
    have hW := hWord hLie hSkew hYM hp hr0 hr.2 ht hu₁ z x [j] rfl
    have hMr : curvNorm S B (fun r => curvature S (B r)) r t (1 - 1) ≤ M :=
      curvNorm_mono_interval S B _ hr.1.le le_rfl 0
    have hword :
        ENNReal.ofReal ‖covariantDerivativeKernelWord act (B t) (p r z t) [j] x‖ ≤
          ENNReal.ofReal C₁ *
            (1 + curvNorm S B (fun r => curvature S (B r)) r t 0) * ENNReal.ofReal H := by
      simpa only [hHdef, pow_one, Nat.sub_self, Nat.reduceAdd, dist_eq_norm] using hW
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hword.trans ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC₁.le,
      ENNReal.ofReal_add zero_le_one hM₀, ENNReal.ofReal_one, ENNReal.ofReal_toReal hM]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right hMr 1) zero_le) zero_le
  have hconn : ‖kernelConnection act (B t) j x‖ ≤ κ * max β 0 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h := act.toContinuousBilinearMap.le_opNorm₂ (B t x j) v
    simp only [LinearMap.toContinuousBilinearMap_apply] at h
    simp only [kernelConnection, LinearMap.coe_toContinuousLinearMap']
    refine h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg act.toContinuousBilinearMap)) (norm_nonneg v))
    exact (PiLp.norm_apply_le (B t x) j).trans ((hβ x (mem_univ _)).trans (le_max_left _ _))
  have hdecomp : torusPartial j (p r z t) x =
      covariantDerivativeKernelWord act (B t) (p r z t) [j] x -
        (kernelConnection act (B t) j x).comp (p r z t x) := by
    simp only [covariantDerivativeKernelWord, covDTerminalKernel, add_sub_cancel_right]
  refine ⟨?_, h0.trans (mul_le_mul_of_nonneg_right (by linarith) hH)⟩
  rw [hdecomp]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ C₁ * (1 + M.toReal) * H + κ * max β 0 * (Cg * H) :=
        add_le_add hcov ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hconn h0 (norm_nonneg _) (by positivity)))
    _ = C₀ * H := by ring
    _ ≤ (C₀ + Cg) * H := mul_le_mul_of_nonneg_right (by linarith) hH

/-- Internal: uniform-in-terminal-point row majorant for the actual residual against the
actual kernel and its plain terminal derivative, on a closed YM slab. -/
private theorem exists_intervalIntegrable_kernel_row_bound_on_closed_slab
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {s t T : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (hlag : t - s ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Ioc 0 T) B)
    (hYMs : IsYMFlowOn S (Icc s T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (y : Fin 2 → ℝ) (e : E) {c ρ : ℝ} (hc : 0 < c)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) (j : Fin 2) :
    let U := localizedRayParametrix act hSkew hYMs.1.continuousOn ψ χ y e
    let R (r : ℝ) (z : Torus2) := deriv (fun v => U v z) r - covLap act (B r) (U r) z
    ∃ bound : ℝ → ℝ, IntervalIntegrable bound volume s t ∧
      ∀ r ∈ Ioo s t, ∀ x w,
        ‖∫ z, inner ℝ w (torusPartial j (p r z t) x (R r z))‖ ≤ bound r * ‖w‖ ∧
        ‖∫ z, inner ℝ w (p r z t x (R r z))‖ ≤ bound r * ‖w‖ := by
  intro U R
  have hτ : 0 < t - s := sub_pos.2 hst
  have hLie : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v) := by
    intro X Y v
    simpa only [LinearMap.toContinuousBilinearMap_apply, sub_apply,
      ContinuousLinearMap.comp_apply] using congrArg (fun L : E →L[ℝ] E => L v) (hBracket X Y)
  have hYMst : IsYMFlowOn S (Icc s t) B :=
    ⟨hYMs.1.mono (prod_mono (Icc_subset_Icc_right ht) Subset.rfl),
      fun r hr => hYMs.2 r (interior_mono (Icc_subset_Icc_right ht) hr)⟩
  obtain ⟨Ck, hCk, hKer⟩ :=
    exists_norm_torusPartial_isCovHeatKernel_terminal_le_gaussian_of_closed_slab
    S act hLie hSkew hs hst ht hlag hYM hYMst hp j
  have hB₂ : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s t ×ˢ univ) :=
    (hYMs.1.mono (prod_mono (Icc_subset_Icc_right ht) Subset.rfl)).of_le (by simp)
  obtain ⟨ha, haBound⟩ := Proofs.continuousOn_sup_norm_and_bound
    (f := fun r z => covDivCurvature S (B r) z)
    (Proofs.continuous_backward_divergence S hst hB₂)
  obtain ⟨hf, hfBound⟩ := Proofs.continuousOn_sup_norm_and_bound
    (f := fun r z => curvature S (B r) z 0 1)
    (continuous_torusLift_slab (f := fun r z => curvature S (B r) z 0 1)
      (Proofs.backward_curvature_contDiff_one S hst hB₂ 0 1).continuousOn)
  let a (r : ℝ) := ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
  let f (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  have ha₀ (r : ℝ) : 0 ≤ a r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hf₀ (r : ℝ) : 0 ≤ f r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hTime (r : ℝ) (hr : r ∈ Ioo s t) (z : Torus2) (j : Fin 2) :
      ‖deriv (fun u => B u z) r j‖ ≤ a r := by
    have hr' : r ∈ interior (Icc s T) := by
      rw [interior_Icc]
      exact ⟨hr.1, hr.2.trans_le ht⟩
    rw [(hYMs.2 r hr' z).deriv]
    exact (PiLp.norm_apply_le (-covDivCurvature S (B r) z) j).trans
      (by simpa only [norm_neg] using haBound r (Ioo_subset_Icc_self hr) z)
  have hCurv (r : ℝ) (hr : r ∈ Ioo s t) (z : Torus2) (i j : Fin 2) :
      ‖curvature S (B r) z i j‖ ≤ f r := by
    fin_cases i <;> fin_cases j
    · rw [curvature_self, norm_zero]; exact hf₀ r
    · exact hfBound r (Ioo_subset_Icc_self hr) z
    · change ‖curvature S (B r) z 1 0‖ ≤ f r
      rw [curvature_swap S (B r) z 0 1, norm_neg]
      exact hfBound r (Ioo_subset_Icc_self hr) z
    · rw [curvature_self, norm_zero]; exact hf₀ r
  obtain ⟨C, hC, hRes⟩ := exists_norm_localizedRayParametrix_residual_le_weights_on_slab
    (n := n) (𝔤 := 𝔤) (E := E) (V := V) 0 hc hχs hχ hNear hχ₁
  have hRbound := hRes S act hSkew hBracket hst ht hlag hYMs y e hψ hρ hψρ hψχ
    (fun r _ => ha₀ r) (fun r _ => hf₀ r)
    (ha.intervalIntegrable_of_Icc hst.le) (hf.intervalIntegrable_of_Icc hst.le)
    ((hf.pow 2).intervalIntegrable_of_Icc hst.le) hTime hCurv
  let A := ∫ r in s..t, a r
  let F := Real.sqrt (∫ r in s..t, f r ^ 2)
  let N := (1 + ‖act.toContinuousBilinearMap‖) ^ 2
  let Ccut := C * N * (1 + A + F)
  let Cquad := C * N * ((A + F) ^ 2 + (t - s) ^ 10 * (A + F))
  let Clin := C * N * A
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hst.le (fun r _ => ha₀ r)
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hCcut : 0 ≤ Ccut := by dsimp only [Ccut, N]; positivity
  have hCquad : 0 ≤ Cquad := by dsimp only [Cquad, N]; positivity
  have hClin : 0 ≤ Clin := by dsimp only [Clin, N]; positivity
  obtain ⟨Cw, hCw, hSpace⟩ := exists_parametrix_gradient_spatial_convolution_weights_le 0
  let Cs := Cquad + Clin + Ccut
  let Λ := Ck * ‖e‖ * Cw * Cs / (t - s)
  refine ⟨fun r => Λ * (1 / (Real.sqrt (r - s) * Real.sqrt (t - r))), ?_, ?_⟩
  · obtain ⟨hI, -⟩ := integrableOn_inv_sqrt_mul_inv_sqrt_and_integral_le hτ
    have h0 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).2 hI).comp_sub_right s
    have h1 : IntervalIntegrable (fun r => 1 / (Real.sqrt (r - s) * Real.sqrt (t - r)))
        volume s t := by
      convert h0 using 1
      · funext r; simp only [sub_sub_sub_cancel_right]
      · ring
      · ring
    exact h1.const_mul Λ
  intro r hr x w
  have hρ0 : 0 < r - s := sub_pos.2 hr.1
  have hρτ : r - s < t - s := by linarith [hr.2]
  have hu : 0 < t - r := sub_pos.2 hr.2
  have hSpaceRow := hSpace hρ0 hρτ hlag x (torusProj y)
  simp only [sub_sub_sub_cancel_right, zero_add, pow_one, pow_zero, one_mul] at hSpaceRow
  obtain ⟨hQ, hL, hS⟩ := hSpaceRow
  let H := fun z : Torus2 => Real.exp (-‖x - z‖ ^ 2 / (16 * (t - r))) / Real.sqrt (t - r) ^ 3
  let K := fun z : Torus2 => torusHeatKernel (r - s) (z - torusProj y)
  let Qw := fun z => H z * K z * (1 + ‖z - torusProj y‖ / Real.sqrt (r - s)) ^ 2
  let Lw := fun z => H z * K z * (‖z - torusProj y‖ / (r - s))
  let Sw := fun z => H z * Real.exp (-‖z - torusProj y‖ ^ 2 / (16 * (r - s)))
  let g := fun z => ‖w‖ * (Ck * ‖e‖) * (Cquad * Qw z + Clin * Lw z + Ccut * Sw z)
  have hH0 (z) : 0 ≤ H z := by positivity
  have hHc : Continuous H := (Real.continuous_exp.comp
    (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _)).div_const _
  have hKc : Continuous K :=
    (continuous_torusHeatKernel hρ0).comp (continuous_id.sub continuous_const)
  have hdc : Continuous (fun z : Torus2 => ‖z - torusProj y‖) :=
    (continuous_id.sub continuous_const).norm
  have hQc : Continuous Qw :=
    (hHc.mul hKc).mul ((continuous_const.add (hdc.div_const _)).pow 2)
  have hLc : Continuous Lw := (hHc.mul hKc).mul (hdc.div_const _)
  have hSc : Continuous Sw :=
    hHc.mul (Real.continuous_exp.comp ((hdc.pow 2).neg.div_const _))
  have hI (f : Torus2 → ℝ) (hf : Continuous f) : Integrable f :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hQL := ((hI _ hQc).const_mul Cquad).add ((hI _ hLc).const_mul Clin)
  have hgI : Integrable g :=
    (hQL.add ((hI _ hSc).const_mul Ccut)).const_mul (‖w‖ * (Ck * ‖e‖))
  have hgInt : (∫ z, g z) = ‖w‖ * (Ck * ‖e‖) *
      (Cquad * (∫ z, Qw z) + Clin * (∫ z, Lw z) + Ccut * (∫ z, Sw z)) := by
    simp only [g]
    rw [integral_const_mul,
      integral_add (f := fun z => Cquad * Qw z + Clin * Lw z) hQL ((hI _ hSc).const_mul _),
      integral_add ((hI _ hQc).const_mul _) ((hI _ hLc).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hpt (Kf : Torus2 → E →L[ℝ] E) (hKf : ∀ z, ‖Kf z‖ ≤ Ck * H z) (z : Torus2) :
      ‖inner ℝ w (Kf z (R r z))‖ ≤ g z := by
    have hRz := hRbound (r - s) ⟨hρ0, hρτ⟩ z
    rw [show s + (r - s) = r by ring, pow_zero, one_mul] at hRz
    calc ‖inner ℝ w (Kf z (R r z))‖ ≤ ‖w‖ * ‖Kf z (R r z)‖ := norm_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖Kf z‖ * ‖R r z‖) :=
          mul_le_mul_of_nonneg_left ((Kf z).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖w‖ * ((Ck * H z) * ((Ccut * Real.exp (-‖z - torusProj y‖ ^ 2 / (16 * (r - s))) +
            Cquad * (K z * (1 + ‖z - torusProj y‖ / Real.sqrt (r - s)) ^ 2) +
            Clin * (K z * (‖z - torusProj y‖ / (r - s)))) * ‖e‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hKf z) hRz (norm_nonneg _)
            (mul_nonneg hCk (hH0 z))) (norm_nonneg _)
      _ = g z := by simp only [g, Qw, Lw, Sw]; ring
  -- Use one common integrable bound for the three time weights.
  let M := Cw * Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * (t - s))) /
    ((t - s) * Real.sqrt (t - r))
  have ha : 0 < Real.sqrt (r - s) := Real.sqrt_pos.2 hρ0
  have hb : 0 < Real.sqrt (t - r) := Real.sqrt_pos.2 hu
  have hM0 : 0 ≤ M := div_nonneg (mul_nonneg hCw.le (Real.exp_pos _).le)
    (mul_nonneg hτ.le hb.le)
  have hM : M ≤ Cw / ((t - s) * Real.sqrt (t - r)) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right hCw.le
      (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (sq_nonneg _)) (by positivity)))) (mul_nonneg hτ.le hb.le)
  have hia : 1 ≤ 1 / Real.sqrt (r - s) := by
    rw [le_div_iff₀ ha, one_mul]
    exact (Real.sqrt_le_sqrt (by linarith : r - s ≤ 1)).trans_eq Real.sqrt_one
  have hsum : Cquad * (∫ z, Qw z) + Clin * (∫ z, Lw z) + Ccut * (∫ z, Sw z) ≤
      M * (1 / Real.sqrt (r - s)) * Cs := by
    have h1 := mul_le_mul_of_nonneg_left (hQ.trans (le_mul_of_one_le_right hM0 hia)) hCquad
    have h2 := mul_le_mul_of_nonneg_left (hL.trans_eq (div_eq_mul_one_div _ _)) hClin
    have h3 := mul_le_mul_of_nonneg_left
      (hS.trans (mul_le_mul_of_nonneg_left (hlag.trans hia) hM0)) hCcut
    calc _ ≤ _ := add_le_add (add_le_add h1 h2) h3
      _ = _ := by ring
  have hfin (Kf : Torus2 → E →L[ℝ] E) (hKf : ∀ z, ‖Kf z‖ ≤ Ck * H z) :
      ‖∫ z, inner ℝ w (Kf z (R r z))‖ ≤
        Λ * (1 / (Real.sqrt (r - s) * Real.sqrt (t - r))) * ‖w‖ := by
    calc _ ≤ ∫ z, g z := norm_integral_le_of_norm_le hgI (Eventually.of_forall (hpt Kf hKf))
      _ = _ := hgInt
      _ ≤ ‖w‖ * (Ck * ‖e‖) *
          (Cw / ((t - s) * Real.sqrt (t - r)) * (1 / Real.sqrt (r - s)) * Cs) :=
          mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hM (by positivity)) (by positivity))) (by positivity)
      _ = _ := by
        dsimp only [Λ]
        field_simp [hτ.ne', ha.ne', hb.ne']
  exact ⟨hfin (fun z => torusPartial j (p r z t) x) fun z => (hKer r hr z x).1,
    hfin (fun z => p r z t x) fun z => (hKer r hr z x).2⟩

/-- The integrable row majorant for the scalar Duhamel derivative on a positive slab. -/
theorem exists_intervalIntegrable_kernel_row_bound_localizedRayParametrix_of_isYMFlowOn
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (hlag : t - s ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Ioc 0 T) B)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (y : Fin 2 → ℝ) (e : E) {c ρ : ℝ} (hc : 0 < c)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) (j : Fin 2) :
    let U := localizedRayParametrix act hSkew hB.continuousOn ψ χ y e
    let R (r : ℝ) (z : Torus2) := deriv (fun v => U v z) r - covLap act (B r) (U r) z
    ∃ bound : ℝ → ℝ, IntervalIntegrable bound volume s t ∧
      ∀ r ∈ Ioo s t, ∀ x w,
        ‖∫ z, inner ℝ w (torusPartial j (p r z t) x (R r z))‖ ≤ bound r * ‖w‖ ∧
        ‖∫ z, inner ℝ w (p r z t x (R r z))‖ ≤ bound r * ‖w‖ := by
  have hsub : Icc s T ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2⟩
  have hYMs : IsYMFlowOn S (Icc s T) B :=
    ⟨hB, fun r hr => hYM.2 r (interior_mono hsub hr)⟩
  exact exists_intervalIntegrable_kernel_row_bound_on_closed_slab
    S act hSkew hBracket hs.le hst ht hlag hYM hYMs hp y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁ j

/-- The terminal covariant derivative of the actual scalar parametrix is given by the
differentiated full-interval Duhamel integral on a positive Yang–Mills slab
(TeX L5266–5271). The residual and kernel estimates supply the integrability. -/
theorem inner_covD_localizedRayParametrix_sub_isCovHeatKernel_eq_integral_of_isYMFlowOn
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (hlag : t - s ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (y : Fin 2 → ℝ) (e : E) {c ρ : ℝ} (hc : 0 < c)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) (j : Fin 2) :
    let hsub : Icc s T ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2⟩
    let U := localizedRayParametrix act hSkew
      (hYM.1.continuousOn.mono (prod_mono hsub Subset.rfl)) ψ χ y e
    let R (r : ℝ) (z : Torus2) := deriv (fun v => U v z) r - covLap act (B r) (U r) z
    ∀ x w, inner ℝ w (covD act (B t) j (fun x' => U t x' - p s (torusProj y) t x' e) x) =
      ∫ r in s..t, ∫ z, inner ℝ w
        (covDTerminalKernel (kernelConnection act (B t) j) j (p r z t) x (R r z)) := by
  intro hsub U R
  have hLiftB := hYM.1.mono (prod_mono hsub Subset.rfl)
  obtain ⟨bound, hbound, hRow⟩ :=
    exists_intervalIntegrable_kernel_row_bound_localizedRayParametrix_of_isYMFlowOn
      S act hSkew hBracket hs hst ht hlag hYM hLiftB hp y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁ j
  have hR : ContinuousOn (fun q : ℝ × Torus2 => R q.1 q.2) (Ioo s t ×ˢ univ) := by
    have hLiftBt := hLiftB.mono (prod_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht)) Subset.rfl)
    exact continuousOn_time_derivative_sub_covLap_of_contDiffOn_lift act
      (hLiftBt.of_le (by simp)) (((contDiffOn_localizedRayParametrix_torusProj act hSkew hLiftB
        y e hψ hρ hψρ hχs hχ).mono
        (prod_mono (Ioo_subset_Ioo_right ht) Subset.rfl)).of_le (by simp))
  have hInt0 (x : Torus2) (w : E) : IntervalIntegrable
      (fun r => ∫ z, inner ℝ ((p r z t x).adjoint w) (R r z)) volume s t := by
    have hP : ContinuousOn (fun q : ℝ × Torus2 => (p q.1 q.2 t x).adjoint w) (Ioo s t ×ˢ univ) :=
      continuousOn_torus_slab_of_lift
        (contDiffOn_adjoint_kernel_sourceRow hs.le ht hp x w).continuousOn
    refine intervalIntegrable_of_continuousOn_Ioo_of_norm_le hst.le
      (continuousOn_integral_torus_of_continuousOn_slab _ (hP.inner hR)) (hbound.mul_const ‖w‖) ?_
    intro r hr
    simpa only [ContinuousLinearMap.adjoint_inner_left] using (hRow r hr x w).2
  exact inner_covD_localizedRayParametrix_sub_isCovHeatKernel_eq_integral_of_row_bound
    act hSkew hs hst ht hLiftB hp y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁ j hbound hInt0
    (fun r hr x w => (hRow r hr x w).1)

omit [FiniteDimensional ℝ 𝔤] in
private theorem continuousOn_covDTerminalKernel_isCovHeatKernel_source
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {s t T : ℝ} (hs : 0 ≤ s) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (j : Fin 2) (x : Torus2) :
    ContinuousOn (fun q : ℝ × Torus2 =>
      covDTerminalKernel (kernelConnection act (B t) j) j (p q.1 q.2 t) x)
      (Ioo s t ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  apply continuousOn_torus_slab_of_lift
  let lift (q : ℝ × (Fin 2 → ℝ)) := (q.1, q.2, ξ)
  have hLift : Continuous lift := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have hMaps : MapsTo lift (Ioo s t ×ˢ univ) (Ioo 0 t ×ˢ univ) :=
    fun _ hq => ⟨⟨hs.trans_lt hq.1.1, hq.1.2⟩, mem_univ _⟩
  have hKernel := ((contDiffOn_isCovHeatKernel_terminal_lift act ht hp).continuousOn.comp
    hLift.continuousOn hMaps)
  have hPartial := (continuousOn_torusPartial_isCovHeatKernel_terminal_lift act ht hp j).comp
    hLift.continuousOn hMaps
  exact hPartial.add (continuousOn_const.clm_comp hKernel)

private theorem exists_norm_covDTerminalKernel_isCovHeatKernel_le_gaussian_on_closed_slab :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      IsYMFlowOn S (Icc s t) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 ≤ s → s < t → t ≤ T → t - s ≤ 1 → ∀ (j : Fin 2), ∀ r ∈ Ioo s t, ∀ z x : Torus2,
      ‖covDTerminalKernel (kernelConnection act (B t) j) j (p r z t) x‖ ≤
        C * (1 + ‖act.toContinuousBilinearMap‖) *
          (1 + (curvNorm S B (fun r => curvature S (B r)) s t 0).toReal) *
          (Real.exp (-‖x - z‖ ^ 2 / (16 * (t - r))) / Real.sqrt (t - r) ^ 3) := by
  obtain ⟨C, hC, hWord⟩ :=
    Proofs.exists_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_gaussian
    (𝔨 := 𝔤) (E := E) (V := V) (n := n) 1
  refine ⟨4 * C, by positivity, ?_⟩
  intro S act hLie hSkew s t T B hYM hClosed p hp hs hst ht hlag j r hr z x
  let M := curvNorm S B (fun r => curvature S (B r)) s t 0
  let κ := ‖act.toContinuousBilinearMap‖
  let N := scalarTerminalWordCurvatureControl S act B r t 1
  let G := Real.exp (-‖x - z‖ ^ 2 / (16 * (t - r))) / Real.sqrt (t - r) ^ 3
  have hM : M ≠ ⊤ := curvNorm_curvature_zero_ne_top_of_isYMFlowOn_closed S hClosed hst
  have hMr : curvNorm S B (fun r => curvature S (B r)) r t 0 ≤ M :=
    curvNorm_mono_interval S B _ hr.1.le le_rfl 0
  have hr₀ := hs.trans_lt hr.1
  have hr₁ : t - r ≤ 1 := by linarith [hr.1]
  have hControl : ENNReal.ofReal N ≤ ENNReal.ofReal (4 * κ) *
      curvNorm S B (fun r => curvature S (B r)) r t 0 :=
    ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn S act hYM hr₀ hr.2 ht 1
  have hScalar : N ≤ 4 * κ * M.toReal := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    rw [ENNReal.ofReal_mul (show 0 ≤ 4 * κ by positivity), ENNReal.ofReal_toReal hM]
    exact hControl.trans (mul_le_mul_of_nonneg_left hMr zero_le)
  have hLoss : 1 + N ≤ 4 * (1 + κ) * (1 + M.toReal) := by
    have hκ : 0 ≤ κ := norm_nonneg act.toContinuousBilinearMap
    have hM₀ : 0 ≤ M.toReal := ENNReal.toReal_nonneg
    linarith only [hScalar, hκ, hM₀]
  calc
    _ ≤ C * (1 + N) * G := by
      simpa only [G, N, pow_one, Nat.reduceAdd, dist_eq_norm, mul_div_assoc,
        covariantDerivativeKernelWord] using
        hWord S act hLie hSkew hYM hp hr₀ hr.2 ht hr₁ z x [j] rfl
    _ ≤ C * (4 * (1 + κ) * (1 + M.toReal)) * G :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLoss hC.le)
        (by dsimp [G]; positivity)
    _ = _ := by change _ = 4 * C * (1 + κ) * (1 + M.toReal) * G; ring

/-- An integral estimate for a continuous residual pairing under the three differentiated
parametrix Gaussian weights. -/
private theorem exists_integrable_and_integral_norm_le_of_parametrix_gradient_weights (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 → ∀ (x y : Torus2)
      {G : ℝ × Torus2 → ℝ}, ContinuousOn G (Ioo 0 T ×ˢ univ) →
      ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      let μ := ((volume : Measure ℝ).restrict (Ioo 0 T)).prod (volume : Measure Torus2)
      let H := fun q : ℝ × Torus2 =>
        Real.exp (-‖x - q.2‖ ^ 2 / (16 * (T - q.1))) / Real.sqrt (T - q.1) ^ 3
      let K := fun q : ℝ × Torus2 => torusHeatKernel q.1 (q.2 - y)
      (∀ q ∈ Ioo 0 T ×ˢ (univ : Set Torus2), ‖G q‖ ≤
        a * (H q * K q * (1 + ‖q.2 - y‖ / Real.sqrt q.1) ^ 2) +
          b * (H q * K q * (‖q.2 - y‖ / q.1)) +
          c * (H q * (q.1 ^ k * Real.exp (-‖q.2 - y‖ ^ 2 / (16 * q.1))))) →
      Integrable G μ ∧ (∫ q, ‖G q‖ ∂μ) ≤
        C * Real.exp (-‖x - y‖ ^ 2 / (64 * T)) *
          (a / Real.sqrt T + b / T + c * T ^ k * Real.sqrt T) := by
  obtain ⟨C, hC, hWeights⟩ := exists_parametrix_gradient_timeSpace_convolution_weights_le k
  refine ⟨C, hC, ?_⟩
  intro T hT hT₁ x y G hG a b c ha hb hc μ H K hBound
  let Q (q : ℝ × Torus2) := H q * K q * (1 + ‖q.2 - y‖ / Real.sqrt q.1) ^ 2
  let L (q : ℝ × Torus2) := H q * K q * (‖q.2 - y‖ / q.1)
  let S (q : ℝ × Torus2) := H q * (q.1 ^ k * Real.exp (-‖q.2 - y‖ ^ 2 / (16 * q.1)))
  let W (q : ℝ × Torus2) := a * Q q + b * L q + c * S q
  let e := Real.exp (-‖x - y‖ ^ 2 / (64 * T))
  obtain ⟨hQ, hL, hS, hQB, hLB, hSB⟩ := hWeights hT hT₁ x y
  have hQa : Integrable (fun q => a * Q q) μ := hQ.const_mul a
  have hLb : Integrable (fun q => b * L q) μ := hL.const_mul b
  have hSc : Integrable (fun q => c * S q) μ := hS.const_mul c
  have hQL : Integrable (fun q => a * Q q + b * L q) μ := hQa.add hLb
  have hW : Integrable W μ := hQL.add hSc
  have hMeasure : μ = ((volume : Measure (ℝ × Torus2)).restrict (Ioo 0 T ×ˢ univ)) := by
    dsimp only [μ]
    rw [Measure.volume_eq_prod ℝ Torus2,
      ← Measure.restrict_univ (μ := (volume : Measure Torus2)), Measure.prod_restrict,
      Measure.restrict_univ]
  have hAES : AEStronglyMeasurable G μ :=
    hMeasure.symm ▸ hG.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hAE : ∀ᵐ q ∂μ, ‖G q‖ ≤ W q := by
    rw [hMeasure]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with q hq
    exact hBound q hq
  have hInt := hW.mono' hAES hAE
  refine ⟨hInt, (integral_mono_ae hInt.norm hW hAE).trans ?_⟩
  calc
    (∫ q, W q ∂μ) = a * (∫ q, Q q ∂μ) + b * (∫ q, L q ∂μ) + c * (∫ q, S q ∂μ) := by
      dsimp only [W]
      rw [integral_add hQL hSc, integral_add hQa hLb]
      simp only [integral_const_mul]
    _ ≤ a * (C * e / Real.sqrt T) + b * (C * e / T) + c * (C * T ^ k * Real.sqrt T * e) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hQB ha)
        (mul_le_mul_of_nonneg_left hLB hb)) (mul_le_mul_of_nonneg_left hSB hc)
    _ = _ := by ring

omit [FiniteDimensional ℝ E] in
/-- Integrate the three residual profiles against a differentiated Gaussian row. -/
private theorem exists_norm_le_of_parametrix_gradient_integral (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s t : ℝ}, 0 < t - s → t - s ≤ 1 → ∀ (x y : Torus2)
      {K : ℝ → Torus2 → E →L[ℝ] E} {R : ℝ → Torus2 → E} {v : E},
      ContinuousOn (fun q : ℝ × Torus2 => K q.1 q.2) (Ioo s t ×ˢ univ) →
      ContinuousOn (fun q : ℝ × Torus2 => R q.1 q.2) (Ioo s t ×ˢ univ) →
      ∀ {Z a b c : ℝ}, 0 ≤ Z → 0 ≤ a → 0 ≤ b → 0 ≤ c →
      let τ := t - s
      (∀ r ∈ Ioo 0 τ, ∀ z : Torus2, ‖K (s + r) z‖ ≤
        Z * (Real.exp (-‖x - z‖ ^ 2 / (16 * (τ - r))) / Real.sqrt (τ - r) ^ 3)) →
      (∀ r ∈ Ioo 0 τ, ∀ z : Torus2, ‖R (s + r) z‖ ≤
        a * (torusHeatKernel r (z - y) * (1 + ‖z - y‖ / Real.sqrt r) ^ 2) +
          b * (torusHeatKernel r (z - y) * (‖z - y‖ / r)) +
          c * (r ^ k * Real.exp (-‖z - y‖ ^ 2 / (16 * r)))) →
      (∀ w : E, inner ℝ w v = ∫ r in s..t, ∫ z, inner ℝ w (K r z (R r z))) →
      ‖v‖ ≤ C * Z * Real.exp (-‖x - y‖ ^ 2 / (64 * τ)) *
        (a / Real.sqrt τ + b / τ + c * τ ^ k * Real.sqrt τ) := by
  obtain ⟨C, hC, hIntegrate⟩ :=
    exists_integrable_and_integral_norm_le_of_parametrix_gradient_weights k
  refine ⟨C, hC, ?_⟩
  intro s t hτ hlag x y K R v hK hR Z a b c hZ ha hb hc τ hKernel hResidual hIdentity
  let J := Ioo (0 : ℝ) τ ×ˢ (univ : Set Torus2)
  let shift (q : ℝ × Torus2) := (s + q.1, q.2)
  have hShift : Continuous shift := (continuous_const.add continuous_fst).prodMk continuous_snd
  have hMaps : MapsTo shift J (Ioo s t ×ˢ univ) := by
    intro q hq
    have hr : q.1 ∈ Ioo 0 τ := hq.1
    have ht' : q.1 < t - s := hr.2
    exact ⟨⟨by linarith [hr.1], by linarith⟩, hq.2⟩
  let bound := C * Z * Real.exp (-‖x - y‖ ^ 2 / (64 * τ)) *
    (a / Real.sqrt τ + b / τ + c * τ ^ k * Real.sqrt τ)
  have hPair (w : E) : ‖inner ℝ w v‖ ≤ ‖w‖ * bound := by
    let G₀ (r : ℝ) (z : Torus2) := inner ℝ w (K r z (R r z))
    let G (q : ℝ × Torus2) := G₀ (s + q.1) q.2
    have hG₀ : ContinuousOn (fun q : ℝ × Torus2 => G₀ q.1 q.2) (Ioo s t ×ˢ univ) :=
      continuousOn_const.inner (hK.clm_apply hR)
    have hG : ContinuousOn G J := hG₀.comp hShift.continuousOn hMaps
    let D := ‖w‖ * Z
    have hD : 0 ≤ D := mul_nonneg (norm_nonneg _) hZ
    have hDom (q : ℝ × Torus2) (hq : q ∈ J) :
        let H := Real.exp (-‖x - q.2‖ ^ 2 / (16 * (τ - q.1))) / Real.sqrt (τ - q.1) ^ 3
        let Klag := torusHeatKernel q.1 (q.2 - y)
        ‖G q‖ ≤ (D * a) * (H * Klag * (1 + ‖q.2 - y‖ / Real.sqrt q.1) ^ 2) +
          (D * b) * (H * Klag * (‖q.2 - y‖ / q.1)) +
          (D * c) * (H * (q.1 ^ k * Real.exp (-‖q.2 - y‖ ^ 2 / (16 * q.1)))) := by
      intro H Klag
      let Q := Klag * (1 + ‖q.2 - y‖ / Real.sqrt q.1) ^ 2
      let L := Klag * (‖q.2 - y‖ / q.1)
      let S := q.1 ^ k * Real.exp (-‖q.2 - y‖ ^ 2 / (16 * q.1))
      have hK' : ‖K (s + q.1) q.2‖ ≤ Z * H := hKernel q.1 hq.1 q.2
      have hR' : ‖R (s + q.1) q.2‖ ≤ a * Q + b * L + c * S := hResidual q.1 hq.1 q.2
      calc
        ‖G q‖ ≤ ‖w‖ * (‖K (s + q.1) q.2‖ * ‖R (s + q.1) q.2‖) :=
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ ‖w‖ * (Z * H * (a * Q + b * L + c * S)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hK' hR' (norm_nonneg _) ((norm_nonneg _).trans hK')) (norm_nonneg _)
        _ = _ := by dsimp only [Q, L, S, D]; ring
    obtain ⟨hInt, hBound⟩ := hIntegrate hτ hlag x y hG
      (a := D * a) (b := D * b) (c := D * c)
      (mul_nonneg hD ha) (mul_nonneg hD hb) (mul_nonneg hD hc) hDom
    obtain ⟨_, hEq⟩ :=
      intervalIntegrable_and_integral_eq_prod_of_lag (sub_nonneg.mp hτ.le) (G := G₀) hInt
    have hId : inner ℝ w v = ∫ r in s..t, ∫ z, G₀ r z := hIdentity w
    rw [hId, hEq]
    exact (norm_integral_le_integral_norm _).trans
      (hBound.trans_eq (by dsimp only [D, bound]; ring))
  change ‖v‖ ≤ bound
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    dsimp only [bound]
    positivity
  have hm := hPair v
  rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), pow_two,
    mul_comm ‖v‖ bound] at hm
  exact le_of_mul_le_mul_right hm (norm_pos_iff.mpr hv)

private theorem parametrix_gradient_profile_le {τ A F : ℝ} (hτ : 0 < τ)
    (hlag : τ ≤ 1) (hA : 0 ≤ A) (hF : 0 ≤ F) :
    let N := (Real.sqrt τ * (A + F)) ^ 2 + Real.sqrt τ * A + τ ^ 10 * (1 + F)
    ((A + F) ^ 2 + τ ^ 10 * (A + F)) / Real.sqrt τ + A / τ +
      τ ^ 9 * Real.sqrt τ * (1 + A + F) ≤ 3 * (N / τ) / Real.sqrt τ := by
  intro N
  have hRoot : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have hLagPow : τ ^ 10 ≤ τ ^ 9 := by
    rw [show (10 : ℕ) = 9 + 1 by decide, pow_succ]
    exact mul_le_of_le_one_right (by positivity) hlag
  have hLagSqrt : τ ^ 10 ≤ Real.sqrt τ / τ :=
    (pow_le_one₀ hτ.le hlag).trans ((le_div_iff₀ hτ).2 (by
      rw [one_mul]
      exact Real.le_sqrt_of_sq_le (by
        simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hlag hτ.le)))
  have hAN : τ ^ 10 * A ≤ A * Real.sqrt τ / τ := by
    rw [mul_comm (τ ^ 10) A, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hLagSqrt hA
  have hFN : τ ^ 10 * (1 + 2 * F) ≤ 2 * (τ ^ 9 * (1 + F)) := by
    refine (mul_le_mul_of_nonneg_right hLagPow (show 0 ≤ 1 + 2 * F by positivity)).trans ?_
    nlinarith [pow_nonneg hτ.le 9]
  have hN : N / τ = (A + F) ^ 2 + A * Real.sqrt τ / τ + τ ^ 9 * (1 + F) := by
    dsimp only [N]
    have hsqrt := Real.sq_sqrt hτ.le
    field_simp [hτ.ne']
    linear_combination (A + F) ^ 2 * hsqrt
  have hSum :
      (A + F) ^ 2 + A * Real.sqrt τ / τ + τ ^ 10 * (A + F) + τ ^ 10 * (1 + A + F) ≤
        3 * (N / τ) := by
    rw [hN]
    have hN₀ : 0 ≤ τ ^ 9 * (1 + F) := by positivity
    linarith only [hAN, hFN, hN₀, sq_nonneg (A + F)]
  have hLin : (A * Real.sqrt τ / τ) / Real.sqrt τ = A / τ := by
    field_simp [hRoot.ne']
  have hRem : (τ ^ 10 * (1 + A + F)) / Real.sqrt τ =
      τ ^ 9 * Real.sqrt τ * (1 + A + F) := by
    apply (div_eq_iff hRoot.ne').2
    rw [show (10 : ℕ) = 9 + 1 by decide, pow_succ]
    linear_combination -τ ^ 9 * (1 + A + F) * Real.sq_sqrt hτ.le
  refine le_trans ?_ (div_le_div_of_nonneg_right hSum hRoot.le)
  rw [add_div, add_div, hRem, add_div, add_div, hLin]
  ring_nf
  rfl

/-- The quantitative derivative bound depends on the differentiated residual pairing,
so it applies to either the positive-source kernel or its closed-source endpoint. -/
private theorem exists_norm_covD_parametrixDifference_le_of_pairing
    {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
      (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
      {s t T : ℝ} (_hs : 0 ≤ s) (_hst : s < t) (_ht : t ≤ T) (_hlag : t - s ≤ 1)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (_hYM : IsYMFlowOn S (Ioc 0 T) B)
      (hYMs : IsYMFlowOn S (Icc s T) B)
      {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (_hp : IsCovHeatKernel act T B p)
      (y : Fin 2 → ℝ) (e : E) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
      (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (j : Fin 2) (x : Torus2) (g : Torus2 → E),
      let U := localizedRayParametrix act hSkew hYMs.1.continuousOn ψ χ y e
      let R (r : ℝ) (z : Torus2) := deriv (fun v => U v z) r - covLap act (B r) (U r) z
      let τ := t - s
      let A := ∫ r in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
      let F := Real.sqrt (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2)
      let N := (Real.sqrt τ * (A + F)) ^ 2 + Real.sqrt τ * A + τ ^ 10 * (1 + F)
      let M := (curvNorm S B (fun r => curvature S (B r)) s t 0).toReal
      (∀ w, inner ℝ w (covD act (B t) j g x) =
        ∫ r in s..t, ∫ z, inner ℝ w
          (covDTerminalKernel (kernelConnection act (B t) j) j (p r z t) x (R r z))) →
      ‖covD act (B t) j g x‖ ≤
        C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 * (1 + M) * ‖e‖ *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) * (N / (τ * Real.sqrt τ)) := by
  obtain ⟨Cres, hCres, hResidual⟩ := exists_norm_localizedRayParametrix_residual_le_weights_on_slab
    (n := n) (𝔤 := 𝔤) (V := V) (E := E) 9 hc hχs hχ hNear hχ₁
  obtain ⟨Cker, hCker, hKernel⟩ :=
    exists_norm_covDTerminalKernel_isCovHeatKernel_le_gaussian_on_closed_slab
      (n := n) (𝔤 := 𝔤) (V := V) (E := E)
  obtain ⟨Cint, hCint, hEstimate⟩ := exists_norm_le_of_parametrix_gradient_integral (E := E) 9
  let C := Cint * Cres * Cker
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨3 * C, by positivity, ?_⟩
  intro S act hSkew hBracket s t T hs hst ht hlag B hYM hYMs p hp y e ψ hψ ρ hρ hψρ hψχ
    j x g U R τ A F N M hDiff
  have hB₂ : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s t ×ˢ univ) :=
    (hYMs.1.mono (prod_mono (Icc_subset_Icc_right ht) Subset.rfl)).of_le (by simp)
  obtain ⟨ha, haBound⟩ := Proofs.continuousOn_sup_norm_and_bound
    (f := fun r z => covDivCurvature S (B r) z)
    (Proofs.continuous_backward_divergence S hst hB₂)
  obtain ⟨hf, hfBound⟩ := Proofs.continuousOn_sup_norm_and_bound
    (f := fun r z => curvature S (B r) z 0 1)
    (continuous_torusLift_slab (f := fun r z => curvature S (B r) z 0 1)
      (Proofs.backward_curvature_contDiff_one S hst hB₂ 0 1).continuousOn)
  let a (r : ℝ) := ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
  let f (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  have ha₀ (r : ℝ) : 0 ≤ a r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hf₀ (r : ℝ) : 0 ≤ f r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hTime (r : ℝ) (hr : r ∈ Ioo s t) (z : Torus2) (j : Fin 2) :
      ‖deriv (fun u => B u z) r j‖ ≤ a r := by
    have hr' : r ∈ interior (Icc s T) := by
      rw [interior_Icc]
      exact ⟨hr.1, hr.2.trans_le ht⟩
    rw [(hYMs.2 r hr' z).deriv]
    exact (PiLp.norm_apply_le (-covDivCurvature S (B r) z) j).trans
      (by simpa only [norm_neg] using haBound r (Ioo_subset_Icc_self hr) z)
  have hCurv (r : ℝ) (hr : r ∈ Ioo s t) (z : Torus2) (i j : Fin 2) :
      ‖curvature S (B r) z i j‖ ≤ f r := by
    fin_cases i <;> fin_cases j
    · rw [curvature_self, norm_zero]; exact hf₀ r
    · exact hfBound r (Ioo_subset_Icc_self hr) z
    · change ‖curvature S (B r) z 1 0‖ ≤ f r
      rw [curvature_swap S (B r) z 0 1, norm_neg]
      exact hfBound r (Ioo_subset_Icc_self hr) z
    · rw [curvature_self, norm_zero]; exact hf₀ r
  have hτ : 0 < τ := sub_pos.2 hst
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg_of_forall hst.le ha₀
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let κ := ‖act.toContinuousBilinearMap‖
  have hκ : 0 ≤ κ := norm_nonneg act.toContinuousBilinearMap
  have hYMst : IsYMFlowOn S (Icc s t) B :=
    ⟨hYMs.1.mono (prod_mono (Icc_subset_Icc_right ht) Subset.rfl),
      fun r hr => hYMs.2 r (interior_mono (Icc_subset_Icc_right ht) hr)⟩
  have hLie : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v) := by
    intro X Y v
    simpa only [LinearMap.toContinuousBilinearMap_apply, sub_apply,
      ContinuousLinearMap.comp_apply] using congrArg (fun L : E →L[ℝ] E => L v) (hBracket X Y)
  have hPoint := hResidual S act hSkew hBracket hst ht hlag hYMs y e hψ hρ hψρ hψχ
    (fun r _ => ha₀ r) (fun r _ => hf₀ r)
    (ha.intervalIntegrable_of_Icc hst.le) (hf.intervalIntegrable_of_Icc hst.le)
    ((hf.pow 2).intervalIntegrable_of_Icc hst.le) hTime hCurv
  let K (r : ℝ) (z : Torus2) := covDTerminalKernel (kernelConnection act (B t) j) j (p r z t) x
  have hK : ContinuousOn (fun q : ℝ × Torus2 => K q.1 q.2) (Ioo s t ×ˢ univ) :=
    continuousOn_covDTerminalKernel_isCovHeatKernel_source act hs ht hp j x
  have hR : ContinuousOn (fun q : ℝ × Torus2 => R q.1 q.2) (Ioo s t ×ˢ univ) := by
    have hLiftBt := hYMs.1.mono (prod_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht)) Subset.rfl)
    exact continuousOn_time_derivative_sub_covLap_of_contDiffOn_lift act
      (hLiftBt.of_le (by simp))
      (((contDiffOn_localizedRayParametrix_torusProj act hSkew hYMs.1
        y e hψ hρ hψρ hχs hχ).mono
        (prod_mono (Ioo_subset_Ioo_right ht) Subset.rfl)).of_le (by simp))
  let Z := Cker * (1 + κ) * (1 + M)
  let D := Cres * (1 + κ) ^ 2 * ‖e‖
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let v := covD act (B t) j g x
  have hKernelLag (r : ℝ) (hr : r ∈ Ioo 0 τ) (z : Torus2) :
      ‖K (s + r) z‖ ≤ Z * (Real.exp (-‖x - z‖ ^ 2 / (16 * (τ - r))) /
        Real.sqrt (τ - r) ^ 3) := by
    have hr' : s + r ∈ Ioo s t := by
      constructor <;> dsimp only [τ] at hr <;> linarith [hr.1, hr.2]
    have h := hKernel S act hLie hSkew hYM hYMst hp hs hst ht hlag j (s + r) hr' z x
    rw [show t - (s + r) = τ - r by dsimp only [τ]; ring] at h
    exact h
  have hRaw := hEstimate hτ hlag x (torusProj y) (K := K) (R := R) (v := v) hK hR
    (Z := Z) (a := D * ((A + F) ^ 2 + τ ^ 10 * (A + F))) (b := D * A)
    (c := D * (1 + A + F)) hZ (by positivity) (by positivity) (by positivity)
    hKernelLag (fun r hr z => (hPoint r hr z).trans_eq (by dsimp only [D]; ring)) hDiff
  have hBound : ‖v‖ ≤ C * (1 + κ) ^ 3 * (1 + M) * ‖e‖ *
      Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) *
        (((A + F) ^ 2 + τ ^ 10 * (A + F)) / Real.sqrt τ + A / τ +
          τ ^ 9 * Real.sqrt τ * (1 + A + F)) :=
    hRaw.trans_eq (by dsimp only [Z, D, C]; ring)
  refine hBound.trans ?_
  have hProfile := parametrix_gradient_profile_le hτ hlag hA hF
  let P := C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 * (1 + M) * ‖e‖ *
    Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ))
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  calc
    _ ≤ P * (3 * (N / τ) / Real.sqrt τ) :=
      mul_le_mul_of_nonneg_left hProfile hP
    _ = 3 * P * (N / (τ * Real.sqrt τ)) := by
      rw [mul_div_assoc, div_div, ← mul_assoc, mul_comm P 3]
    _ = _ := by simp only [P, mul_assoc]

/-- The first-order scalar parametrix error on a positive Yang–Mills slab.
The coefficient uses the actual time and curvature norms (TeX lines 5135–5147 and 5267–5271). -/
theorem exists_norm_covD_localizedRayParametrix_sub_isCovHeatKernel_le_of_isYMFlowOn
    {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
      (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
      {s t T : ℝ} (hs : 0 < s) (_hst : s < t) (_ht : t ≤ T) (_hlag : t - s ≤ 1)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Ioc 0 T) B)
      {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (_hp : IsCovHeatKernel act T B p)
      (y : Fin 2 → ℝ) (e : E) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
      (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (j : Fin 2) (x : Torus2),
      let hsub : Icc s T ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2⟩
      let U := localizedRayParametrix act hSkew
        (hYM.1.continuousOn.mono (prod_mono hsub Subset.rfl)) ψ χ y e
      let τ := t - s
      let A := ∫ r in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
      let F := Real.sqrt (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2)
      let N := (Real.sqrt τ * (A + F)) ^ 2 + Real.sqrt τ * A + τ ^ 10 * (1 + F)
      let M := (curvNorm S B (fun r => curvature S (B r)) s t 0).toReal
      ‖covD act (B t) j (fun z => U t z - p s (torusProj y) t z e) x‖ ≤
        C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 * (1 + M) * ‖e‖ *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) * (N / (τ * Real.sqrt τ)) := by
  obtain ⟨C, hC, hApprox⟩ := exists_norm_covD_parametrixDifference_le_of_pairing
    (n := n) (V := V) (𝔤 := 𝔤) (E := E) hc hχs hχ hNear hχ₁
  refine ⟨C, hC, ?_⟩
  intro S act hSkew hBracket s t T hs hst ht hlag B hYM p hp y e ψ hψ ρ hρ hψρ hψχ
    j x hsub U τ A F N M
  have hYMs : IsYMFlowOn S (Icc s T) B :=
    ⟨hYM.1.mono (prod_mono hsub Subset.rfl), fun r hr => hYM.2 r (interior_mono hsub hr)⟩
  exact hApprox S act hSkew hBracket hs.le hst ht hlag hYM hYMs hp y e hψ hρ hψρ hψχ
    j x (fun z => U t z - p s (torusProj y) t z e)
    (inner_covD_localizedRayParametrix_sub_isCovHeatKernel_eq_integral_of_isYMFlowOn
      S act hSkew hBracket hs hst ht hlag hYM hp y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁ j x)

/-- The terminal scalar gradient error at a smooth closed time-zero source
(TeX L5146 and L5267–5271). The endpoint column comes from the positive-source kernel. -/
theorem exists_norm_covD_localizedRayParametrix_sub_isCovHeatKernel_le_of_isYMFlowOn_at_zero
    {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
      (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
      {t T : ℝ} (_ht₀ : 0 < t) (_ht : t ≤ T) (_ht₁ : t ≤ 1)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hYMs : IsYMFlowOn S (Icc 0 T) B)
      {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (_hp : IsCovHeatKernel act T B p)
      (y : Fin 2 → ℝ) (e : E) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
      (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (j : Fin 2),
      ∃ K : ℝ → Torus2 → Torus2 → E →L[ℝ] E,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
            K q.1 (torusProj q.2.1) (torusProj q.2.2))
          (Icc 0 (t / 2) ×ˢ univ) ∧
        (∀ r ∈ Ioc 0 (t / 2), ∀ z x, K r z x = p r z t x) ∧
        ∀ x : Torus2,
      let s : ℝ := 0
      let U := localizedRayParametrix act hSkew hYMs.1.continuousOn ψ χ y e
      let τ := t - s
      let A := ∫ r in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
      let F := Real.sqrt (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2)
      let N := (Real.sqrt τ * (A + F)) ^ 2 + Real.sqrt τ * A + τ ^ 10 * (1 + F)
      let M := (curvNorm S B (fun r => curvature S (B r)) s t 0).toReal
      ‖covD act (B t) j (fun z => U t z - K 0 (torusProj y) z e) x‖ ≤
        C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 * (1 + M) * ‖e‖ *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) * (N / (τ * Real.sqrt τ)) := by
  obtain ⟨C, hC, hApprox⟩ := exists_norm_covD_parametrixDifference_le_of_pairing
    (n := n) (V := V) (𝔤 := 𝔤) (E := E) hc hχs hχ hNear hχ₁
  refine ⟨C, hC, ?_⟩
  intro S act hSkew hBracket t T ht₀ ht ht₁ B hYMs p hp y e ψ hψ ρ hρ hψρ hψχ j
  have hYM : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hYMs.1.mono (prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hYMs.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  have hlag : t - 0 ≤ 1 := by simpa only [sub_zero] using ht₁
  have hLiftB := hYMs.1
  let U := localizedRayParametrix act hSkew hLiftB.continuousOn ψ χ y e
  let R (r : ℝ) (z : Torus2) := deriv (fun v => U v z) r - covLap act (B r) (U r) z
  obtain ⟨bound, hbound, hRow⟩ :=
    exists_intervalIntegrable_kernel_row_bound_on_closed_slab S act hSkew hBracket
      (s := 0) le_rfl ht₀ ht hlag hYM hYMs hp y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁ j
  have hR : ContinuousOn (fun q : ℝ × Torus2 => R q.1 q.2) (Ioo 0 t ×ˢ univ) := by
    have hLiftBt := hLiftB.mono (prod_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht)) Subset.rfl)
    exact continuousOn_time_derivative_sub_covLap_of_contDiffOn_lift act
      (hLiftBt.of_le (by simp)) (((contDiffOn_localizedRayParametrix_torusProj act hSkew hLiftB
        y e hψ hρ hψρ hχs hχ).mono
        (prod_mono (Ioo_subset_Ioo_right ht) Subset.rfl)).of_le (by simp))
  have hInt0 (x : Torus2) (w : E) : IntervalIntegrable
      (fun r => ∫ z, inner ℝ ((p r z t x).adjoint w) (R r z)) volume 0 t := by
    have hP : ContinuousOn (fun q : ℝ × Torus2 => (p q.1 q.2 t x).adjoint w) (Ioo 0 t ×ˢ univ) :=
      continuousOn_torus_slab_of_lift
        (contDiffOn_adjoint_kernel_sourceRow le_rfl ht hp x w).continuousOn
    refine intervalIntegrable_of_continuousOn_Ioo_of_norm_le ht₀.le
      (continuousOn_integral_torus_of_continuousOn_slab _ (hP.inner hR)) (hbound.mul_const ‖w‖) ?_
    intro r hr
    simpa only [ContinuousLinearMap.adjoint_inner_left] using (hRow r hr x w).2
  obtain ⟨K, hK, hAgree, hDiff⟩ :=
    inner_covD_localizedRayParametrix_sub_isCovHeatKernel_eq_integral_of_row_bound_at_zero
      act hSkew ht₀ ht hLiftB hp y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁ j hbound hInt0
      (fun r hr x w => (hRow r hr x w).1)
  refine ⟨K, hK, hAgree, fun x => ?_⟩
  exact hApprox S act hSkew hBracket (s := 0) le_rfl ht₀ ht hlag hYM hYMs hp y e
    hψ hρ hψρ hψχ j x (fun z => U t z - K 0 (torusProj y) z e) (hDiff x)

omit [FiniteDimensional ℝ E] in
private theorem eq_closedSourceKernel_zero {t : ℝ} (ht : 0 < t)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    {K L : ℝ → Torus2 → Torus2 → E →L[ℝ] E}
    (hK : ContinuousOn
      (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => K q.1 (torusProj q.2.1) (torusProj q.2.2))
      (Icc 0 (t / 2) ×ˢ univ))
    (hL : ContinuousOn
      (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => L q.1 (torusProj q.2.1) (torusProj q.2.2))
      (Icc 0 (t / 2) ×ˢ univ))
    (hKp : ∀ r ∈ Ioc 0 (t / 2), ∀ y x, K r y x = p r y t x)
    (hLp : ∀ r ∈ Ioc 0 (t / 2), ∀ y x, L r y x = p r y t x) :
    K 0 = L 0 := by
  ext y x : 2
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let f : ℝ → ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun r => (r, η, ξ)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have hMap : MapsTo f (Icc 0 (t / 2)) (Icc 0 (t / 2) ×ˢ univ) :=
    fun _ hr => ⟨hr, mem_univ _⟩
  have hzero : (0 : ℝ) ∈ Icc 0 (t / 2) := ⟨le_rfl, (half_pos ht).le⟩
  have hIoo : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (t / 2) := Ioo_mem_nhdsGT (half_pos ht)
  have hEventually : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc 0 (t / 2) :=
    hIoo.mono fun _ hr => ⟨hr.1, hr.2.le⟩
  have hF : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 (t / 2)] 0 :=
    le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (hEventually.mono fun _ hr => Ioc_subset_Icc_self hr))
  have hKt : Tendsto (fun r => p r (torusProj η) t (torusProj ξ)) (𝓝[>] 0)
      (𝓝 (K 0 (torusProj η) (torusProj ξ))) :=
    (((hK.comp hf.continuousOn hMap) 0 hzero).mono_left hF).congr'
      (hEventually.mono fun r hr => hKp r hr _ _)
  have hLt : Tendsto (fun r => p r (torusProj η) t (torusProj ξ)) (𝓝[>] 0)
      (𝓝 (L 0 (torusProj η) (torusProj ξ))) :=
    (((hL.comp hf.continuousOn hMap) 0 hzero).mono_left hF).congr'
      (hEventually.mono fun r hr => hLp r hr _ _)
  exact tendsto_nhds_unique hKt hLt

/-- The value and every terminal derivative estimate concern one smooth closed-source column. -/
theorem exists_closedSourceKernel_scalar_parametrix_estimates
    {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ (S : YMHSetting n 𝔤 V)
      (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
      (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
      {t T : ℝ} (_ht₀ : 0 < t) (_ht : t ≤ T) (_ht₁ : t ≤ 1)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Icc 0 T) B)
      {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (_hp : IsCovHeatKernel act T B p)
      (y : Fin 2 → ℝ) (e : E) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
      (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1),
      ∃ K : ℝ → Torus2 → Torus2 → E →L[ℝ] E,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
          K q.1 (torusProj q.2.1) (torusProj q.2.2)) (Icc 0 (t / 2) ×ˢ univ) ∧
        (∀ r ∈ Ioc 0 (t / 2), ∀ z x, K r z x = p r z t x) ∧
        ∀ x : Torus2,
          let U := localizedRayParametrix act hSkew hYM.1.continuousOn ψ χ y e
          let A := ∫ r in 0..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
          let F := Real.sqrt (∫ r in 0..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2)
          let N := (Real.sqrt t * (A + F)) ^ 2 + Real.sqrt t * A + t ^ 10 * (1 + F)
          let M := (curvNorm S B (fun r => curvature S (B r)) 0 t 0).toReal
          let G := ‖e‖ * Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * t))
          ‖K 0 (torusProj y) x e - U t x‖ ≤ C₀ * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 * G *
            (N / t) ∧
          ∀ j : Fin 2,
            ‖covD act (B t) j (fun z => U t z - K 0 (torusProj y) z e) x‖ ≤
              C₁ * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 * (1 + M) * G *
                (N / (t * Real.sqrt t)) := by
  obtain ⟨C₀, hC₀, hValue⟩ :=
    exists_norm_covHeatKernel_apply_sub_localizedRayParametrix_le_of_isYMFlowOn_at_zero
      (n := n) (𝔤 := 𝔤) (V := V) (E := E) hc hχs hχ hNear hχ₁
  obtain ⟨C₁, hC₁, hGrad⟩ :=
    exists_norm_covD_localizedRayParametrix_sub_isCovHeatKernel_le_of_isYMFlowOn_at_zero
      (n := n) (𝔤 := 𝔤) (V := V) (E := E) hc hχs hχ hNear hχ₁
  refine ⟨C₀, C₁, hC₀, hC₁, ?_⟩
  intro S act hSkew hBracket t T ht₀ ht ht₁ B hYM p hp y e ψ hψ ρ hρ hψρ hψχ
  obtain ⟨K, hK, hKp, hKval⟩ :=
    hValue S act hSkew hBracket ht₀ ht ht₁ hYM hp y e hψ hρ hψρ hψχ
  refine ⟨K, hK, hKp, fun x => ?_⟩
  refine ⟨by simpa only [mul_assoc] using hKval x, fun j => ?_⟩
  obtain ⟨L, hL, hLp, hLgrad⟩ :=
    hGrad S act hSkew hBracket ht₀ ht ht₁ hYM hp y e hψ hρ hψρ hψχ j
  have hEq := eq_closedSourceKernel_zero ht₀ hL.continuousOn hK.continuousOn hLp hKp
  have h := hLgrad x
  rw [hEq] at h
  simpa only [sub_zero, mul_assoc] using h

end CurvatureControl

end YangMillsGlobal

end
