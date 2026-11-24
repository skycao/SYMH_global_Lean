module

public import YangMillsGlobal.Heat.StationaryMehlerRemainderRepresentation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import YangMillsGlobal.Heat.StationaryMehlerTerminalTrace

/-! # Time integrability of the localized Mehler forcing pairing

The residual is continuous and supported by the original cutoff. For times
bounded away from zero, the spatial mass of the phased kernel controls its
pairing uniformly up to the terminal time. -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

private theorem contDiffOn_planePartialV_uncurry
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {u : ℝ → (Fin 2 → ℝ) → F} {m : ℕ∞ω}
    (hu : ContDiffOn ℝ (m + 1) (Function.uncurry u) (Ioo a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (fun p : ℝ × (Fin 2 → ℝ) => planePartialV j (u p.1) p.2)
      (Ioo a b ×ˢ univ) := by
  have ho : IsOpen (Ioo a b ×ˢ (univ : Set (Fin 2 → ℝ))) := isOpen_Ioo.prod isOpen_univ
  have hF := (hu.fderiv_of_isOpen ho le_rfl).clm_apply
    (contDiffOn_const (c := ((0 : ℝ), (Pi.single j 1 : Fin 2 → ℝ))))
  refine hF.congr ?_
  intro p hp
  have hd := (hu.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have hs := hd.hasFDerivAt.comp p.2
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
  change HasFDerivAt (u p.1) _ p.2 at hs
  rw [planePartialV_eq_fderiv hs.differentiableAt j, hs.fderiv]
  rfl

private theorem continuousOn_stationaryPhasedOpV_uncurry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : E →ₗ[ℝ] E) {a b : ℝ} {u : ℝ → (Fin 2 → ℝ) → OneFormVal E}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ioo a b ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => stationaryPhasedOpV X (u p.1) p.2)
      (Ioo a b ×ˢ univ) := by
  have hP (j : Fin 2) : ContDiffOn ℝ 1
      (fun p : ℝ × (Fin 2 → ℝ) => planePartialV j (u p.1) p.2) (Ioo a b ×ˢ univ) :=
    contDiffOn_planePartialV_uncurry (m := 1) (by simpa only [one_add_one_eq_two] using hu) j
  have hPP (j : Fin 2) : ContinuousOn
      (fun p : ℝ × (Fin 2 → ℝ) => planePartialV j (planePartialV j (u p.1)) p.2)
      (Ioo a b ×ˢ univ) := by
    have hFirst : ContDiffOn ℝ ((0 : ℕ∞ω) + 1)
        (Function.uncurry fun t z => planePartialV j (u t) z) (Ioo a b ×ˢ univ) := by
      rw [zero_add]
      change ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => planePartialV j (u p.1) p.2)
        (Ioo a b ×ˢ univ)
      exact hP j
    exact (contDiffOn_planePartialV_uncurry hFirst j).continuousOn
  have hLap : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => planeLapV (u p.1) p.2)
      (Ioo a b ×ˢ univ) := by
    unfold planeLapV
    exact continuousOn_finsetSum _ fun j _ => hPP j
  have hAng : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => planeAngularV (u p.1) p.2)
      (Ioo a b ×ˢ univ) := by
    have hcoord (i : Fin 2) : Continuous (fun p : ℝ × (Fin 2 → ℝ) => p.2 i) :=
      (continuous_apply i).comp continuous_snd
    refine (((hcoord 1).neg.continuousOn.smul (hP 0).continuousOn).add
      ((hcoord 0).continuousOn.smul (hP 1).continuousOn)).congr ?_
    intro p hp
    have hs : ContDiff ℝ 2 (u p.1) :=
      hu.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z => ⟨hp.1, mem_univ z⟩)
    exact planeAngularV_eq_partials ((hs.differentiable (by norm_num)) p.2)
  have hRot : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => rotBlock X (u p.1 p.2))
      (Ioo a b ×ˢ univ) := by
    simpa only [Function.comp_def, Function.uncurry, rotBlockLin_apply] using
      (rotBlockLin X).continuous_of_finiteDimensional.comp_continuousOn hu.continuousOn
  have hSquare : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => diagBlock (X ∘ₗ X) (u p.1 p.2))
      (Ioo a b ×ˢ univ) := by
    simpa only [Function.comp_def, Function.uncurry, diagBlockCLM_apply] using
      (diagBlockCLM (X ∘ₗ X)).continuous.comp_continuousOn hu.continuousOn
  have hDiag : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      diagBlock X (planeAngularV (u p.1) p.2)) (Ioo a b ×ˢ univ) := by
    simpa only [Function.comp_def, diagBlockCLM_apply] using
      (diagBlockCLM X).continuous.comp_continuousOn hAng
  unfold stationaryPhasedOpV
  exact ((hLap.add ((continuous_const (y := (2 : ℝ))).continuousOn.smul hRot)).add
    (((continuous_planeSq.comp continuous_snd).div_const 4).continuousOn.smul hSquare)).add hDiag

private theorem tsupport_planePartialV_subset
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin 2 → ℝ) → F} (hf : Differentiable ℝ f) (j : Fin 2) :
    tsupport (planePartialV j f) ⊆ tsupport f := by
  rw [show planePartialV j f = fun z => fderiv ℝ f z (Pi.single j 1) from
    funext fun z => planePartialV_eq_fderiv (hf z) j]
  exact tsupport_fderiv_apply_subset ℝ (Pi.single j 1)

private theorem stationaryPhasedOpV_eq_zero_of_notMem_tsupport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : E →ₗ[ℝ] E) {f : (Fin 2 → ℝ) → OneFormVal E} (hf : ContDiff ℝ 2 f)
    {z : Fin 2 → ℝ} (hz : z ∉ tsupport f) : stationaryPhasedOpV X f z = 0 := by
  have hD := hf.differentiable (by norm_num)
  have hP (j : Fin 2) : planePartialV j f z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (tsupport_planePartialV_subset hD j h))
  have hPP (j : Fin 2) : planePartialV j (planePartialV j f) z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (tsupport_planePartialV_subset hD j
      (tsupport_planePartialV_subset ((contDiff_planePartialV hf j).differentiable (by simp))
        j h)))
  simp only [stationaryPhasedOpV, planeLapV, hPP, Finset.sum_const_zero,
    planeAngularV_eq_partials (hD z), hP, image_eq_zero_of_notMem_tsupport hz, smul_zero,
    zero_add, ← rotBlockLin_apply, ← diagBlockCLM_apply, map_zero]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The residual of the actual localized Mehler remainder paired with the
backward phased column is integrable in time up to the terminal endpoint
on any window with positive lower endpoint. -/
theorem intervalIntegrable_localizedMehler_residual_pairing_terminal
    (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ) (e : OneFormVal 𝔤)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hχ : ContDiff ℝ 2 χ) (hχs : HasCompactSupport χ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T)
    (x : Fin 2 → ℝ) (w : OneFormVal 𝔤) :
    let u := localizedMehlerTimeZeroRemainder S hB q y e ψ χ
    let X := curvature S (B 0) (torusProj y) 0 1
    let v (s : ℝ) (z : Fin 2 → ℝ) :=
      (stationaryMehlerFTheta (S.bracket X) (S.inner_bracket_left X) s z b x).adjoint w
    let g (s : ℝ) (z : Fin 2 → ℝ) :=
      deriv (fun r => u r z) s - stationaryPhasedOpV (S.bracket X) (u s) z
    IntervalIntegrable (fun s => ∫ z, inner ℝ (g s z) (v s z)) volume a b := by
  intro u X v g
  have hU : ContDiffOn ℝ 2 (Function.uncurry u) (Ioo 0 T ×ˢ univ) :=
    contDiffOn_localizedMehlerTimeZeroRemainder S hB hq y e hψ hρ hψρ hχ
  have hG : ContinuousOn (Function.uncurry g) (Ioo 0 T ×ˢ univ) :=
    (continuousOn_deriv_localizedMehlerTimeZeroRemainder S hB hq y e hψ hρ hψρ hχ).sub
      (continuousOn_stationaryPhasedOpV_uncurry (S.bracket X) hU)
  have hZero (s : ℝ) (hs : s ∈ Ioo 0 T) (z : Fin 2 → ℝ) (hz : z ∉ tsupport χ) :
      g s z = 0 := by
    have hD : deriv (fun r => u r z) s = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z' => deriv (fun r => u r z') s) (fun h => hz
        (tsupport_deriv_localizedMehlerTimeZeroRemainder_subset S hB (q := q) y e
          (ψ := ψ) (χ := χ) s h))
    have hSlice : ContDiff ℝ 2 (u s) :=
      hU.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z' => ⟨hs, mem_univ z'⟩)
    have hL := stationaryPhasedOpV_eq_zero_of_notMem_tsupport (S.bracket X) hSlice
      (fun h => hz (tsupport_localizedMehlerTimeZeroRemainder_subset S hB (q := q) y e
        (ψ := ψ) (χ := χ) s h))
    simp only [g, hD, hL, sub_zero]
  have hsub : Icc a b ⊆ Ioo 0 T := fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hχs).exists_bound_of_continuousOn
    (hG.mono (prod_mono hsub (subset_univ _)))
  have hV : ContinuousOn (Function.uncurry v) (Iio b ×ˢ univ) :=
    (contDiffOn_adjoint_stationaryMehlerFTheta_column (S.inner_bracket_left X) b x w).continuousOn
  have hPair : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => inner ℝ (g p.1 p.2) (v p.1 p.2))
      (Ioo a b ×ˢ univ) :=
    (hG.mono (prod_mono (Ioo_subset_Icc_self.trans hsub) Subset.rfl)).inner
      (hV.mono (prod_mono Ioo_subset_Iio_self Subset.rfl))
  have hIntegral : ContinuousOn (fun s => ∫ z, inner ℝ (g s z) (v s z)) (Ioo a b) :=
    continuousOn_integral_of_compact_support hχs hPair (fun s z hs hz => by
      rw [hZero s (hsub (Ioo_subset_Icc_self hs)) z hz, inner_zero_left])
  let M := max C 0 * (Real.exp (2 * ‖(S.bracket X).toContinuousLinearMap‖ * (b - a)) * ‖w‖)
  refine (intervalIntegrable_const (c := M)).mono_fun' ?_ ?_
  · rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hIntegral.aestronglyMeasurable measurableSet_Ioo
  · rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs' := hsub (Ioo_subset_Icc_self hs)
    have hGs : Continuous (g s) :=
      hG.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ⟨hs', mem_univ z⟩)
    have hGcs : HasCompactSupport (g s) :=
      HasCompactSupport.intro hχs (hZero s hs')
    have hGnorm (z : Fin 2 → ℝ) : ‖g s z‖ ≤ max C 0 := by
      by_cases hz : z ∈ tsupport χ
      · exact (hC (s, z) ⟨Ioo_subset_Icc_self hs, hz⟩).trans (le_max_left _ _)
      · rw [hZero s hs' z hz, norm_zero]
        exact le_max_right _ _
    have hBound := norm_integral_inner_stationaryMehlerFTheta_adjoint_le
      (S.inner_bracket_left X) hs.2 x w hGs hGcs hGnorm
    refine hBound.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg w)) (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1.le b)
      (mul_nonneg zero_le_two (norm_nonneg _))

end YangMillsGlobal
