/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral
import YangMillsGlobal.Analysis.TorusC1
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.CovariantIntegralCalculus
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Covariant Hessian of the early Duhamel contribution -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace YangMillsGlobal

section Kernel

open Proofs

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- On the early half of a positive-time slab, independently bounded
value, first covariant derivative and second covariant derivative
operators act on the actual frozen curvature kernel. -/
theorem exists_covariantCurvatureHeatEarly_majorants
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (ht : 0 < t) (htT : t ≤ T) (ht₁ : t ≤ 1) :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ s ∈ Ioo 0 (t / 2), ∀ (y x : Torus2) (w : OneFormVal E),
        ‖q s y t x w‖ ≤ C₀ * ‖w‖ ∧
        ‖covariantGradientOneForm act (B t) (fun z => q s y t z w) x‖ ≤ C₁ * ‖w‖ ∧
        ‖covariantHessianOneForm act (B t) (fun z => q s y t z w) x‖ ≤ C₂ * ‖w‖ := by
  obtain ⟨C₀, hC₀, hFlat⟩ := Proofs.exists_torusHeatKernel_le_gaussian_of_le_one
  obtain ⟨C₁, hC₁, hGrad⟩ :=
    exists_norm_covariantGradientOneForm_isCovHeatKernelCurv_le_gaussian
      (𝔨 := 𝔤) (E := E) (V := V) (n := n)
  obtain ⟨C₂, hC₂, hHess⟩ :=
    exists_norm_covariantHessianOneForm_isCovHeatKernelCurv_le_gaussian
      (𝔨 := 𝔤) (E := E) (V := V) (n := n)
  let Q := curvatureHeatGradientFactor S act B 0 t
  let R := curvatureHeatHessianFactor S act B 0 t
  let d₀ := t / 2
  have hd₀ : 0 < d₀ := by dsimp only [d₀]; positivity
  have hmid : d₀ < t := by dsimp only [d₀]; linarith only [ht]
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun s hs => hB.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  have hBt : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (Set.prod_mono (Icc_subset_Icc_right htT) Subset.rfl)
  have hQ : 0 ≤ Q := (Real.exp_nonneg _).trans
    (curvatureHeatGradientFactor_le_initial S act hd₀.le hmid (hBt.of_le (by norm_num))).2
  have hR' := (Proofs.exists_terminal_window_curvatureHessian_rate_le S act hB'
    hd₀ hmid htT).1
  have hR : 0 ≤ R := (mul_nonneg (Real.exp_nonneg _) (add_nonneg zero_le_one hR')).trans
    (curvatureHeatHessianFactor_le_initial S act hd₀.le hmid hBt)
  refine ⟨C₀ * Q / d₀, C₁ * Q / (d₀ * Real.sqrt d₀), C₂ * R / d₀ ^ 2,
    by positivity, by positivity, by positivity, ?_⟩
  intro s hs y x w
  let d := t - s
  let G (c : ℝ) := Real.exp (-dist x y ^ 2 / (c * d))
  have hLag : d₀ ≤ d := by dsimp only [d₀, d]; linarith only [hs.2]
  have hd : 0 < d := hd₀.trans_le hLag
  have hst : s < t := sub_pos.mp hd
  have hd₁ : d ≤ 1 := (sub_le_self t hs.1.le).trans ht₁
  have hG (c : ℝ) (hc : 0 < c) : G c ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (mul_nonneg hc.le hd.le))
  have hQ' := curvatureHeatGradientFactor_le_initial S act hs.1.le hst (hBt.of_le (by norm_num))
  have hR'' := curvatureHeatHessianFactor_le_initial S act hs.1.le hst hBt
  refine ⟨?_, ?_, ?_⟩
  · let L := Real.exp (∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖)
    have hK : torusHeatKernel d (x - y) ≤ C₀ / d₀ := by
      calc
        _ ≤ C₀ * G 8 / d := by
          simpa only [G, dist_eq_norm] using hFlat hd hd₁ (x - y)
        _ ≤ C₀ / d := div_le_div_of_nonneg_right
          (mul_le_of_le_one_right hC₀.le (hG 8 (by norm_num))) hd.le
        _ ≤ _ := div_le_div_of_nonneg_left hC₀.le hd₀ hLag
    calc
      _ ≤ ‖q s y t x‖ * ‖w‖ := (q s y t x).le_opNorm _
      _ ≤ (L * torusHeatKernel d (x - y)) * ‖w‖ :=
        mul_le_mul_of_nonneg_right
          (norm_isCovHeatKernelCurv_le_torusHeatKernel S act hSkew
            (hB'.1.of_le (by simp)) hq hs.1 hst htT y x) (norm_nonneg _)
      _ ≤ (Q * (C₀ / d₀)) * ‖w‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hQ'.2 hK (torusHeatKernel_pos hd _).le ((Real.exp_nonneg _).trans hQ'.2))
          (norm_nonneg _)
      _ = _ := by ring
  · have hNum : 0 ≤ C₁ * curvatureHeatGradientFactor S act B s t * ‖w‖ := by
      refine mul_nonneg (mul_nonneg hC₁.le ?_) (norm_nonneg _)
      apply mul_nonneg (Real.exp_nonneg _)
      apply add_nonneg zero_le_one
      apply intervalIntegral.integral_nonneg hst.le
      intro r _
      exact mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => norm_nonneg _))
    calc
      _ ≤ (C₁ * curvatureHeatGradientFactor S act B s t * ‖w‖ * G 16) /
          (d * Real.sqrt d) := by
        have h := hGrad S act hAct hSkew hB' hq hs.1 hst htT hd₁ y x w
        convert h using 1
        dsimp only [curvatureHeatGradientFactor, G, d]
        ring
      _ ≤ (C₁ * curvatureHeatGradientFactor S act B s t * ‖w‖) / (d * Real.sqrt d) :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right hNum (hG 16 (by norm_num)))
          (mul_nonneg hd.le (Real.sqrt_nonneg _))
      _ ≤ C₁ * Q * ‖w‖ / (d * Real.sqrt d) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ'.1 hC₁.le) (norm_nonneg _))
        (mul_nonneg hd.le (Real.sqrt_nonneg _))
      _ ≤ C₁ * Q * ‖w‖ / (d₀ * Real.sqrt d₀) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul hLag (Real.sqrt_le_sqrt hLag) (Real.sqrt_nonneg _) hd.le)
      _ = _ := by ring
  · have hNum : 0 ≤ C₂ * curvatureHeatHessianFactor S act B s t * ‖w‖ :=
      mul_nonneg (mul_nonneg hC₂.le (mul_nonneg (Real.exp_nonneg _) (add_nonneg zero_le_one
        (Proofs.exists_terminal_window_curvatureHessian_rate_le S act hB' hs.1 hst htT).1)))
        (norm_nonneg _)
    calc
      _ ≤ (C₂ * curvatureHeatHessianFactor S act B s t * ‖w‖ * G 16) / d ^ 2 := by
        have h := hHess S act hAct hSkew hB' hq hs.1 hst htT hd₁ y x w
        convert h using 1
        dsimp only [curvatureHeatHessianFactor, G, d]
        ring
      _ ≤ (C₂ * curvatureHeatHessianFactor S act B s t * ‖w‖) / d ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right hNum (hG 16 (by norm_num)))
          (sq_nonneg _)
      _ ≤ C₂ * R * ‖w‖ / d ^ 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR'' hC₂.le) (norm_nonneg _))
        (sq_nonneg _)
      _ ≤ C₂ * R * ‖w‖ / d₀ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hd₀.le hLag 2)
      _ = _ := by ring

private theorem contDiffOn_terminal_covD {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Set P} (hD : IsOpen D)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔤} {m : ℕ∞ω}
    (hA : ContDiff ℝ m (A ∘ torusProj)) {u : P → Torus2 → E}
    (hu : ContDiffOn ℝ (m + 1) (fun p : P × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (D ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (fun p : P × (Fin 2 → ℝ) => covD act A j (u p.1) (torusProj p.2))
      (D ×ˢ univ) := by
  let X := Fin 2 → ℝ
  let v : P × X := (0, Pi.single j 1)
  have hOpen : IsOpen (D ×ˢ (univ : Set X)) := hD.prod isOpen_univ
  have hPartial : ContDiffOn ℝ m (fun p : P × X => torusPartial j (u p.1) (torusProj p.2))
      (D ×ˢ univ) := by
    apply ((ContinuousLinearMap.apply ℝ E v).contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen hOpen (m := m) le_rfl)).congr
    intro p hp
    have hU := ((hu.differentiableOn (by simp) p hp).differentiableAt
      (hOpen.mem_nhds hp)).hasFDerivAt
    have hSlice := hU.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    change HasFDerivAt (u p.1 ∘ torusProj) _ p.2 at hSlice
    rw [torusPartial_torusProj hSlice.differentiableAt, hSlice.fderiv]
    rfl
  have hAj : ContDiff ℝ m (fun p : P × X => A (torusProj p.2) j) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA).comp contDiff_snd
  exact hPartial.add ((act.toContinuousBilinearMap.contDiff.comp hAj).contDiffOn.clm_apply
    (hu.of_le (by simp)))

private theorem continuous_terminal_kernel_jets
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {t T : ℝ} (ht : t ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ 1 (B t ∘ torusProj))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (g : ℝ → C(Torus2, OneFormVal E)) (hg : ContinuousOn g (Ioo 0 t)) :
    let I := Ioo (0 : ℝ) t
    let F (p : ℝ × Torus2) (x : Torus2) := q p.1 p.2 t x (g p.1 p.2)
    Continuous (fun p : (I × Torus2) × Torus2 => F (p.1.1, p.1.2) p.2) ∧
      Continuous (fun p : (I × Torus2) × Torus2 =>
        covariantGradientOneForm act (B t) (F (p.1.1, p.1.2)) p.2) ∧
      Continuous (fun p : (I × Torus2) × Torus2 =>
        covariantHessianOneForm act (B t) (F (p.1.1, p.1.2)) p.2) := by
  let X := Fin 2 → ℝ
  let P := ℝ × X × OneFormVal E
  let I := Ioo (0 : ℝ) t
  let D : Set P := I ×ˢ univ
  let U (p : P) (z : Torus2) := q p.1 (torusProj p.2.1) t z p.2.2
  let Q (p : P × X) := (p.1.1, p.1.2.1, t, p.2)
  have hOpen : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have hQ : ContDiff ℝ 2 Q :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
        (contDiff_const.prodMk contDiff_snd))
  have hMaps : MapsTo Q (D ×ˢ univ)
      {p : ℝ × X × ℝ × X | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T} :=
    fun _ hp => ⟨hp.1.1.1, hp.1.1.2, ht⟩
  have hUL : ContDiffOn ℝ 2 (fun p : P × X => U p.1 (torusProj p.2)) (D ×ˢ univ) := by
    have hk := (hq.1.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).comp hQ.contDiffOn hMaps
    exact hk.clm_apply (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).contDiffOn
  let V₁ (p : P × X) := covariantGradientOneForm act (B t) (U p.1) (torusProj p.2)
  let V₂ (p : P × X) := covariantHessianOneForm act (B t) (U p.1) (torusProj p.2)
  let Uᵢ (i : Fin 2) (p : P) (z : Torus2) := U p z i
  let Dᵢⱼ (i j : Fin 2) (p : P) := covD act (B t) j (Uᵢ i p)
  have hUᵢ (i : Fin 2) : ContDiffOn ℝ 2 (fun p : P × X => Uᵢ i p.1 (torusProj p.2))
      (D ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn hUL
  have hDᵢⱼ (i j : Fin 2) : ContDiffOn ℝ 1 (fun p : P × X => Dᵢⱼ i j p.1 (torusProj p.2))
      (D ×ˢ univ) :=
    contDiffOn_terminal_covD hOpen act (u := Uᵢ i) hB
      (by simpa only [one_add_one_eq_two] using hUᵢ i) j
  have hV₁ : ContDiffOn ℝ 1 V₁ (D ×ˢ univ) := by
    apply (contDiffOn_piLp 2).2
    intro i
    apply (contDiffOn_piLp 2).2
    exact hDᵢⱼ i
  have hV₂ : ContDiffOn ℝ 0 V₂ (D ×ˢ univ) := by
    apply (contDiffOn_piLp 2).2
    intro i
    apply (contDiffOn_piLp 2).2
    intro j
    apply (contDiffOn_piLp 2).2
    intro k
    change ContDiffOn ℝ 0 (fun p : P × X =>
      covD act (B t) k (Dᵢⱼ i j p.1) (torusProj p.2)) _
    exact contDiffOn_terminal_covD hOpen act (u := Dᵢⱼ i j) (hB.of_le (by simp))
      (by simpa only [zero_add] using hDᵢⱼ i j) k
  have hg' : Continuous (fun p : (I × X) × X => g p.1.1 (torusProj p.1.2)) :=
    continuous_eval.comp ((hg.domRestrict.comp (continuous_fst.comp continuous_fst)).prodMk
      (torusProj_isOpenQuotientMap.continuous.comp (continuous_snd.comp continuous_fst)))
  let R (p : (I × X) × X) : P × X := ((p.1.1, p.1.2, g p.1.1 (torusProj p.1.2)), p.2)
  have hR : Continuous R :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_snd.comp continuous_fst).prodMk hg')).prodMk continuous_snd
  have hRD : MapsTo R univ (D ×ˢ univ) := fun p _ =>
    ⟨⟨p.1.1.property, mem_univ _⟩, mem_univ _⟩
  have hProj := ((IsOpenQuotientMap.id (X := I)).prodMap torusProj_isOpenQuotientMap).prodMap
    torusProj_isOpenQuotientMap
  exact ⟨hProj.continuous_comp_iff.mp
      (hUL.continuousOn.comp_continuous hR (fun p => hRD (mem_univ p))),
    hProj.continuous_comp_iff.mp (hV₁.continuousOn.comp_continuous hR (fun p => hRD (mem_univ p))),
    hProj.continuous_comp_iff.mp (hV₂.continuousOn.comp_continuous hR (fun p => hRD (mem_univ p)))⟩

private theorem integrable_early_source_field {W : Type*} [NormedAddCommGroup W]
    {t : ℝ} (ht : 0 < t) {F : ℝ × Torus2 → Torus2 → W}
    (hF : Continuous (fun p : (Ioo (0 : ℝ) t × Torus2) × Torus2 => F (p.1.1, p.1.2) p.2))
    (b : ℝ → ℝ) (hb : IntegrableOn b (Ioo 0 (t / 2)) volume)
    (hbd : ∀ p : ℝ × Torus2, p.1 ∈ Ioo 0 (t / 2) → ∀ x, ‖F p x‖ ≤ b p.1)
    (x : Torus2) :
    Integrable (fun p => F p x)
      (((volume : Measure ℝ).restrict (Ioo 0 (t / 2))).prod (volume : Measure Torus2)) := by
  let A := Ioo (0 : ℝ) (t / 2) ×ˢ (univ : Set Torus2)
  have hA : MeasurableSet A := measurableSet_Ioo.prod MeasurableSet.univ
  have hProd : ((volume : Measure ℝ).restrict (Ioo 0 (t / 2))).prod (volume : Measure Torus2) =
      ((volume : Measure ℝ).prod (volume : Measure Torus2)).restrict A := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hCont : ContinuousOn (fun p : ℝ × Torus2 => F p x) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    let s (p : A) : Ioo (0 : ℝ) t := ⟨p.1.1, p.property.1.1,
      p.property.1.2.trans (by linarith only [ht])⟩
    have hs : Continuous s := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    exact hF.comp ((hs.prodMk (continuous_snd.comp continuous_subtype_val)).prodMk continuous_const)
  have hBound : Integrable (fun p : ℝ × Torus2 => b p.1)
      (((volume : Measure ℝ).restrict (Ioo 0 (t / 2))).prod (volume : Measure Torus2)) :=
    hb.comp_fst volume
  rw [hProd] at hBound ⊢
  exact hBound.mono' (hCont.aestronglyMeasurable hA)
    ((ae_restrict_mem hA).mono fun p hp => hbd p hp.1 x)

private theorem integral_restrict_early_prod {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {t : ℝ} (ht : 0 < t) (F : ℝ × Torus2 → W)
    (hF : Integrable F (((volume : Measure ℝ).restrict (Ioo 0 (t / 2))).prod
      (volume : Measure Torus2))) :
    (∫ p, F p ∂(((volume : Measure ℝ).restrict (Ioo 0 (t / 2))).prod
      (volume : Measure Torus2))) = ∫ s in 0..(t / 2), ∫ y, F (s, y) := by
  rw [integral_prod _ hF, intervalIntegral.integral_of_le (by positivity),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- The contribution from source times before the midpoint. -/
@[expose] noncomputable def earlyCovariantCurvatureDuhamel
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E)
    (t : ℝ) (g : ℝ → C(Torus2, OneFormVal E)) (x : Torus2) : OneFormVal E :=
  ∫ s in 0..(t / 2), ∫ y, q s y t x (g s y)

/-- A family with integrably bounded values and terminal covariant derivatives,
each member `C¹` on the lift, has a `C¹` parameter integral on the lift. -/
private theorem contDiff_integral_of_covD_dominated {P : Type*} [MeasurableSpace P]
    {μ : Measure P} (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔤} (hA : Continuous A)
    (F : P → Torus2 → E) (f d : P → ℝ) (hf : Integrable f μ) (hd : Integrable d μ)
    (hF : ∀ x, Integrable (fun p => F p x) μ)
    (hD : ∀ j x, Integrable (fun p => covD act A j (F p) x) μ)
    (hBounds : ∀ᵐ p ∂μ, ∀ j x, ‖F p x‖ ≤ f p ∧ ‖covD act A j (F p) x‖ ≤ d p)
    (hC1 : ∀ᵐ p ∂μ, ContDiff ℝ 1 (F p ∘ torusProj)) :
    ContDiff ℝ 1 ((fun y => ∫ p, F p y ∂μ) ∘ torusProj) := by
  let Aop (j : Fin 2) : C(Torus2, E →L[ℝ] E) :=
    ⟨fun y => act.toContinuousBilinearMap (A y j),
      act.toContinuousBilinearMap.continuous.comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp hA)⟩
  have hAop (j : Fin 2) (y : Torus2) (w : E) : Aop j y w = act (A y j) w :=
    act.toContinuousBilinearMap_apply _ _
  have hPartial (j : Fin 2) (y : Torus2) (p : P) :
      torusPartial j (F p) y = covD act A j (F p) y - Aop j y (F p y) := by
    rw [covD, hAop, add_sub_cancel_right]
  let v (j : Fin 2) (ξ : Fin 2 → ℝ) (p : P) : E :=
    covD act A j (F p) (torusProj ξ) - Aop j (torusProj ξ) (F p (torusProj ξ))
  let proj (j : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let pack (j : Fin 2) : E →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] E) :=
    ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E (proj j)
  have hPack (j : Fin 2) (z : E) : pack j z = (proj j).smulRight z := rfl
  let F' (ξ : Fin 2 → ℝ) (p : P) : (Fin 2 → ℝ) →L[ℝ] E :=
    ∑ j : Fin 2, pack j (v j ξ p)
  let c (j : Fin 2) : ℝ := ‖proj j‖
  let bound (p : P) : ℝ := ∑ j : Fin 2, c j * (d p + ‖Aop j‖ * f p)
  have hbound : Integrable bound μ := by
    exact integrable_finsetSum Finset.univ (f := fun j p => c j * (d p + ‖Aop j‖ * f p))
      fun j _ => (hd.add (hf.const_mul ‖Aop j‖)).const_mul (c j)
  have hF'I (ξ : Fin 2 → ℝ) : Integrable (F' ξ) μ := by
    exact integrable_finsetSum Finset.univ (f := fun j p => pack j (v j ξ p)) fun j _ =>
      (pack j).integrable_comp
        ((hD j (torusProj ξ)).sub ((Aop j (torusProj ξ)).integrable_comp (hF (torusProj ξ))))
  have hF'eq : ∀ᵐ p ∂μ, ∀ ξ, fderiv ℝ (F p ∘ torusProj) ξ = F' ξ p := by
    filter_upwards [hC1] with p hp ξ
    rw [← torusSpatialDerivative_torusProj ((hp.differentiable (by simp)) ξ)]
    simp only [torusSpatialDerivative, hPartial, F', hPack, proj, v]
  have hBd : ∀ᵐ p ∂μ, ∀ ξ, ‖F' ξ p‖ ≤ bound p := by
    filter_upwards [hBounds] with p hp ξ
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [hPack, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hp j _).2
      (((Aop j (torusProj ξ)).le_opNorm _).trans
        (mul_le_mul ((Aop j).norm_coe_le_norm _) (hp j _).1
          (norm_nonneg (F p (torusProj ξ))) (norm_nonneg (Aop j))))))
      (norm_nonneg (proj j))
  have hDiff : ∀ᵐ p ∂μ, ∀ η ∈ (univ : Set (Fin 2 → ℝ)),
      HasFDerivAt (fun ζ => F p (torusProj ζ)) (F' η p) η := by
    filter_upwards [hC1, hF'eq] with p hp hq η _
    rw [← hq η]
    exact ((hp.differentiable (by simp)) η).hasFDerivAt
  have hCont : ∀ᵐ p ∂μ, Continuous fun ξ => F' ξ p := by
    filter_upwards [hC1, hF'eq] with p hp hq
    exact (contDiff_one_iff_fderiv.mp hp).2.congr hq
  have hDer (ξ : Fin 2 → ℝ) :
      HasFDerivAt ((fun y => ∫ p, F p y ∂μ) ∘ torusProj) (∫ p, F' ξ p ∂μ) ξ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (s := univ) (x₀ := ξ)
      (F := fun η p => F p (torusProj η)) (F' := F') (bound := bound) univ_mem
      (Eventually.of_forall fun η => (hF (torusProj η)).aestronglyMeasurable)
      (hF (torusProj ξ)) (hF'I ξ).aestronglyMeasurable
      (hBd.mono fun p hp η _ => hp η) hbound hDiff
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun ξ => (hDer ξ).differentiableAt, ?_⟩
  rw [show fderiv ℝ ((fun y => ∫ p, F p y ∂μ) ∘ torusProj) = fun ξ => ∫ p, F' ξ p ∂μ from
    funext fun ξ => (hDer ξ).fderiv]
  exact continuous_of_dominated (fun ξ => (hF'I ξ).aestronglyMeasurable)
    (fun ξ => hBd.mono fun p hp => hp ξ) hbound hCont

/-- The early Duhamel integral and its covariant gradient are spatially C¹.
Both derivative identities and the Hessian bound use the same actual force and kernel. -/
theorem exists_earlyCovariantCurvatureDuhamel_hessian_withRegularity :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
      IsCovHeatKernelCurv S act T B q → 0 < t → t ≤ T → t ≤ 1 →
      ∀ (g : ℝ → C(Torus2, OneFormVal E)), ContinuousOn g (Ioo 0 t) →
        IntervalIntegrable (fun s => ‖g s‖) volume 0 t →
      let u := earlyCovariantCurvatureDuhamel q t g
      ContDiff ℝ 1 (u ∘ torusProj) ∧
      ContDiff ℝ 1 (covariantGradientOneForm act (B t) u ∘ torusProj) ∧
      ∀ x : Torus2,
        covariantGradientOneForm act (B t) u x =
          (∫ s in 0..(t / 2), covariantCurvatureHeatGradientIntegral act (B t) q s t (g s) x) ∧
        covariantHessianOneForm act (B t) u x =
          (∫ s in 0..(t / 2), covariantCurvatureHeatHessianIntegral act (B t) q s t (g s) x) ∧
        t * ‖covariantHessianOneForm act (B t) u x‖ ≤
          C * curvatureHeatHessianFactor S act B 0 t * ∫ s in 0..t, ‖g s‖ := by
  obtain ⟨C, hC, hEarly⟩ := exists_covariantCurvatureHeatHessian_early_bound
    (𝔤 := 𝔤) (E := E) (V := V) (n := n)
  refine ⟨C, hC, ?_⟩
  intro S act hAct hSkew t T B hB q hq ht htT ht₁ g hg hgi u
  let P := ℝ × Torus2
  let I := Ioo (0 : ℝ) (t / 2)
  let μ : Measure P := ((volume : Measure ℝ).restrict I).prod (volume : Measure Torus2)
  let F (p : P) (z : Torus2) := q p.1 p.2 t z (g p.1 p.2)
  let A := B t
  let J₁ (p : P) := covariantGradientOneForm act A (F p)
  let J₂ (p : P) := covariantHessianOneForm act A (F p)
  have hB₁ : ContDiff ℝ 1 (A ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) (hB.1.of_le (by simp)) ⟨ht.le, htT⟩
  have hBc : Continuous A := continuous_of_continuous_comp_torusProj hB₁.continuous
  obtain ⟨hFc, hJ₁c, hJ₂c⟩ := continuous_terminal_kernel_jets S act htT hB₁ hq g hg
  obtain ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, hK⟩ :=
    exists_covariantCurvatureHeatEarly_majorants S act hAct hSkew hB hq ht htT ht₁
  have hI : IntegrableOn (fun s => ‖g s‖) I volume := by
    let a := t / 2
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mp (hgi.mono_set ?_)
    rw [uIcc_of_le ha, uIcc_of_le ht.le]
    exact Icc_subset_Icc_right (by dsimp only [a]; linarith)
  let b (c : ℝ) (p : P) := c * ‖g p.1‖
  have hb (c : ℝ) : Integrable (b c) μ := (hI.const_mul c).comp_fst volume
  have hBd (p : P) (hp : p.1 ∈ I) (z : Torus2) :
      ‖F p z‖ ≤ b C₀ p ∧ ‖J₁ p z‖ ≤ b C₁ p ∧ ‖J₂ p z‖ ≤ b C₂ p := by
    obtain ⟨h₀, h₁, h₂⟩ := hK p.1 hp p.2 z (g p.1 p.2)
    exact ⟨h₀.trans (mul_le_mul_of_nonneg_left ((g p.1).norm_coe_le_norm _) hC₀),
      h₁.trans (mul_le_mul_of_nonneg_left ((g p.1).norm_coe_le_norm _) hC₁),
      h₂.trans (mul_le_mul_of_nonneg_left ((g p.1).norm_coe_le_norm _) hC₂)⟩
  have hFI : ∀ z, Integrable (fun p => F p z) μ :=
    integrable_early_source_field ht (F := F) hFc _ (hI.const_mul C₀) fun p hp z => (hBd p hp z).1
  have hJ₁I : ∀ z, Integrable (fun p => J₁ p z) μ :=
    integrable_early_source_field ht (F := J₁) hJ₁c _ (hI.const_mul C₁)
      fun p hp z => (hBd p hp z).2.1
  have hJ₂I : ∀ z, Integrable (fun p => J₂ p z) μ :=
    integrable_early_source_field ht (F := J₂) hJ₂c _ (hI.const_mul C₂)
      fun p hp z => (hBd p hp z).2.2
  have hpI : ∀ᵐ p ∂μ, p.1 ∈ I := by
    let D := I ×ˢ (univ : Set Torus2)
    have hμ : μ = ((volume : Measure ℝ).prod (volume : Measure Torus2)).restrict D := by
      dsimp only [μ, D]
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hμ]
    exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun _ hp => hp.1
  have hF₂ (p : P) (hp : p.1 ∈ I) : ContDiff ℝ 2 (F p ∘ torusProj) := by
    obtain ⟨η, hη⟩ := torusProj_surjective p.2
    have hK₂ : ContDiff ℝ 2 (q p.1 p.2 t ∘ torusProj) := by
      rw [← hη]
      exact (hq.1.comp_contDiff
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
        (fun _ => ⟨hp.1, hp.2.trans (by linarith only [ht]), htT⟩)).of_le (by simp)
    exact (ContinuousLinearMap.apply ℝ (OneFormVal E) (g p.1 p.2)).contDiff.comp hK₂
  let π₀ (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  let π₁ (i j : Fin 2) := (π₀ j).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal E) i)
  let π₂ (i j k : Fin 2) := (π₁ j k).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal (OneFormVal E)) i)
  have hU (i : Fin 2) (z : Torus2) : u z i = ∫ p, F p z i ∂μ := by
    have h := integral_restrict_early_prod ht (fun p => F p z) (hFI z)
    change π₀ i (u z) = ∫ p, π₀ i (F p z) ∂μ
    rw [(π₀ i).integral_comp_comm (hFI z)]
    exact (congrArg (π₀ i) h).symm
  have hDer₁ (i j : Fin 2) (z : Torus2) :
      covD act A j (fun y => u y i) z = ∫ p, J₁ p z i j ∂μ := by
    rw [show (fun y => u y i) = (fun y => ∫ p, F p y i ∂μ) from funext (hU i)]
    apply covD_integral_of_dominated act A hBc j (fun p y => F p y i) (b C₀) (b C₁)
      (hb C₀) (hb C₁)
    · exact fun y => (π₀ i).integrable_comp (hFI y)
    · exact fun y => (π₁ i j).integrable_comp (hJ₁I y)
    · filter_upwards [hpI] with p hp
      intro y
      exact ⟨(PiLp.norm_apply_le (F p y) i).trans (hBd p hp y).1,
        ((PiLp.norm_apply_le (J₁ p y i) j).trans
          (PiLp.norm_apply_le (J₁ p y) i)).trans (hBd p hp y).2.1⟩
    · exact hpI.mono fun p hp =>
        ((π₀ i).contDiff.comp (hF₂ p hp)).differentiable (by simp)
  have hDer₂ (i j k : Fin 2) (z : Torus2) :
      covD act A k (covD act A j (fun y => u y i)) z = ∫ p, J₂ p z i j k ∂μ := by
    rw [show covD act A j (fun y => u y i) = (fun y => ∫ p, J₁ p y i j ∂μ)
      from funext (hDer₁ i j)]
    apply covD_integral_of_dominated act A hBc k (fun p y => J₁ p y i j) (b C₁) (b C₂)
      (hb C₁) (hb C₂)
    · exact fun y => (π₁ i j).integrable_comp (hJ₁I y)
    · exact fun y => (π₂ i j k).integrable_comp (hJ₂I y)
    · filter_upwards [hpI] with p hp
      intro y
      exact ⟨((PiLp.norm_apply_le (J₁ p y i) j).trans
          (PiLp.norm_apply_le (J₁ p y) i)).trans (hBd p hp y).2.1,
        ((PiLp.norm_apply_le (J₂ p y i j) k).trans
          ((PiLp.norm_apply_le (J₂ p y i) j).trans
            (PiLp.norm_apply_le (J₂ p y) i))).trans (hBd p hp y).2.2⟩
    · refine hpI.mono fun p hp => ?_
      have h : ContDiff ℝ 2 ((fun z => F p z i) ∘ torusProj) :=
        (π₀ i).contDiff.comp (hF₂ p hp)
      exact (contDiff_covD_comp_torusProj act (m := 1) (u := fun z => F p z i) hB₁
        (by simpa only [one_add_one_eq_two] using h) j).differentiable (by simp)
  have hValueRegular : ContDiff ℝ 1 (u ∘ torusProj) := by
    refine (contDiff_piLp 2).2 fun i => ?_
    have h := contDiff_integral_of_covD_dominated act hBc (μ := μ) (fun p y => F p y i)
      (b C₀) (b C₁) (hb C₀) (hb C₁) (fun y => (π₀ i).integrable_comp (hFI y))
      (fun j y => (π₁ i j).integrable_comp (hJ₁I y))
      (by
        filter_upwards [hpI] with p hp j y
        exact ⟨(PiLp.norm_apply_le (F p y) i).trans (hBd p hp y).1,
          ((PiLp.norm_apply_le (J₁ p y i) j).trans
            (PiLp.norm_apply_le (J₁ p y) i)).trans (hBd p hp y).2.1⟩)
      (hpI.mono fun p hp => ((π₀ i).contDiff.comp (hF₂ p hp)).of_le (by norm_num))
    convert h using 1
    funext ξ
    exact hU i (torusProj ξ)
  have hGradientRegular : ContDiff ℝ 1 (covariantGradientOneForm act A u ∘ torusProj) := by
    refine (contDiff_piLp 2).2 fun i => (contDiff_piLp 2).2 fun j => ?_
    have h := contDiff_integral_of_covD_dominated act hBc (μ := μ) (fun p y => J₁ p y i j)
      (b C₁) (b C₂) (hb C₁) (hb C₂) (fun y => (π₁ i j).integrable_comp (hJ₁I y))
      (fun k y => (π₂ i j k).integrable_comp (hJ₂I y))
      (by
        filter_upwards [hpI] with p hp k y
        exact ⟨((PiLp.norm_apply_le (J₁ p y i) j).trans
            (PiLp.norm_apply_le (J₁ p y) i)).trans (hBd p hp y).2.1,
          ((PiLp.norm_apply_le (J₂ p y i j) k).trans
            ((PiLp.norm_apply_le (J₂ p y i) j).trans
              (PiLp.norm_apply_le (J₂ p y) i))).trans (hBd p hp y).2.2⟩)
      (hpI.mono fun p hp => by
        have h2 : ContDiff ℝ 2 ((fun z => F p z i) ∘ torusProj) :=
          (π₀ i).contDiff.comp (hF₂ p hp)
        exact contDiff_covD_comp_torusProj act (m := 1) (u := fun z => F p z i) hB₁
          (by simpa only [one_add_one_eq_two] using h2) j)
    convert h using 1
    funext ξ
    exact hDer₁ i j (torusProj ξ)
  refine ⟨hValueRegular, hGradientRegular, fun x => ?_⟩
  have hG : covariantGradientOneForm act A u x = ∫ p, J₁ p x ∂μ := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    change covD act A j (fun y => u y i) x = π₁ i j (∫ p, J₁ p x ∂μ)
    rw [← (π₁ i j).integral_comp_comm (hJ₁I x)]
    exact hDer₁ i j x
  have hH : covariantHessianOneForm act A u x = ∫ p, J₂ p x ∂μ := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    apply PiLp.ext
    intro k
    change covD act A k (covD act A j (fun y => u y i)) x = π₂ i j k (∫ p, J₂ p x ∂μ)
    rw [← (π₂ i j k).integral_comp_comm (hJ₂I x)]
    exact hDer₂ i j k x
  have hH' := hH.trans (integral_restrict_early_prod ht (fun p => J₂ p x) (hJ₂I x))
  refine ⟨hG.trans (integral_restrict_early_prod ht (fun p => J₁ p x) (hJ₁I x)), hH', ?_⟩
  rw [hH']
  exact (hEarly S act hAct hSkew hB hq ht htT ht₁ g hg hgi x).2

/-- Both terminal covariant spatial derivatives commute with the genuine
early Duhamel integral. The resulting Hessian obeys the initial-slab
curvature estimate. -/
theorem exists_earlyCovariantCurvatureDuhamel_hessian :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
      IsCovHeatKernelCurv S act T B q → 0 < t → t ≤ T → t ≤ 1 →
      ∀ (g : ℝ → C(Torus2, OneFormVal E)), ContinuousOn g (Ioo 0 t) →
        IntervalIntegrable (fun s => ‖g s‖) volume 0 t → ∀ x : Torus2,
      let u := earlyCovariantCurvatureDuhamel q t g
      covariantGradientOneForm act (B t) u x =
        (∫ s in 0..(t / 2), covariantCurvatureHeatGradientIntegral act (B t) q s t (g s) x) ∧
      covariantHessianOneForm act (B t) u x =
        (∫ s in 0..(t / 2), covariantCurvatureHeatHessianIntegral act (B t) q s t (g s) x) ∧
      t * ‖covariantHessianOneForm act (B t) u x‖ ≤
        C * curvatureHeatHessianFactor S act B 0 t * ∫ s in 0..t, ‖g s‖ := by
  obtain ⟨C, hC, hE⟩ := exists_earlyCovariantCurvatureDuhamel_hessian_withRegularity
    (n := n) (𝔤 := 𝔤) (E := E) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S act hAct hSkew t T B hB q hq ht htT ht₁ g hg hgi x
  exact (hE S act hAct hSkew hB hq ht htT ht₁ g hg hgi).2.2 x

end Kernel

end YangMillsGlobal

end
