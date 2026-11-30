/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffParaMeanDefectThree

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.RhoEpsDyadicCutoffConvolution
import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
import YangMillsGlobal.YMFlow.RoughBackgroundInitialClass
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Joint integrability and identification of the paracontrolled band error -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe uΩ

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Cell" => (Fin 2 → ℝ)
local notation "Point" => (ℝ × Torus2)
local notation "Lift" => (ℝ × Cell × ℝ × Cell)
local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y

private def para_liftTriangle (T : ℝ) : Set Lift :=
  {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T}

private def para_kernelTriangle (T : ℝ) : Set (Point × Point) :=
  {z | 0 < z.1.1 ∧ z.1.1 < z.2.1 ∧ z.2.1 ≤ T}

private theorem para_liftTriangle_uniqueDiff {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (para_liftTriangle T) := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb hab
    obtain ⟨hx₁, hx₂, hx₃⟩ := hx
    obtain ⟨hy₁, hy₂, hy₃⟩ := hy
    change 0 < a * x.1 + b * y.1 ∧ a * x.1 + b * y.1 < a * x.2.2.1 + b * y.2.2.1 ∧
      a * x.2.2.1 + b * y.2.2.1 ≤ T
    have hl {f g : ℝ} (hf : 0 < f) (hg : 0 < g) : 0 < a * f + b * g := by
      by_cases h : 0 < a
      · exact add_pos_of_pos_of_nonneg (mul_pos h hf) (mul_nonneg hb hg.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hf.le) (mul_pos (by linarith) hg)
    refine ⟨hl hx₁ hy₁, ?_, ?_⟩
    · linarith only [hl (sub_pos.mpr hx₂) (sub_pos.mpr hy₂)]
    · calc
        _ ≤ a * T + b * T := add_le_add (mul_le_mul_of_nonneg_left hx₃ ha)
          (mul_le_mul_of_nonneg_left hy₃ hb)
        _ = T := by rw [← add_mul, hab, one_mul]
  · let U : Set Lift := {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < T}
    have hs : Continuous (fun z : Lift => z.1) := continuous_fst
    have ht : Continuous (fun z : Lift => z.2.2.1) := continuous_snd.snd.fst
    have hU : IsOpen U := (isOpen_lt continuous_const hs).inter
      ((isOpen_lt hs ht).inter (isOpen_lt ht continuous_const))
    have hsub : U ⊆ para_liftTriangle T := fun _ ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃.le⟩
    refine ⟨(T / 3, 0, 2 * T / 3, 0), interior_maximal hsub hU ?_⟩
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem para_continuousOn_kernel_of_lift {E : Type*} [TopologicalSpace E] {T : ℝ}
    (K : ℝ → Torus2 → ℝ → Torus2 → E)
    (hK : ContinuousOn (fun z : Lift => K z.1 (torusProj z.2.1) z.2.2.1
      (torusProj z.2.2.2)) (para_liftTriangle T)) :
    ContinuousOn (fun z : Point × Point => K z.1.1 z.1.2 z.2.1 z.2.2)
      (para_kernelTriangle T) := by
  let P : ℝ × Cell → Point := Prod.map id torusProj
  have hP : IsOpenQuotientMap P := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  apply ((hP.prodMap hP).restrictPreimage _).continuous_comp_iff.mp
  let R (z : (ℝ × Cell) × (ℝ × Cell)) : Lift := (z.1.1, z.1.2, z.2)
  have hR : Continuous R := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  exact hK.comp_continuous (hR.comp continuous_subtype_val) fun z => z.property

private theorem para_continuousOn_terminalPartial_lift {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T)
    (K : ℝ → Torus2 → ℝ → Torus2 → E)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => K z.1 (torusProj z.2.1) z.2.2.1
      (torusProj z.2.2.2)) (para_liftTriangle T)) (i : Fin 2) :
    ContinuousOn (fun z : Lift => torusPartial i (K z.1 (torusProj z.2.1) z.2.2.1)
      (torusProj z.2.2.2)) (para_liftTriangle T) := by
  let U := para_liftTriangle T
  let F (z : Lift) := K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2)
  let v : Lift := (0, 0, 0, Pi.single i 1)
  refine ((hK.continuousOn_fderivWithin (para_liftTriangle_uniqueDiff hT) (by simp)).clm_apply
    (continuousOn_const (c := v))).congr ?_
  rintro ⟨s, y, t, x⟩ hz
  have ha₀ : HasFDerivAt (fun q : Cell => (t, q)) _ x :=
    (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have ha₁ : HasFDerivAt (fun q : Cell => (y, t, q)) _ x :=
    (hasFDerivAt_const (𝕜 := ℝ) y x).prodMk ha₀
  have ha : HasFDerivAt (fun q : Cell => (s, y, t, q)) _ x :=
    (hasFDerivAt_const (𝕜 := ℝ) s x).prodMk ha₁
  have hd := (hK.differentiableOn (by simp) _ hz).hasFDerivWithinAt.comp_hasFDerivAt x ha
    (Eventually.of_forall fun q => show (s, y, t, q) ∈ U from hz)
  change HasFDerivAt (K s (torusProj y) t ∘ torusProj) _ x at hd
  change torusPartial i (K s (torusProj y) t) (torusProj x) = fderivWithin ℝ F U (s, y, t, x) v
  rw [torusPartial_torusProj hd.differentiableAt, hd.fderiv]
  rfl

private theorem para_continuousOn_terminalKernel_lift (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ} (hT : 0 < T)
    (hB : IsYMFlowOn S (Ioc 0 T) B) (K : OperatorKernel Y)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => K z.1 (torusProj z.2.1) z.2.2.1
      (torusProj z.2.2.2)) (para_liftTriangle T)) (i : Fin 2) :
    ContinuousOn (fun z : Lift => covDTerminalKernel
      (kernelConnection (yAct S) (B z.2.2.1) i) i (K z.1 (torusProj z.2.1) z.2.2.1)
      (torusProj z.2.2.2)) (para_liftTriangle T) := by
  have hPair : Continuous (fun z : Lift => (z.2.2.1, z.2.2.2)) := continuous_snd.snd
  have hMaps : MapsTo (fun z : Lift => (z.2.2.1, z.2.2.2)) (para_liftTriangle T)
      (Ioc 0 T ×ˢ (univ : Set Cell)) :=
    fun z ⟨hs, hst, ht⟩ => ⟨⟨hs.trans hst, ht⟩, mem_univ z.2.2.2⟩
  have hC := hB.1.continuousOn.comp hPair.continuousOn hMaps
  let A : 𝔤 →L[ℝ] (Y →L[ℝ] Y) :=
    ((LinearMap.toContinuousLinearMap).toLinearMap.comp (yAct S)).toContinuousLinearMap
  have hA : ContinuousOn
      (fun z : Lift => kernelConnection (yAct S) (B z.2.2.1) i (torusProj z.2.2.2))
      (para_liftTriangle T) := by
    change ContinuousOn (fun z : Lift => A (B z.2.2.1 (torusProj z.2.2.2) i)) _
    exact A.continuous.comp_continuousOn
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp_continuousOn hC)
  have hK' : ContinuousOn (fun z : Lift =>
      K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2)) (para_liftTriangle T) := hK.continuousOn
  exact (para_continuousOn_terminalPartial_lift hT K hK i).add (hA.clm_comp hK')

private noncomputable def para_flatKernel (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) : ℝ :=
  torusHeatKernel (t - s) (x - y)

private theorem para_torusProj_sub (x y : Cell) :
    torusProj (x - y) = torusProj x - torusProj y := by
  ext j
  exact AddCircle.coe_sub (2 * Real.pi) (x j) (y j)

private theorem para_flatKernel_lift (T : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift =>
      para_flatKernel z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2)) (para_liftTriangle T) := by
  let F (z : Lift) := (z.2.2.1 - z.1, z.2.2.2 - z.2.1)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (contDiff_snd.snd.fst.sub contDiff_fst).prodMk (contDiff_snd.snd.snd.sub contDiff_snd.fst)
  have hMaps : MapsTo F (para_liftTriangle T) (Ioi (0 : ℝ) ×ˢ (univ : Set Cell)) :=
    fun _ hz => ⟨sub_pos.mpr hz.2.1, mem_univ _⟩
  refine (contDiffOn_torusHeatKernel_lift.comp hF.contDiffOn hMaps).congr ?_
  intro z _
  simp only [F, para_flatKernel, Function.comp_def, para_torusProj_sub]

private theorem para_flatKernel_partial (s t : ℝ) (x y : Torus2) (i : Fin 2) :
    torusPartial i (para_flatKernel s y t) x =
      torusPartial i (torusHeatKernel (t - s)) (x - y) := by
  unfold torusPartial para_flatKernel
  congr 1
  funext h
  congr 1
  abel

private theorem para_continuousOn_flatValue (T : ℝ) :
    ContinuousOn (fun z : Point × Point => para_flatKernel z.1.1 z.1.2 z.2.1 z.2.2)
      (para_kernelTriangle T) :=
  para_continuousOn_kernel_of_lift _ (para_flatKernel_lift T).continuousOn

private theorem para_continuousOn_flatPartial {T : ℝ} (hT : 0 < T) (i : Fin 2) :
    ContinuousOn (fun z : Point × Point =>
      torusPartial i (torusHeatKernel (z.2.1 - z.1.1)) (z.2.2 - z.1.2))
      (para_kernelTriangle T) := by
  have h := para_continuousOn_kernel_of_lift
    (fun s y t x => torusPartial i (para_flatKernel s y t) x)
    (para_continuousOn_terminalPartial_lift hT para_flatKernel (para_flatKernel_lift T) i)
  exact h.congr fun z _ => (para_flatKernel_partial z.1.1 z.2.1 z.2.2 z.1.2 i).symm

/-- Internal (#106). Source and intermediate points in the open time triangle. -/
@[expose] def paraBandTriangle (t : ℝ) : Set ((ℝ × Torus2) × (ℝ × Torus2)) :=
  {z | 0 < z.1.1 ∧ z.1.1 < z.2.1 ∧ z.2.1 < t}

private theorem para_bandTriangle_isOpen (t : ℝ) : IsOpen (paraBandTriangle t) :=
  (isOpen_lt continuous_const continuous_fst.fst).inter
    ((isOpen_lt continuous_fst.fst continuous_snd.fst).inter
      (isOpen_lt continuous_snd.fst continuous_const))

private theorem para_bandTriangle_mapsTo {t : Point} {T : ℝ} (ht : t.1 ≤ T) :
    MapsTo (fun z : Point × Point => (z.2, t)) (paraBandTriangle t.1) (para_kernelTriangle T) ∧
    MapsTo (id : Point × Point → Point × Point) (paraBandTriangle t.1) (para_kernelTriangle T) ∧
    MapsTo (fun z : Point × Point => (z.1, t)) (paraBandTriangle t.1) (para_kernelTriangle T) :=
  ⟨fun _ ⟨hp, hpa, hat⟩ => ⟨hp.trans hpa, hat, ht⟩,
    fun _ ⟨hp, hpa, hat⟩ => ⟨hp, hpa, hat.le.trans ht⟩,
    fun _ ⟨hp, hpa, hat⟩ => ⟨hp, hpa.trans hat, ht⟩⟩

private theorem para_continuousOn_covarianceRow {X E : Type*}
    [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set X} {A B C : X → E →L[ℝ] E}
    (hA : ContinuousOn A D) (hB : ContinuousOn B D) (hC : ContinuousOn C D) :
    ContinuousOn (fun z => paraCovarianceRow (A z) (B z) (C z)) D := by
  let e := stdOrthonormalBasis ℝ E
  simp only [paraCovarianceRow_eq_sum e]
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact TensorProduct.continuous_tmul.comp_continuousOn
    ((hA.clm_apply (hB.clm_apply continuousOn_const)).prodMk
      (hC.clm_apply continuousOn_const))

section Bands

variable {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type uΩ} [MeasurableSpace Ω]

private theorem para_continuousOn_bandBareCovariance (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (i l : Fin 2) (t : Point) (ht : t.1 ≤ I.T) :
    ContinuousOn (fun z : Point × Point => paraBareCovarianceRow I i l t z.2 z.1)
      (paraBandTriangle t.1) := by
  have hB := hI.2.2.2.2.1.1.2.1
  have hT := hI.2.2.1.1
  obtain ⟨h₁, h₂, h₃⟩ := para_bandTriangle_mapsTo ht
  have hP := (isCovHeatKernel_yKernel S (differentiable_slice_of_isYMFlowOn S hB)
    hI.2.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2).1
  have hQ := contDiffOn_lift_yKernel hI.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2
  have hA := para_continuousOn_kernel_of_lift
    (fun s y t x => covDTerminalKernel (kernelConnection (yAct S) (I.B t) i) i
      (yKernel I.p' I.p s y t) x)
    (para_continuousOn_terminalKernel_lift S hT hB _ hP i)
  have hB' := para_continuousOn_kernel_of_lift (yKernel I.q I.p) hQ.continuousOn
  have hC := para_continuousOn_kernel_of_lift
    (fun s y t x => covDTerminalKernel (kernelConnection (yAct S) (I.B t) l) l
      (yKernel I.q I.p s y t) x)
    (para_continuousOn_terminalKernel_lift S hT hB _ hQ l)
  refine (para_continuousOn_covarianceRow
    (hA.comp (continuous_snd.prodMk continuous_const).continuousOn h₁)
    (hB'.mono h₂) (hC.comp (continuous_fst.prodMk continuous_const).continuousOn h₃)).congr ?_
  intro z hz
  exact paraBareCovarianceRow_eq_noiseRows I hI i l t z.2 z.1 hz.1 hz.2.1 hz.2.2 ht

private theorem para_continuousOn_threeKernelProduct {F G H : Point × Point → ℝ}
    {T : ℝ} {t : Point} (ht : t.1 ≤ T) (hF : ContinuousOn F (para_kernelTriangle T))
    (hG : ContinuousOn G (para_kernelTriangle T)) (hH : ContinuousOn H (para_kernelTriangle T)) :
    ContinuousOn (fun z : Point × Point => F (z.2, t) * G z * H (z.1, t))
      (paraBandTriangle t.1) := by
  obtain ⟨h₁, h₂, h₃⟩ := para_bandTriangle_mapsTo ht
  exact ((hF.comp (continuous_snd.prodMk continuous_const).continuousOn h₁).mul
    (hG.mono h₂)).mul (hH.comp (continuous_fst.prodMk continuous_const).continuousOn h₃)

private theorem para_continuousOn_bandBareFlat (T : ℝ) (hT : 0 < T)
    (i l : Fin 2) (t : Point) (ht : t.1 ≤ T) :
    ContinuousOn (fun z : Point × Point => paraBareFlatCovariance i l t z.2 z.1)
      (paraBandTriangle t.1) := by
  have h := para_continuousOn_threeKernelProduct ht
    (para_continuousOn_flatPartial hT i) (para_continuousOn_flatValue T)
    (para_continuousOn_flatPartial hT l)
  exact h

/-- Internal (#106). The regulated tensor defect of a three-leg band at a fixed terminal point. -/
@[expose] noncomputable def paraBandDefectIntegrand (I : Inputs S χ Ω)
    (ε K N L : ℝ) (i l : Fin 2) (t : ℝ × Torus2) (z : (ℝ × Torus2) × (ℝ × Torus2)) : Y₂ :=
  paraBandCovarianceWeight I.ρ χ ε K N L t.1 z.2.1 z.1.1 •
    paraBareCovarianceDefect I i l t z.2 z.1

private theorem para_continuous_bandWeight (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀) (ε K N L t : ℝ) :
    Continuous (fun z : Point × Point => paraBandCovarianceWeight I.ρ χ ε K N L t z.2.1 z.1.1) := by
  have hU : Continuous (fun z : Point × Point => t - z.2.1) := continuous_const.sub
    continuous_snd.fst
  have hV : Continuous (fun z : Point × Point => z.2.1 - z.1.1) :=
    continuous_snd.fst.sub continuous_fst.fst
  have hW : Continuous (fun z : Point × Point => t - z.1.1) := continuous_const.sub
    continuous_fst.fst
  have hR := continuous_rhoEps_of_mem hI.2.2.2.1 ε
  exact ((((continuous_dyadicCutoffN hχ K).comp hU).mul
    ((continuous_dyadicCutoffN hχ N).comp hV)).mul
    ((continuous_dyadicCutoffN hχ L).comp hW)).mul ((hR.comp hV).mul (hR.comp hW))

/-- Internal (#106). The actual band error is jointly continuous on the time triangle. -/
theorem continuousOn_paraBandDefectIntegrand (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀) (ε K N L : ℝ)
    (i l : Fin 2) (t : ℝ × Torus2) (ht : t.1 ≤ I.T) :
    ContinuousOn (paraBandDefectIntegrand I ε K N L i l t) (paraBandTriangle t.1) :=
  (para_continuous_bandWeight I hχ hI ε K N L t.1).continuousOn.smul
    ((para_continuousOn_bandBareCovariance I hI i l t ht).sub
      ((para_continuousOn_bandBareFlat I.T hI.2.2.1.1 i l t ht).smul continuousOn_const))

/-- Internal (#106). Joint a.e. strong measurability on the band triangle. -/
theorem aestronglyMeasurable_paraBandDefectIntegrand (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀) (ε K N L : ℝ)
    (i l : Fin 2) (t : ℝ × Torus2) (ht : t.1 ≤ I.T) :
    AEStronglyMeasurable (paraBandDefectIntegrand I ε K N L i l t)
      (volume.restrict (paraBandTriangle t.1)) :=
  (continuousOn_paraBandDefectIntegrand I hχ hI ε K N L i l t ht).aestronglyMeasurable
    (para_bandTriangle_isOpen t.1).measurableSet

private theorem para_bandWeight_mem_Icc {ρ χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hρ : ρ ∈ mollifierClass) {ε K N L s r t : ℝ} (hsr : s ≤ r) (hrt : r ≤ t) :
    paraBandCovarianceWeight ρ χ ε K N L t r s ∈ Icc 0 1 := by
  have hU := dyadicCutoffN_mem_Icc hχ K (t - r)
  have hV := dyadicCutoffN_mem_Icc hχ N (r - s)
  have hW := dyadicCutoffN_mem_Icc hχ L (t - s)
  have hR₁ := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) (sub_nonneg.mpr hsr)
  have hR₂ := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) (sub_nonneg.mpr (hsr.trans hrt))
  have hMul {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : a * b ∈ Icc 0 1 :=
    ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  exact hMul (hMul (hMul hU hV) hW) (hMul hR₁ hR₂)

private theorem para_lowerLag_of_dyadic_ne_zero {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {A u : ℝ} (hA : 0 < A) (hu : dyadicCutoffN χ A u ≠ 0) : 1 / (16 * A ^ 2) ≤ u := by
  have h := (hχ.2.2.1 (Function.mem_support.mpr hu)).1
  change (1 / 16 : ℝ) ≤ A ^ 2 * u at h
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h])

private noncomputable def para_bandLagAmplitude (κ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  z.2.2 ^ (1 / 2 - κ) * (z.2.2 / z.2.1) ^ (κ / 16) *
    z.1 ^ (-(3 / 2 : ℝ)) * z.2.1⁻¹ * z.2.2 ^ (-(3 / 2 : ℝ))

private theorem para_bounded_bandLagAmplitude {d T : ℝ} (hd : 0 < d) (κ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u v w, u ∈ Icc d T → v ∈ Icc d T → w ∈ Icc d T →
      para_bandLagAmplitude κ (u, v, w) ≤ M := by
  let Q := Icc d T ×ˢ Icc d T ×ˢ Icc d T
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hu : ContinuousOn (Prod.fst : ℝ × ℝ × ℝ → ℝ) Q := continuous_fst.continuousOn
  have hv : ContinuousOn (fun z : ℝ × ℝ × ℝ => z.2.1) Q := continuous_snd.fst.continuousOn
  have hw : ContinuousOn (fun z : ℝ × ℝ × ℝ => z.2.2) Q := continuous_snd.snd.continuousOn
  have h₁ (z : ℝ × ℝ × ℝ) (hz : z ∈ Q) : 0 < z.1 := hd.trans_le hz.1.1
  have h₂ (z : ℝ × ℝ × ℝ) (hz : z ∈ Q) : 0 < z.2.1 := hd.trans_le hz.2.1.1
  have h₃ (z : ℝ × ℝ × ℝ) (hz : z ∈ Q) : 0 < z.2.2 := hd.trans_le hz.2.2.1
  have ha : ContinuousOn (para_bandLagAmplitude κ) Q :=
    ((((hw.rpow_const (fun z hz => Or.inl (h₃ z hz).ne')).mul
      ((hw.div hv (fun z hz => (h₂ z hz).ne')).rpow_const
        (fun z hz => Or.inl (div_pos (h₃ z hz) (h₂ z hz)).ne'))).mul
      (hu.rpow_const (fun z hz => Or.inl (h₁ z hz).ne'))).mul
      (hv.inv₀ (fun z hz => (h₂ z hz).ne'))).mul (hw.rpow_const (fun z hz => Or.inl (h₃ z hz).ne'))
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn ha
  exact ⟨max M 0, le_max_right _ _, fun u v w hu hv hw =>
    (le_abs_self _).trans ((hM (u, v, w) ⟨hu, hv, hw⟩).trans (le_max_left _ _))⟩

private theorem para_integrableOn_bandSourcePower {κ B t : ℝ} (hκ : κ < 1) (ht : 0 ≤ t) :
    IntegrableOn (fun z : Point × Point => B * z.1.1 ^ (-κ)) (paraBandTriangle t) := by
  have h : IntervalIntegrable (fun s : ℝ => s ^ (-κ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hₛ := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp h).mono_set Ioo_subset_Ioc_self
  let U := Ioo 0 t ×ˢ (univ : Set Torus2)
  have hU : IntegrableOn (fun p : Point => B * p.1 ^ (-κ)) U := by
    change Integrable _ (((volume : Measure ℝ).prod (volume : Measure Torus2)).restrict U)
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    simpa only [mul_one] using ((hₛ.const_mul B).mul_prod
      (integrable_const (1 : ℝ) (μ := (volume : Measure Torus2))))
  have h₁ : IsFiniteMeasure ((volume : Measure Point).restrict U) := by
    change IsFiniteMeasure (((volume : Measure ℝ).prod (volume : Measure Torus2)).restrict U)
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    infer_instance
  have h₂ : IntegrableOn (fun z : Point × Point => B * z.1.1 ^ (-κ)) (U ×ˢ U) := by
    change Integrable _ (((volume : Measure Point).prod (volume : Measure Point)).restrict _)
    rw [← Measure.prod_restrict]
    simpa only [mul_one] using (hU.mul_prod (integrable_const (1 : ℝ)
      (μ := (volume : Measure Point).restrict U)))
  exact h₂.mono_set fun z ⟨hp, hpa, hat⟩ =>
    ⟨⟨⟨hp, hpa.trans hat⟩, mem_univ z.1.2⟩, ⟨⟨hp.trans hpa, hat⟩, mem_univ z.2.2⟩⟩

private theorem para_bandDefectBound_of_lags (I : Inputs S χ Ω) {C₀ ϰ T₀ c H : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀) (hc : 0 < c) (hH : 0 ≤ H)
    {ε K N L : ℝ} (hK : 0 < K) (hN : 0 < N) (hL : 0 < L)
    (i l : Fin 2) (t : Point) (ht : t.1 ≤ I.T)
    (hPoint : ∀ z ∈ paraBandTriangle t.1,
      let u := t.1 - z.2.1
      let v := z.2.1 - z.1.1
      let w := t.1 - z.1.1
      ‖paraBareCovarianceDefect I i l t z.2 z.1‖ ≤
        H * z.1.1 ^ (-kappaOf ϰ) * para_bandLagAmplitude (kappaOf ϰ) (u, v, w) *
          Real.exp (-(c * (dist t.2 z.2.2 ^ 2 / u + dist z.2.2 z.1.2 ^ 2 / v +
            dist t.2 z.1.2 ^ 2 / w)))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ paraBandTriangle t.1,
      ‖paraBandDefectIntegrand I ε K N L i l t z‖ ≤ B * z.1.1 ^ (-kappaOf ϰ) := by
  let d := min (1 / (16 * K ^ 2)) (min (1 / (16 * N ^ 2)) (1 / (16 * L ^ 2)))
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨M, hM, hbd⟩ := para_bounded_bandLagAmplitude hd (T := I.T) (kappaOf ϰ)
  refine ⟨H * M, mul_nonneg hH hM, ?_⟩
  intro z hz
  obtain ⟨hs, hsr, hrt⟩ := hz
  let u := t.1 - z.2.1
  let v := z.2.1 - z.1.1
  let w := t.1 - z.1.1
  let W := paraBandCovarianceWeight I.ρ χ ε K N L t.1 z.2.1 z.1.1
  have hW := para_bandWeight_mem_Icc hχ hI.2.2.2.1 (ε := ε) (K := K) (N := N) (L := L)
    hsr.le hrt.le
  change ‖W • paraBareCovarianceDefect I i l t z.2 z.1‖ ≤ _
  by_cases hzero : W = 0
  · rw [hzero, zero_smul, norm_zero]
    exact mul_nonneg (mul_nonneg hH hM) (Real.rpow_nonneg hs.le _)
  have hU : dyadicCutoffN χ K u ≠ 0 := left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul hzero))
  have hV : dyadicCutoffN χ N v ≠ 0 := right_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul hzero))
  have hL' : dyadicCutoffN χ L w ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hzero)
  have hdu : d ≤ u := (min_le_left _ _).trans (para_lowerLag_of_dyadic_ne_zero hχ hK hU)
  have hdv : d ≤ v := ((min_le_right _ _).trans (min_le_left _ _)).trans
    (para_lowerLag_of_dyadic_ne_zero hχ hN hV)
  have hdw : d ≤ w := ((min_le_right _ _).trans (min_le_right _ _)).trans
    (para_lowerLag_of_dyadic_ne_zero hχ hL hL')
  have huT : u ≤ I.T := (sub_le_self _ (hs.trans hsr).le).trans ht
  have hwT : w ≤ I.T := (sub_le_self _ hs.le).trans ht
  have hvT : v ≤ I.T := ((sub_le_sub_right hrt.le _).trans hwT)
  have hA : 0 ≤ para_bandLagAmplitude (kappaOf ϰ) (u, v, w) := by
    unfold para_bandLagAmplitude
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hd.trans_le hdw).le _)
      (Real.rpow_nonneg (div_nonneg (hd.trans_le hdw).le (hd.trans_le hdv).le) _))
      (Real.rpow_nonneg (hd.trans_le hdu).le _)) (inv_nonneg.mpr (hd.trans_le hdv).le))
      (Real.rpow_nonneg (hd.trans_le hdw).le _)
  have hE : Real.exp (-(c * (dist t.2 z.2.2 ^ 2 / u + dist z.2.2 z.1.2 ^ 2 / v +
      dist t.2 z.1.2 ^ 2 / w))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hc.le (add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) (hd.trans_le hdu).le)
      (div_nonneg (sq_nonneg _) (hd.trans_le hdv).le))
      (div_nonneg (sq_nonneg _) (hd.trans_le hdw).le))))
  rw [norm_smul, Real.norm_of_nonneg hW.1]
  refine (mul_le_of_le_one_left (norm_nonneg
    (paraBareCovarianceDefect I i l t z.2 z.1)) hW.2).trans ((hPoint z ⟨hs, hsr, hrt⟩).trans ?_)
  refine (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hH (Real.rpow_nonneg hs.le _)) hA)
    hE).trans ?_
  exact (mul_le_mul_of_nonneg_left (hbd u v w ⟨hdu, huT⟩ ⟨hdv, hvT⟩ ⟨hdw, hwT⟩)
    (mul_nonneg hH (Real.rpow_nonneg hs.le _))).trans_eq (by ring)

private theorem para_eventually_kappa_lt_one :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), kappaOf ϰ < 1 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < (1 / 2))] with ϰ hϰ
  have h : ϰ ^ (64 : ℕ) ≤ ϰ := pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num))
    (by decide : (64 : ℕ) ≠ 0)
  exact h.trans_lt (hϰ.2.trans (by norm_num))

/-- Internal (#106). Joint integrability and strong measurability of every regulated band. -/
@[expose] noncomputable def RemainingBandJointIntegrability
    (S : YMHSetting n 𝔤 V) (χ : ℝ → ℝ) : Prop :=
  UniformBound.{uΩ} S χ (fun I _ _ =>
    ∀ (m j k r : ℕ) (i l : Fin 2) (t : ℝ × Torus2), t.1 ∈ Icc 0 I.T →
      let ε := ((2 : ℝ) ^ m)⁻¹
      let K := (2 : ℝ) ^ j
      let N := (2 : ℝ) ^ k
      let L := (2 : ℝ) ^ r
      let F := paraBandDefectIntegrand I ε K N L i l t
      let D := paraBandTriangle t.1
      IntegrableOn F D ∧ AEStronglyMeasurable F (volume.restrict D))

/-- Internal (#106). The three-leg envelope dominates the actual regulated tensor band. -/
theorem remainingBandJointIntegrability (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) : RemainingBandJointIntegrability.{uΩ} S χ := by
  obtain ⟨c, hc, h⟩ := remainingBareTriangleEnvelope.{uΩ} S χ
  unfold UniformBound at h
  unfold RemainingBandJointIntegrability UniformBound
  filter_upwards [h] with C₀ h
  filter_upwards [h, para_eventually_kappa_lt_one] with ϰ h hκ
  obtain ⟨T₀, hT₀, C, hC, hPt⟩ := h
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI m j k r i l t ht ε K N L F D
  let H := C * I.T ^ (-3 * deltaLossOf ϰ) * I.T ^ (-(1 - 4 * kappaOf ϰ) / 2)
  have hT := hI.2.2.1.1
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hm := aestronglyMeasurable_paraBandDefectIntegrand I hχ hI ε K N L i l t ht.2
  refine ⟨?_, hm⟩
  obtain ⟨B, hB, hNorm⟩ := para_bandDefectBound_of_lags I hχ hI hc hH
    (ε := ε) (K := K) (N := N) (L := L) (by dsimp only [K]; positivity)
    (by dsimp only [N]; positivity) (by dsimp only [L]; positivity) i l t ht.2 (by
      intro z hz u v w
      have h := hPt I hI i l t z.2 z.1 hz.1 hz.2.1 hz.2.2 ht.2
      convert h using 1
      dsimp only [H, para_bandLagAmplitude, u, v, w]
      ring)
  exact (para_integrableOn_bandSourcePower (B := B) hκ ht.1).mono' hm
    (ae_restrict_of_forall_mem (para_bandTriangle_isOpen t.1).measurableSet hNorm)

end Bands

section IntegrationOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal (#106). Fubini on the open triangle, in both orders. -/
theorem paraBandTriangle_integral_eq_both_orders (t : ℝ)
    (f : (ℝ × Torus2) × (ℝ × Torus2) → E) (hf : IntegrableOn f (paraBandTriangle t)) :
    (∫ z in paraBandTriangle t, f z) =
        (∫ p in Ioo 0 t ×ˢ (univ : Set Torus2),
          ∫ a in Ioo p.1 t ×ˢ (univ : Set Torus2), f (p, a)) ∧
      (∫ z in paraBandTriangle t, f z) =
        (∫ a in Ioo 0 t ×ˢ (univ : Set Torus2),
          ∫ p in Ioo 0 a.1 ×ˢ (univ : Set Torus2), f (p, a)) := by
  classical
  let D := paraBandTriangle t
  let U := Ioo 0 t ×ˢ (univ : Set Torus2)
  let A (p : Point) := Ioo p.1 t ×ˢ (univ : Set Torus2)
  let P (a : Point) := Ioo 0 a.1 ×ˢ (univ : Set Torus2)
  let μ := (volume : Measure Point)
  have hD : MeasurableSet D := (para_bandTriangle_isOpen t).measurableSet
  have hU : MeasurableSet U := measurableSet_Ioo.prod MeasurableSet.univ
  have h₀ : Integrable (D.indicator f) (μ.prod μ) := (integrable_indicator_iff hD).mpr hf
  have h₁ (p : Point) : (∫ a, D.indicator f (p, a) ∂μ) =
      U.indicator (fun p => ∫ a in A p, f (p, a) ∂μ) p := by
    by_cases hp : p ∈ U
    · rw [indicator_of_mem hp, ← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
      apply integral_congr_ae
      exact Eventually.of_forall fun a => by
        have hp₀ := hp.1.1
        by_cases ha : a ∈ A p
        · exact (indicator_of_mem (show (p, a) ∈ D from ⟨hp₀, ha.1⟩) _).trans
            (indicator_of_mem ha (fun a => f (p, a))).symm
        · exact (indicator_of_notMem (fun h : (p, a) ∈ D => ha ⟨h.2, mem_univ _⟩) _).trans
            (indicator_of_notMem ha _).symm
    · rw [indicator_of_notMem hp]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun a =>
        indicator_of_notMem (fun h : (p, a) ∈ D => hp ⟨⟨h.1, h.2.1.trans h.2.2⟩, mem_univ _⟩) _)
  have h₂ (a : Point) : (∫ p, D.indicator f (p, a) ∂μ) =
      U.indicator (fun a => ∫ p in P a, f (p, a) ∂μ) a := by
    by_cases ha : a ∈ U
    · rw [indicator_of_mem ha, ← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        have hat := ha.1.2
        by_cases hp : p ∈ P a
        · exact (indicator_of_mem (show (p, a) ∈ D from ⟨hp.1.1, hp.1.2, hat⟩) _).trans
            (indicator_of_mem hp (fun p => f (p, a))).symm
        · exact (indicator_of_notMem (fun h : (p, a) ∈ D => hp ⟨⟨h.1, h.2.1⟩, mem_univ _⟩) _).trans
            (indicator_of_notMem hp _).symm
    · rw [indicator_of_notMem ha]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun p =>
        indicator_of_notMem (fun h : (p, a) ∈ D => ha ⟨⟨h.1.trans h.2.1, h.2.2⟩, mem_univ _⟩) _)
  change (∫ z in D, f z ∂(μ.prod μ)) = (∫ p in U, ∫ a in A p, f (p, a) ∂μ ∂μ) ∧
    (∫ z in D, f z ∂(μ.prod μ)) = (∫ a in U, ∫ p in P a, f (p, a) ∂μ ∂μ)
  rw [← integral_indicator hD]
  constructor
  · rw [integral_prod _ h₀, show (fun p => ∫ a, D.indicator f (p, a) ∂μ) = _ from funext h₁,
      integral_indicator hU]
  · rw [integral_prod_symm _ h₀, show (fun a => ∫ p, D.indicator f (p, a) ∂μ) = _ from funext h₂,
      integral_indicator hU]

end IntegrationOrder

section FlatBands

/-- Internal (#106). The flat band with an optional middle lag multiplier. -/
@[expose] noncomputable def paraFlatBandIntegrand (ρ χ γ : ℝ → ℝ) (ε K L : ℝ)
    (i l : Fin 2) (t : ℝ × Torus2) (z : (ℝ × Torus2) × (ℝ × Torus2)) : ℝ :=
  let u := t.1 - z.2.1
  let v := z.2.1 - z.1.1
  let w := t.1 - z.1.1
  (dyadicCutoffN χ K u * γ v * dyadicCutoffN χ L w) *
    (rhoEps ρ ε v * rhoEps ρ ε w) * paraBareFlatCovariance i l t z.2 z.1

private theorem para_continuousOn_flatBandIntegrand {ρ χ γ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) (hγ : Continuous γ)
    (ε K L : ℝ) (i l : Fin 2) (t : Point) :
    ContinuousOn (paraFlatBandIntegrand ρ χ γ ε K L i l t) (paraBandTriangle t.1) := by
  by_cases ht : 0 < t.1
  · have hu : Continuous (fun z : Point × Point => t.1 - z.2.1) :=
      continuous_const.sub continuous_snd.fst
    have hv : Continuous (fun z : Point × Point => z.2.1 - z.1.1) :=
      continuous_snd.fst.sub continuous_fst.fst
    have hw : Continuous (fun z : Point × Point => t.1 - z.1.1) :=
      continuous_const.sub continuous_fst.fst
    have hR := continuous_rhoEps_of_mem hρ ε
    exact (((((continuous_dyadicCutoffN hχ K).comp hu).mul (hγ.comp hv)).mul
      ((continuous_dyadicCutoffN hχ L).comp hw)).mul ((hR.comp hv).mul
        (hR.comp hw))).continuousOn.mul (para_continuousOn_bandBareFlat t.1 ht i l t le_rfl)
  · have hD : paraBandTriangle t.1 = ∅ := eq_empty_iff_forall_notMem.mpr
      fun _ ⟨hp, hpa, hat⟩ => ht (hp.trans (hpa.trans hat))
    rw [hD]
    exact continuousOn_empty _

/-- Internal (#106). Joint a.e. strong measurability of the regulated flat row. -/
theorem aestronglyMeasurable_paraFlatBandIntegrand {ρ χ γ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) (hγ : Continuous γ)
    (ε K L : ℝ) (i l : Fin 2) (t : ℝ × Torus2) :
    AEStronglyMeasurable (paraFlatBandIntegrand ρ χ γ ε K L i l t)
      (volume.restrict (paraBandTriangle t.1)) :=
  (para_continuousOn_flatBandIntegrand hρ hχ hγ ε K L i l t).aestronglyMeasurable
    (para_bandTriangle_isOpen t.1).measurableSet

private theorem para_flatBandValueBound {τ d B : ℝ} (hd : 0 < d) (hdτ : d ≤ τ) (hB : 0 ≤ B)
    (x : Torus2) (hb : torusHeatKernel τ x ≤ B * Real.exp (-‖x‖ ^ 2 / (8 * τ)) / τ) :
    |torusHeatKernel τ x| ≤ B * d⁻¹ := by
  have hτ := hd.trans_le hdτ
  rw [abs_of_pos (torusHeatKernel_pos hτ _)]
  refine hb.trans ?_
  rw [div_eq_mul_inv, mul_assoc]
  have hn : -‖x‖ ^ 2 / (8 * τ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (inv_nonneg.mpr hτ.le)
    (Real.exp_le_one_iff.mpr hn)).trans (inv_anti₀ hd hdτ)) hB

private theorem para_flatBandGradientBound {τ d B : ℝ} (hd : 0 < d) (hdτ : d ≤ τ) (hB : 0 ≤ B)
    (i : Fin 2) (x y : Torus2)
    (hb : |torusPartial i (torusHeatKernel τ) (x - y)| ≤
      B * τ ^ (-(3 / 2 : ℝ)) * Real.exp (-(dist x y ^ 2 / (16 * τ)))) :
    |torusPartial i (torusHeatKernel τ) (x - y)| ≤ B * d ^ (-(3 / 2 : ℝ)) := by
  have hn : -(dist x y ^ 2 / (16 * τ)) ≤ 0 := neg_nonpos.mpr
    (div_nonneg (sq_nonneg _) (by have := hd.trans_le hdτ; positivity))
  exact hb.trans ((mul_le_of_le_one_right (mul_nonneg hB
    (Real.rpow_nonneg (hd.trans_le hdτ).le _)) (Real.exp_le_one_iff.mpr hn)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd hdτ (by norm_num)) hB))

/-- Internal (#106). The flat band and its bounded middle multipliers are integrable. -/
theorem integrableOn_paraFlatBandIntegrand (S : YMHSetting n 𝔤 V) {ρ χ γ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) (hγ : Continuous γ)
    (hγ₁ : ∀ v : ℝ, 0 < v → γ v ∈ Icc 0 1)
    {ε K L : ℝ} (hε : 0 < ε) (hK : 0 < K) (hL : 0 < L) (i l : Fin 2)
    (t : ℝ × Torus2) (ht : t.1 ∈ Icc 0 1) :
    IntegrableOn (paraFlatBandIntegrand ρ χ γ ε K L i l t) (paraBandTriangle t.1) := by
  obtain ⟨A, hA, hGrad⟩ := exists_abs_paraFlatGradient_le_gaussian S
  obtain ⟨B, hB, hVal⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  let d := min (1 / (16 * K ^ 2)) (min (ε ^ 2) (1 / (16 * L ^ 2)))
  let P := A * d ^ (-(3 / 2 : ℝ))
  let Q := B * d⁻¹
  have hd : 0 < d := by dsimp only [d]; positivity
  have hP : 0 ≤ P := mul_nonneg hA.le (Real.rpow_nonneg hd.le _)
  have hQ : 0 ≤ Q := mul_nonneg hB.le (inv_nonneg.mpr hd.le)
  have hI := para_integrableOn_bandSourcePower (κ := 0) (B := P * Q * P) (by norm_num) ht.1
  refine hI.mono' (aestronglyMeasurable_paraFlatBandIntegrand hρ hχ hγ ε K L i l t)
    (ae_restrict_of_forall_mem (para_bandTriangle_isOpen t.1).measurableSet ?_)
  intro z ⟨hp, hpa, hat⟩
  let u := t.1 - z.2.1
  let v := z.2.1 - z.1.1
  let w := t.1 - z.1.1
  let W := (dyadicCutoffN χ K u * γ v * dyadicCutoffN χ L w) *
    (rhoEps ρ ε v * rhoEps ρ ε w)
  change ‖W * paraBareFlatCovariance i l t z.2 z.1‖ ≤ P * Q * P * z.1.1 ^ (-(0 : ℝ))
  rw [neg_zero, Real.rpow_zero, mul_one]
  by_cases hW : W = 0
  · rw [hW, zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg hP hQ) hP
  have hu := sub_pos.mpr hat
  have hv := sub_pos.mpr hpa
  have hw := sub_pos.mpr (hpa.trans hat)
  have hu₀ : d ≤ u := (min_le_left _ _).trans (para_lowerLag_of_dyadic_ne_zero hχ hK
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hW))))
  have hw₀ : d ≤ w := ((min_le_right _ _).trans (min_le_right _ _)).trans
    (para_lowerLag_of_dyadic_ne_zero hχ hL (right_ne_zero_of_mul (left_ne_zero_of_mul hW)))
  have hv₀ : d ≤ v := ((min_le_right _ _).trans (min_le_left _ _)).trans (le_of_not_ge
    fun h => (left_ne_zero_of_mul (right_ne_zero_of_mul hW))
      (rhoEps_eq_zero_of_mem_Icc_lag hρ hε ⟨hv.le, h⟩))
  have hu₁ : u ≤ 1 := (sub_le_self _ (hp.trans hpa).le).trans ht.2
  have hw₁ : w ≤ 1 := (sub_le_self _ hp.le).trans ht.2
  have hv₁ : v ≤ 1 := (sub_le_sub_right hat.le _).trans hw₁
  have hP₁ := para_flatBandGradientBound hd hu₀ hA.le i t.2 z.2.2 (hGrad hu hu₁ i t.2 z.2.2)
  have hQ₁ := para_flatBandValueBound hd hv₀ hB.le (z.2.2 - z.1.2) (hVal hv hv₁ _)
  have hP₂ := para_flatBandGradientBound hd hw₀ hA.le l t.2 z.1.2 (hGrad hw hw₁ l t.2 z.1.2)
  have hMul {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : a * b ∈ Icc 0 1 :=
    ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  have hU : W ∈ Icc 0 1 := hMul (hMul (hMul (dyadicCutoffN_mem_Icc hχ K u)
    (hγ₁ v hv)) (dyadicCutoffN_mem_Icc hχ L w))
    (hMul (rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hv.le)
      (rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hw.le))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hU.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hU.2).trans ?_
  change |torusPartial i (torusHeatKernel u) (t.2 - z.2.2) *
    torusHeatKernel v (z.2.2 - z.1.2) * torusPartial l (torusHeatKernel w) (t.2 - z.1.2)| ≤ _
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul hP₁ hQ₁ (abs_nonneg _) hP) hP₂ (abs_nonneg _) (mul_nonneg hP hQ)

end FlatBands

section BandIdentification

variable {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type uΩ} [MeasurableSpace Ω]

/-- Internal (#106). The integrated regulated tensor band on the open time triangle. -/
@[expose] noncomputable def paraBandDefectIntegral (I : Inputs S χ Ω)
    (ε K N L : ℝ) (i l : Fin 2) (t : ℝ × Torus2) : Y₂ :=
  ∫ z in paraBandTriangle t.1, paraBandDefectIntegrand I ε K N L i l t z

private theorem para_restrict_timeSpatial_Ioo_eq_Ioc (s t : ℝ) :
    (volume : Measure Point).restrict (Ioo s t ×ˢ (univ : Set Torus2)) =
      volume.restrict (Prod.fst ⁻¹' Ioc s t) := by
  have h : Prod.fst ⁻¹' Ioc s t = Ioc s t ×ˢ (univ : Set Torus2) := by
    ext z
    simp [Set.mem_preimage]
  rw [h, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Ioc]

private theorem para_testedBandIntegral_eq (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀)
    (m j k r : ℕ) (i l : Fin 2) (z : ℝ × Cell) (hz : z.1 ∈ Ioc 0 I.T)
    (hz₁ : z.1 ≤ 1) (u v : Y)
    (hD : IntegrableOn (paraBandDefectIntegrand I (((2 : ℝ) ^ m)⁻¹)
      ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) ((2 : ℝ) ^ r) i l (z.1, torusProj z.2))
      (paraBandTriangle z.1)) :
    let t : Point := (z.1, torusProj z.2)
    let ε := ((2 : ℝ) ^ m)⁻¹
    let K := (2 : ℝ) ^ j
    let N := (2 : ℝ) ^ k
    let L := (2 : ℝ) ^ r
    (∫ a in Ioo 0 z.1 ×ˢ (univ : Set Torus2), paraCutoffMeanCovarianceEntry I m j k r i l z u v a) =
      inner ℝ (u ⊗ₜ[ℝ] v) (paraBandDefectIntegral I ε K N L i l t) +
        (∫ p in paraBandTriangle t.1,
          paraFlatBandIntegrand I.ρ χ (dyadicCutoffN χ N) ε K L i l t p) *
          inner ℝ (u ⊗ₜ[ℝ] v) (noiseCovarianceTensor 𝔤 V) := by
  intro t ε K N L
  let D := paraBandTriangle t.1
  let F := paraBandDefectIntegrand I ε K N L i l t
  let G := paraFlatBandIntegrand I.ρ χ (dyadicCutoffN χ N) ε K L i l t
  let e := u ⊗ₜ[ℝ] v
  let σ := inner ℝ e (noiseCovarianceTensor 𝔤 V)
  let B : Point × Point → ℝ := fun p => inner ℝ e (F p) + G p * σ
  have hG : IntegrableOn G D := integrableOn_paraFlatBandIntegrand S hI.2.2.2.1 hχ
    (continuous_dyadicCutoffN hχ N) (fun w _ => dyadicCutoffN_mem_Icc hχ N w)
    (by dsimp [ε]; positivity) (by dsimp [K]; positivity) (by dsimp [L]; positivity)
    i l t ⟨hz.1.le, hz₁⟩
  have hDF : IntegrableOn F D := hD
  have hB : IntegrableOn B D := (hDF.const_inner e).add (hG.mul_const σ)
  have he (a p : Point) (hp : 0 < p.1) (hpa : p.1 < a.1) (hat : a.1 < t.1) :
      paraCutoffMeanCovarianceIntegrand I m j k r i l z u v a p = B (p, a) := by
    rw [paraCutoffMeanCovarianceIntegrand_eq_weight_mul I hI hχ m j k r i l z hz a p hp hpa hat]
    let W := paraBandCovarianceWeight I.ρ χ ε K N L t.1 a.1 p.1
    let P := paraBareFlatCovariance i l t a p
    let Q := paraBareCovarianceRow I i l t a p
    change W * inner ℝ e Q = inner ℝ e (W • (Q - P • noiseCovarianceTensor 𝔤 V)) +
      (W * P) * σ
    rw [real_inner_smul_right e (Q - P • noiseCovarianceTensor 𝔤 V) W,
      inner_sub_right, real_inner_smul_right e (noiseCovarianceTensor 𝔤 V) P]
    dsimp only [σ]
    ring
  calc
    _ = ∫ a in Ioo 0 t.1 ×ˢ (univ : Set Torus2),
        ∫ p in Ioo 0 a.1 ×ˢ (univ : Set Torus2), B (p, a) := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ)
      intro a ha
      rw [paraCutoffMeanCovarianceEntry, ← para_restrict_timeSpatial_Ioo_eq_Ioc]
      exact setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ)
        fun p hp => he a p hp.1.1 hp.1.2 ha.1.2
    _ = ∫ p in D, B p := (paraBandTriangle_integral_eq_both_orders t.1 B hB).2.symm
    _ = _ := by
      change (∫ p in D, inner ℝ e (F p) + G p * σ) = _
      rw [integral_add (hDF.const_inner e) (hG.mul_const σ), integral_mul_const,
        integral_inner hDF]
      rfl

/-- Internal (#106). Each tested Wiener band splits into the tensor defect and the flat band. -/
theorem eventually_paraTestedBandIntegral_eq (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
        ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (I : Inputs S χ Ω),
          I.Admissible C₀ ϰ T₀ → ∀ (m j k r : ℕ) (i l : Fin 2) (z : ℝ × (Fin 2 → ℝ)),
          z.1 ∈ Ioc 0 I.T → ∀ u v : Y,
          let t : Point := (z.1, torusProj z.2)
          let ε := ((2 : ℝ) ^ m)⁻¹
          let K := (2 : ℝ) ^ j
          let N := (2 : ℝ) ^ k
          let L := (2 : ℝ) ^ r
          (∫ a in Ioo 0 z.1 ×ˢ (univ : Set Torus2),
            paraCutoffMeanCovarianceEntry I m j k r i l z u v a) =
            inner ℝ (u ⊗ₜ[ℝ] v) (paraBandDefectIntegral I ε K N L i l t) +
              (∫ p in paraBandTriangle t.1,
                paraFlatBandIntegrand I.ρ χ (dyadicCutoffN χ N) ε K L i l t p) *
                inner ℝ (u ⊗ₜ[ℝ] v) (noiseCovarianceTensor 𝔤 V) := by
  have h := remainingBandJointIntegrability.{uΩ} S hχ
  unfold RemainingBandJointIntegrability UniformBound at h
  filter_upwards [h] with C₀ h
  filter_upwards [h] with ϰ h
  obtain ⟨T₀, hT₀, _, _, hInt⟩ := h
  refine ⟨T₀, hT₀, ?_⟩
  intro Ω _ I hI m j k r i l z hz u v
  exact para_testedBandIntegral_eq I hχ hI m j k r i l z hz
    (hz.2.trans (hI.2.2.1.2.trans (hT₀.2.trans (by norm_num)))) u v
    (hInt I hI m j k r i l (z.1, torusProj z.2) ⟨hz.1.le, hz.2⟩).1

end BandIdentification

section FlatReassembly

private theorem para_triangle_integral_eq_fourfold {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ} (f : Point × Point → E)
    (hf : IntegrableOn f (paraBandTriangle t)) :
    (∫ z in paraBandTriangle t, f z) =
      ∫ s in Ioo 0 t, ∫ y : Torus2, ∫ r in Ioo s t, ∫ z : Torus2, f ((s, y), (r, z)) := by
  classical
  let D := paraBandTriangle t
  let F := D.indicator f
  let ν := (volume : Measure Torus2)
  let μ := (volume : Measure ℝ).prod ν
  have hD := (para_bandTriangle_isOpen t).measurableSet
  have hF : Integrable F (μ.prod μ) := (integrable_indicator_iff hD).mpr hf
  have hSlice : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ y ∂ν, Integrable (fun a => F ((s, y), a)) μ :=
    Measure.ae_ae_of_ae_prod ((integrable_prod_iff hF.aestronglyMeasurable).mp hF).1
  have hEq : ∀ᵐ s ∂(volume : Measure ℝ),
      (∫ y : Torus2, ∫ a, F ((s, y), a) ∂μ) =
        (Ioo 0 t).indicator (fun s =>
          ∫ y : Torus2, ∫ r in Ioo s t, ∫ z : Torus2, f ((s, y), (r, z))) s := by
    filter_upwards [hSlice] with s hSlice
    by_cases hs : s ∈ Ioo 0 t
    · rw [indicator_of_mem hs]
      apply integral_congr_ae
      filter_upwards [hSlice] with y hy
      rw [integral_prod _ hy, ← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      exact Eventually.of_forall fun r => by
        by_cases hr : r ∈ Ioo s t
        · rw [indicator_of_mem hr]
          exact integral_congr_ae (Eventually.of_forall fun z =>
            indicator_of_mem (show ((s, y), (r, z)) ∈ D from ⟨hs.1, hr⟩) f)
        · rw [indicator_of_notMem hr]
          exact integral_eq_zero_of_ae (Eventually.of_forall fun z =>
            indicator_of_notMem (fun h : ((s, y), (r, z)) ∈ D => hr h.2) f)
    · rw [indicator_of_notMem hs]
      apply integral_eq_zero_of_ae
      exact Eventually.of_forall fun y => integral_eq_zero_of_ae (Eventually.of_forall fun a =>
        indicator_of_notMem (fun h : ((s, y), a) ∈ D => hs ⟨h.1, h.2.1.trans h.2.2⟩) f)
  change (∫ z in D, f z ∂(μ.prod μ)) = _
  rw [← integral_indicator hD, integral_prod _ hF, integral_prod _ hF.integral_prod_left]
  exact (integral_congr_ae hEq).trans (integral_indicator measurableSet_Ioo)

private theorem para_flat_noMiddle_eq_explicit (S : YMHSetting n 𝔤 V) {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass)
    {ε K L : ℝ} (hε : 0 < ε) (hK : 0 < K) (hL : 0 < L)
    (i l : Fin 2) (t : Point) (ht : t.1 ∈ Icc 0 1) :
    (∫ z in paraBandTriangle t.1, paraFlatBandIntegrand ρ χ (fun _ => 1) ε K L i l t z) =
      flatExplicitBandCovariance ρ χ ε K L t.1 t.2 i l := by
  have hInt := integrableOn_paraFlatBandIntegrand S hρ hχ (continuous_const (y := (1 : ℝ)))
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) hε hK hL i l t ht
  rw [para_triangle_integral_eq_fourfold _ hInt, flatExplicitBandCovariance,
    intervalIntegral.integral_of_le ht.1, ← restrict_Ioo_eq_restrict_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [intervalIntegral.integral_of_le hs.2.le, ← restrict_Ioo_eq_restrict_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r _
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only [paraFlatBandIntegrand, paraBareFlatCovariance]
      ring

/-- Internal (#106). Summing the middle lag bands gives the explicit flat covariance. -/
theorem paraFlatBand_sum_eq_explicit (S : YMHSetting n 𝔤 V) {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) {T : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1 / 128)
    (m : ℕ) {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (i l : Fin 2) (t : ℝ × Torus2) (ht : t.1 ∈ Icc 0 T) :
    let ε := ((2 : ℝ) ^ m)⁻¹
    let J := (Finset.range (m + 2)).filter (fun k => lowDyadicScale T ≤ (2 : ℝ) ^ k)
    (∑ k ∈ J, ∫ z in paraBandTriangle t.1,
      paraFlatBandIntegrand ρ χ (dyadicCutoffN χ ((2 : ℝ) ^ k)) ε K L i l t z) =
      flatExplicitBandCovariance ρ χ ε K L t.1 t.2 i l := by
  intro ε J
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have ht₁ : t.1 ∈ Icc 0 1 := ⟨ht.1, ht.2.trans (hT₁.trans (by norm_num))⟩
  rw [← para_flat_noMiddle_eq_explicit S hρ hχ hε hK hL i l t ht₁, ← integral_finsetSum]
  · apply setIntegral_congr_fun (para_bandTriangle_isOpen t.1).measurableSet
    intro z ⟨hp, hpa, hat⟩
    let u := t.1 - z.2.1
    let v := z.2.1 - z.1.1
    let w := t.1 - z.1.1
    let H := dyadicCutoffN χ K u * dyadicCutoffN χ L w * rhoEps ρ ε w *
      paraBareFlatCovariance i l t z.2 z.1
    have hv : v ∈ Ioc 0 T := ⟨sub_pos.mpr hpa, (sub_le_self _ hp.le).trans (hat.le.trans ht.2)⟩
    have h := sum_rhoEps_dyadicCutoffN_eq hχ hρ hT hT₁ m hv
    calc
      _ = ∑ k ∈ J, H * (rhoEps ρ ε v * dyadicCutoffN χ ((2 : ℝ) ^ k) v) := by
        exact Finset.sum_congr rfl fun k _ => by dsimp only [H, paraFlatBandIntegrand]; ring
      _ = H * rhoEps ρ ε v := by rw [← Finset.mul_sum, h]
      _ = _ := by dsimp only [H, paraFlatBandIntegrand]; ring
  · intro k _
    exact integrableOn_paraFlatBandIntegrand S hρ hχ (continuous_dyadicCutoffN hχ _)
      (fun τ _ => dyadicCutoffN_mem_Icc hχ _ τ) hε hK hL i l t ht₁

end FlatReassembly

section BandDifferences

variable {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type uΩ} [MeasurableSpace Ω]

private theorem para_admissible_larger_horizon (I : Inputs S χ Ω) {C₀ ϰ T₀ T₁ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (hT : T₀ ≤ T₁) : I.Admissible C₀ ϰ T₁ :=
  ⟨hI.1, hI.2.1, ⟨hI.2.2.1.1, hI.2.2.1.2.trans hT⟩, hI.2.2.2⟩

/-- Internal (#106). Cutoff differences of the jointly integrated tensor bands. -/
theorem paraBandDefectIntegral_difference_le (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound.{uΩ} S χ (fun I ϰ C =>
      ∀ (m m' j k r : ℕ) (i l : Fin 2) (t : ℝ × Torus2), t.1 ∈ Icc 0 I.T →
        let ε := ((2 : ℝ) ^ m)⁻¹
        let δ := ((2 : ℝ) ^ m')⁻¹
        let K := (2 : ℝ) ^ j
        let N := (2 : ℝ) ^ k
        let L := (2 : ℝ) ^ r
        ‖paraBandDefectIntegral I ε K N L i l t - paraBandDefectIntegral I δ K N L i l t‖ ≤
          (6 * max ε δ * N) ^ (kappaOf ϰ / 8) * (C * I.T ^ (-3 * deltaLossOf ϰ) *
            I.T ^ (-(1 - 4 * kappaOf ϰ) / 2) * (max K (max N L)) ^ (-1 + 4 * kappaOf ϰ))) := by
  have h₁ := remainingBandJointIntegrability.{uΩ} S hχ
  have h₂ := remainingBandDifferenceEstimate.{uΩ} S hχ
  unfold RemainingBandJointIntegrability UniformBound at h₁
  unfold UniformBound at h₂ ⊢
  filter_upwards [h₁, h₂] with C₀ h₁ h₂
  filter_upwards [h₁, h₂] with ϰ h₁ h₂
  obtain ⟨T₁, hT₁, _, _, h₁⟩ := h₁
  obtain ⟨T₂, hT₂, C, hC, h₂⟩ := h₂
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, C, hC, ?_⟩
  intro Ω _ I hI m m' j k r i l t ht ε δ K N L
  let D := paraBandTriangle t.1
  let F := paraBandDefectIntegrand I ε K N L i l t
  let G := paraBandDefectIntegrand I δ K N L i l t
  have hI₁ := para_admissible_larger_horizon I hI (min_le_left T₁ T₂)
  have hI₂ := para_admissible_larger_horizon I hI (min_le_right T₁ T₂)
  have hF : IntegrableOn F D := (h₁ I hI₁ m j k r i l t ht).1
  have hG : IntegrableOn G D := (h₁ I hI₁ m' j k r i l t ht).1
  change ‖(∫ z in D, F z) - ∫ z in D, G z‖ ≤ _
  rw [← integral_sub hF hG]
  change ‖∫ z in paraBandTriangle t.1, (F - G) z‖ ≤ _
  rw [(paraBandTriangle_integral_eq_both_orders _ _ (hF.sub hG)).1]
  have hE (p a : Point) : F (p, a) - G (p, a) =
      (paraBandCovarianceWeight I.ρ χ ε K N L t.1 a.1 p.1 -
        paraBandCovarianceWeight I.ρ χ δ K N L t.1 a.1 p.1) •
        paraBareCovarianceDefect I i l t a p := by
    dsimp only [F, G, paraBandDefectIntegrand]
    rw [sub_smul]
  simp only [Pi.sub_apply, hE]
  exact h₂ I hI₂ ε δ K N L (by dsimp [ε]; positivity) (by dsimp [δ]; positivity)
    (by dsimp [K]; positivity) (by dsimp [N]; positivity) (by dsimp [L]; positivity) i l t ht

private theorem para_rho_dyadic_eq_zero_above_cap {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) {m j : ℕ}
    (hj : m + 2 ≤ j) (u : ℝ) :
    rhoEps ρ (((2 : ℝ) ^ m)⁻¹) u * dyadicCutoffN χ ((2 : ℝ) ^ j) u = 0 := by
  let ε := ((2 : ℝ) ^ m)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hscale : (2 : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two hj
  have hfour : 4 ≤ ε * (2 : ℝ) ^ j := by
    rw [show (4 : ℝ) = ε * (2 : ℝ) ^ (m + 2) by
      dsimp only [ε]
      rw [pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (by norm_num)), one_mul]
      norm_num]
    exact mul_le_mul_of_nonneg_left hscale hε.le
  exact rhoEps_mul_chi_sq_eq_zero_of_sixteen_le_sq hρ hχ.2.2.1 hε
    ((show (16 : ℝ) = 4 ^ 2 by norm_num).le.trans
      (pow_le_pow_left₀ (by norm_num) hfour 2)) u

/-- Internal (#106). A regulated tensor band vanishes beyond the cap of either noise leg. -/
theorem paraBandDefectIntegral_eq_zero_above_cap (I : Inputs S χ Ω)
    (hρ : I.ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass)
    {m j k r : ℕ} (hcap : m + 2 ≤ k ∨ m + 2 ≤ r) (i l : Fin 2) (t : ℝ × Torus2) :
    paraBandDefectIntegral I (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) ((2 : ℝ) ^ k)
      ((2 : ℝ) ^ r) i l t = 0 := by
  unfold paraBandDefectIntegral
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z _
  dsimp only [paraBandDefectIntegrand]
  suffices paraBandCovarianceWeight I.ρ χ (((2 : ℝ) ^ m)⁻¹)
      ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) ((2 : ℝ) ^ r) t.1 z.2.1 z.1.1 = 0 by rw [this, zero_smul]
  unfold paraBandCovarianceWeight
  rcases hcap with h | h
  · have he := para_rho_dyadic_eq_zero_above_cap hρ hχ h (z.2.1 - z.1.1)
    calc
      _ = (dyadicCutoffN χ ((2 : ℝ) ^ j) (t.1 - z.2.1) *
          dyadicCutoffN χ ((2 : ℝ) ^ r) (t.1 - z.1.1) *
          rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t.1 - z.1.1)) *
        (rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (z.2.1 - z.1.1) *
          dyadicCutoffN χ ((2 : ℝ) ^ k) (z.2.1 - z.1.1)) := by ring
      _ = 0 := by rw [he, mul_zero]
  · have he := para_rho_dyadic_eq_zero_above_cap hρ hχ h (t.1 - z.1.1)
    calc
      _ = (dyadicCutoffN χ ((2 : ℝ) ^ j) (t.1 - z.2.1) *
          dyadicCutoffN χ ((2 : ℝ) ^ k) (z.2.1 - z.1.1) *
          rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (z.2.1 - z.1.1)) *
        (rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t.1 - z.1.1) *
          dyadicCutoffN χ ((2 : ℝ) ^ r) (t.1 - z.1.1)) := by ring
      _ = 0 := by rw [he, mul_zero]

end BandDifferences

section MeanReassembly

variable {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type uΩ} [MeasurableSpace Ω]

private theorem para_tensor_expand (P : Y₂) :
    let e := stdOrthonormalBasis ℝ Y
    (∑ a : Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y),
      inner ℝ (e a.1 ⊗ₜ[ℝ] e a.2) P • (e a.1 ⊗ₜ[ℝ] e a.2)) = P := by
  intro e
  simpa only [OrthonormalBasis.tensorProduct_apply'] using (e.tensorProduct e).sum_repr' P

/-- Internal (#106). After exchanging the integrals, the Wiener mean splits
into the finite covariant remainders and explicit flat resonant bands. -/
theorem eventually_paraMeanDefect_eq_band_sum (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
        ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (I : Inputs S χ Ω),
          I.Admissible C₀ ϰ T₀ → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
          ∀ (m : ℕ) (i l : Fin 2) (t : ℝ × Torus2), t.1 ∈ Ioc 0 I.T →
            let ε := ((2 : ℝ) ^ m)⁻¹
            let R := paracontrolledResonantFinset I.T (thetaOf ϰ) (m + 1)
            let J := (Finset.range (m + 2)).filter (fun k => lowDyadicScale I.T ≤ (2 : ℝ) ^ k)
            paraMeanDefect I ϰ i l m t.1 t.2 =
              (∑ w ∈ R, ∑ k ∈ J, paraBandDefectIntegral I ε
                ((2 : ℝ) ^ w.1.1) ((2 : ℝ) ^ k) ((2 : ℝ) ^ w.1.2) i l t) +
              ((∑ w ∈ R, flatExplicitBandCovariance I.ρ χ ε ((2 : ℝ) ^ w.1.1)
                ((2 : ℝ) ^ w.1.2) t.1 t.2 i l) -
                (if i = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0)) •
                noiseCovarianceTensor 𝔤 V := by
  filter_upwards [eventually_integrable_and_paraMeanDefect_eq_covariance S hχ,
    eventually_paraTestedBandIntegral_eq.{uΩ} S hχ] with C₀ h₁ h₂
  filter_upwards [h₁, h₂] with ϰ h₁ h₂
  obtain ⟨T₀, hT₀, h₂⟩ := h₂
  refine ⟨T₀, hT₀, ?_⟩
  intro Ω _ I hI hκ hκ₁ hθ m i l t ht ε R J
  obtain ⟨x, hx⟩ := torusProj_surjective t.2
  let z : ℝ × Cell := (t.1, x)
  have hz : z.1 ∈ Ioc 0 I.T := ht
  let e := stdOrthonormalBasis ℝ Y
  let σ := noiseCovarianceTensor 𝔤 V
  have heq : (z.1, torusProj z.2) = t := Prod.ext rfl hx
  have hOld := (h₁ I hT₀.2 hκ hκ₁ hθ hI m i l z hz).2
  rw [show torusProj z.2 = t.2 from hx] at hOld
  rw [hOld]
  let D (w : ParacontrolledResonantPairs I.T (thetaOf ϰ)) (k : ℕ) :=
    paraBandDefectIntegral I ε ((2 : ℝ) ^ w.1.1) ((2 : ℝ) ^ k) ((2 : ℝ) ^ w.1.2) i l t
  let F (w : ParacontrolledResonantPairs I.T (thetaOf ϰ)) :=
    flatExplicitBandCovariance I.ρ χ ε ((2 : ℝ) ^ w.1.1) ((2 : ℝ) ^ w.1.2) t.1 t.2 i l
  let P (w : ParacontrolledResonantPairs I.T (thetaOf ϰ)) := (∑ k ∈ J, D w k) + F w • σ
  have hOne (w : ParacontrolledResonantPairs I.T (thetaOf ϰ)) :
      (∑ a : Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y),
        (∑ k ∈ J, ∫ b in Ioo 0 z.1 ×ˢ (univ : Set Torus2),
          paraCutoffMeanCovarianceEntry I m w.1.1 k w.1.2 i l z (e a.1) (e a.2) b) •
          (e a.1 ⊗ₜ[ℝ] e a.2)) = P w := by
    rw [← para_tensor_expand (P w)]
    refine Finset.sum_congr rfl fun a _ => congrArg (fun c : ℝ => c • (e a.1 ⊗ₜ[ℝ] e a.2)) ?_
    have hTerm (k : ℕ) := h₂ I hI m w.1.1 k w.1.2 i l z hz (e a.1) (e a.2)
    simp only [heq] at hTerm
    rw [Finset.sum_congr rfl (fun k _ => hTerm k), Finset.sum_add_distrib, ← Finset.sum_mul]
    have hFlat := paraFlatBand_sum_eq_explicit S hI.2.2.2.1 hχ hI.2.2.1.1
      (hI.2.2.1.2.trans hT₀.2) m
      (pow_pos (by norm_num : (0 : ℝ) < 2) w.1.1) (pow_pos (by norm_num : (0 : ℝ) < 2) w.1.2)
      i l t ⟨ht.1.le, ht.2⟩
    rw [hFlat]
    simp only [P, D, F, σ, inner_add_right, inner_sum]
    rw [real_inner_smul_right (e a.1 ⊗ₜ[ℝ] e a.2) (noiseCovarianceTensor 𝔤 V)
      (F w)]
  change (∑ w ∈ R, _) - _ = _
  rw [Finset.sum_congr rfl (fun w _ => hOne w)]
  simp only [P, F, D, σ, Finset.sum_add_distrib, ← Finset.sum_smul, sub_smul]
  abel

end MeanReassembly

private theorem para_flat_explicit_eq_zero_above_cap (S : YMHSetting n 𝔤 V) {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) {m r : ℕ} (hr : m + 2 ≤ r)
    {K : ℝ} (hK : 0 < K) (i l : Fin 2) (t : Point) (ht : t.1 ∈ Icc 0 1) :
    flatExplicitBandCovariance ρ χ (((2 : ℝ) ^ m)⁻¹) K ((2 : ℝ) ^ r) t.1 t.2 i l = 0 := by
  rw [← para_flat_noMiddle_eq_explicit S hρ hχ (by positivity) hK (by positivity) i l t ht]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z _
  dsimp only [paraFlatBandIntegrand]
  let w := t.1 - z.1.1
  let A := dyadicCutoffN χ K (t.1 - z.2.1) *
    rhoEps ρ (((2 : ℝ) ^ m)⁻¹) (z.2.1 - z.1.1) * paraBareFlatCovariance i l t z.2 z.1
  calc
    _ = A * (rhoEps ρ (((2 : ℝ) ^ m)⁻¹) w * dyadicCutoffN χ ((2 : ℝ) ^ r) w) := by
      dsimp only [A, w]
      ring
    _ = 0 := by rw [para_rho_dyadic_eq_zero_above_cap hρ hχ hr, mul_zero]

/-- Internal (#106). The explicit resonant covariance is the capped flat sum from the mean. -/
theorem paraFlatResonant_eq_capped_sum (S : YMHSetting n 𝔤 V) {ρ χ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) {T θ : ℝ} {n₀ : ℕ}
    (hlo : lowDyadicScale T = (2 : ℝ) ^ n₀) (hθ : θ ≤ 1 / 2)
    (m : ℕ) (i l : Fin 2) (t : ℝ × Torus2) (ht : t.1 ∈ Icc 0 1) :
    let ε := ((2 : ℝ) ^ m)⁻¹
    flatExplicitResonantCovariance ρ χ θ ε n₀ t.1 t.2 i l =
      ∑ w ∈ paracontrolledResonantFinset T θ (m + 1),
        flatExplicitBandCovariance ρ χ ε ((2 : ℝ) ^ w.1.1) ((2 : ℝ) ^ w.1.2) t.1 t.2 i l := by
  classical
  intro ε
  have hs : {w : ℕ × ℕ | lowDyadicScale T ≤ (2 : ℝ) ^ w.1 ∧
      lowDyadicScale T ≤ (2 : ℝ) ^ w.2 ∧
      ¬ (2 : ℝ) ^ w.1 ≤ ((2 : ℝ) ^ w.2) ^ (1 - θ) ∧
      ¬ (2 : ℝ) ^ w.2 ≤ ((2 : ℝ) ^ w.1) ^ (1 - θ)} = resonantBandIndex θ n₀ := by
    ext w
    rw [mem_resonantBandIndex_iff]
    simp only [Set.mem_ofPred_eq, hlo, pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
  unfold flatExplicitResonantCovariance
  rw [← tsum_subtype, ← hs]
  refine tsum_eq_sum fun w hw => ?_
  have hcap : m + 2 ≤ w.1.2 := by
    by_contra! h
    have hb : w.1.2 ≤ m + 1 := by omega
    have ha := (paracontrolled_resonant_cap hθ w).1 hb
    exact hw (by simp [paracontrolledResonantFinset, Nat.lt_succ_of_le ha, Nat.lt_succ_of_le hb])
  exact para_flat_explicit_eq_zero_above_cap S hρ hχ hcap (by positivity) i l t ht

section CovariantSummation

variable {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type uΩ} [MeasurableSpace Ω]

/-- Internal (#106). Middle lag bands at or above the low scale and within the cutoff cap. -/
@[expose] noncomputable def para_middleFinset (T : ℝ) (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 2)).filter (fun k => lowDyadicScale T ≤ (2 : ℝ) ^ k)

/-- Internal (#106). The finite covariant band remainder at a dyadic cutoff. -/
@[expose] noncomputable def paraCovariantBandSum (I : Inputs S χ Ω)
    (ϰ : ℝ) (m : ℕ) (i l : Fin 2) (t : ℝ × Torus2) : Y₂ :=
  ∑ w ∈ paracontrolledResonantFinset I.T (thetaOf ϰ) (m + 1), ∑ k ∈ para_middleFinset I.T m,
    paraBandDefectIntegral I (((2 : ℝ) ^ m)⁻¹)
      ((2 : ℝ) ^ w.1.1) ((2 : ℝ) ^ k) ((2 : ℝ) ^ w.1.2) i l t

private theorem para_mem_resonantFinset {T θ : ℝ} {m : ℕ}
    (hθ : θ ≤ 1 / 2) (w : ParacontrolledResonantPairs T θ) :
    w ∈ paracontrolledResonantFinset T θ (m + 1) ↔ w.1.2 ≤ m + 1 := by
  have h := (paracontrolled_resonant_cap hθ w (J := m + 1)).1
  simp only [paracontrolledResonantFinset, Finset.mem_preimage, Finset.mem_product,
    Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨And.right, fun h₂ => ⟨h h₂, h₂⟩⟩

private theorem paraCovariantBandSum_extend (I : Inputs S χ Ω) (hρ : I.ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {ϰ : ℝ} (hθ : thetaOf ϰ ≤ 1 / 2) {m M : ℕ} (hm : m ≤ M)
    (i l : Fin 2) (t : Point) :
    paraCovariantBandSum I ϰ m i l t =
      ∑ w ∈ paracontrolledResonantFinset I.T (thetaOf ϰ) (M + 1), ∑ k ∈ para_middleFinset I.T M,
        paraBandDefectIntegral I (((2 : ℝ) ^ m)⁻¹)
          ((2 : ℝ) ^ w.1.1) ((2 : ℝ) ^ k) ((2 : ℝ) ^ w.1.2) i l t := by
  have hJ : para_middleFinset I.T m ⊆ para_middleFinset I.T M := by
    intro k hk
    simp only [para_middleFinset, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, hk.2⟩
  unfold paraCovariantBandSum
  calc
    _ = ∑ w ∈ paracontrolledResonantFinset I.T (thetaOf ϰ) (m + 1),
        ∑ k ∈ para_middleFinset I.T M,
          paraBandDefectIntegral I (((2 : ℝ) ^ m)⁻¹)
            ((2 : ℝ) ^ w.1.1) ((2 : ℝ) ^ k) ((2 : ℝ) ^ w.1.2) i l t := by
      refine Finset.sum_congr rfl fun w _ => Finset.sum_subset hJ fun k hk hkm => ?_
      simp only [para_middleFinset, Finset.mem_filter, Finset.mem_range] at hk hkm
      exact paraBandDefectIntegral_eq_zero_above_cap I hρ hχ
        (Or.inl (le_of_not_gt fun h => hkm ⟨h, hk.2⟩)) i l t
    _ = _ := by
      refine Finset.sum_subset (fun w hw => (para_mem_resonantFinset hθ w).2
        (by have hw' := (para_mem_resonantFinset hθ w).1 hw; omega)) ?_
      intro w _ hw
      have hcap : m + 2 ≤ w.1.2 := by
        have h := mt (para_mem_resonantFinset hθ w).2 hw
        omega
      exact Finset.sum_eq_zero fun k _ =>
        paraBandDefectIntegral_eq_zero_above_cap I hρ hχ (Or.inr hcap) i l t

private theorem para_sumHighScale_le_tsum {T θ η : ℝ} (hη : 0 < η)
    (R : Finset (ParacontrolledResonantPairs T θ)) (J : Finset ℕ) :
    let f := fun p : ℕ × ℕ × ℕ =>
      (max ((2 : ℝ) ^ p.1) (max ((2 : ℝ) ^ p.2.1) ((2 : ℝ) ^ p.2.2))) ^ (-η)
    (∑ w ∈ R, ∑ k ∈ J, f (w.1.1, k, w.1.2)) ≤ ∑' p, f p := by
  classical
  intro f
  let e : (ParacontrolledResonantPairs T θ × ℕ) ↪ ℕ × ℕ × ℕ :=
    ⟨fun w => (w.1.1.1, w.2, w.1.1.2), fun x y h => by
      apply Prod.ext
      · apply Subtype.ext
        exact Prod.ext (congrArg (fun p : ℕ × ℕ × ℕ => p.1) h)
          (congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h)
      · exact congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h⟩
  have h := (summable_paraBandHighestScale_rpow hη).sum_le_tsum ((R ×ˢ J).map e)
    (fun p _ => by positivity)
  rw [Finset.sum_map, Finset.sum_product] at h
  exact h

private theorem para_eventually_smallParameters :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), 0 < kappaOf ϰ ∧ kappaOf ϰ ≤ 1 / 8 ∧ thetaOf ϰ ≤ 1 / 2 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < (1 / 8))] with ϰ hϰ
  have h₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  exact ⟨pow_pos hϰ.1 _, (pow_le_of_le_one hϰ.1.le h₁ (by decide : (64 : ℕ) ≠ 0)).trans hϰ.2.le,
    (pow_le_of_le_one hϰ.1.le h₁ (by decide : (16 : ℕ) ≠ 0)).trans
      (hϰ.2.le.trans (by norm_num))⟩

/-- Internal (#106). Summation of the regulated covariance difference, scaled by time volume. -/
theorem paraCovariantBandSum_scaled_difference_le (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound.{uΩ} S χ (fun I ϰ C =>
      ∀ (m m' : ℕ) (i l : Fin 2) (t : ℝ × Torus2), t.1 ∈ Icc 0 I.T →
        let κ := kappaOf ϰ
        let ε := max (((2 : ℝ) ^ m)⁻¹) (((2 : ℝ) ^ m')⁻¹)
        I.T ^ (1 / (8 / κ)) *
          ‖paraCovariantBandSum I ϰ m i l t - paraCovariantBandSum I ϰ m' i l t‖ ≤
          C * I.T ^ (-3 * deltaLossOf ϰ) * ε ^ (κ / 8)) := by
  have h := paraBandDefectIntegral_difference_le.{uΩ} S hχ
  unfold UniformBound at h ⊢
  filter_upwards [h] with C₀ h
  filter_upwards [h, para_eventually_smallParameters] with ϰ h hϰ
  obtain ⟨T₀, hT₀, C, hC, hBands⟩ := h
  let κ := kappaOf ϰ
  let A := (128 : ℝ) ^ (((1 - 4 * κ) - (κ / 8 + κ / 16)) / 2)
  let f := fun p : ℕ × ℕ × ℕ =>
    (max ((2 : ℝ) ^ p.1) (max ((2 : ℝ) ^ p.2.1) ((2 : ℝ) ^ p.2.2))) ^ (-(κ / 16))
  let B := ∑' p, f p
  have hB : 0 ≤ B := tsum_nonneg (fun _ => by dsimp only [f]; positivity)
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨T₀, hT₀, C * A * (6 : ℝ) ^ (κ / 8) * (1 + B), by positivity, ?_⟩
  intro Ω _ I hI m m' i l t ht _ ε
  let M := max m m'
  let R := paracontrolledResonantFinset I.T (thetaOf ϰ) (M + 1)
  let J := para_middleFinset I.T M
  let Tpower := I.T ^ (1 / (8 / κ))
  let Lpower := I.T ^ (-3 * deltaLossOf ϰ)
  let Q := C * A * (6 : ℝ) ^ (κ / 8) * Lpower * ε ^ (κ / 8)
  have hT := hI.2.2.1.1
  have hT₁ := hI.2.2.1.2.trans hT₀.2
  have hTp : 0 ≤ Tpower := Real.rpow_nonneg hT.le _
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q, Lpower]; positivity
  let U (m : ℕ) (w : ParacontrolledResonantPairs I.T (thetaOf ϰ)) (k : ℕ) :=
    paraBandDefectIntegral I (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ w.1.1) ((2 : ℝ) ^ k)
      ((2 : ℝ) ^ w.1.2) i l t
  have hTerm (w : ParacontrolledResonantPairs I.T (thetaOf ϰ)) (k : ℕ) :
      Tpower * ‖U m w k - U m' w k‖ ≤ Q * f (w.1.1, k, w.1.2) := by
    let H := max ((2 : ℝ) ^ w.1.1) (max ((2 : ℝ) ^ k) ((2 : ℝ) ^ w.1.2))
    have hH : 0 < H := (pow_pos (by norm_num : (0 : ℝ) < 2) _).trans_le (le_max_left _ _)
    have hlo : lowDyadicScale I.T ≤ H := w.2.1.trans (le_max_left _ _)
    have hN : 0 < (2 : ℝ) ^ k := pow_pos (by norm_num) _
    have hN' : (2 : ℝ) ^ k ≤ H := (le_max_left _ _).trans (le_max_right _ _)
    have hh := paraBandDifference_timeVolume_le hT hT₁ hH hlo hN hN' hε hϰ.1 hϰ.2.1
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ C * Lpower by positivity)
    refine (mul_le_mul_of_nonneg_left (hBands I hI m m' w.1.1 k w.1.2 i l t ht) hTp).trans ?_
    convert hh' using 1
    · dsimp only [Tpower, Lpower, H, κ]
      ring
    · rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hε.le]
      dsimp only [Q, f, A, H, Tpower, Lpower]
      ring
  rw [paraCovariantBandSum_extend I hI.2.2.2.1 hχ hϰ.2.2 (le_max_left m m'),
    paraCovariantBandSum_extend I hI.2.2.2.1 hχ hϰ.2.2 (le_max_right m m')]
  change Tpower * ‖(∑ w ∈ R, ∑ k ∈ J, U m w k) - ∑ w ∈ R, ∑ k ∈ J, U m' w k‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ w ∈ R, ∑ k ∈ J, Tpower * ‖U m w k - U m' w k‖ := by
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)) hTp
    _ ≤ ∑ w ∈ R, ∑ k ∈ J, Q * f (w.1.1, k, w.1.2) :=
      Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun k _ => hTerm w k
    _ = Q * (∑ w ∈ R, ∑ k ∈ J, f (w.1.1, k, w.1.2)) := by simp only [Finset.mul_sum]
    _ ≤ Q * B := mul_le_mul_of_nonneg_left
      (para_sumHighScale_le_tsum (div_pos hϰ.1 (by norm_num)) R J) hQ
    _ ≤ Q * (1 + B) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hQ
    _ = _ := by dsimp only [Q, Lpower, κ]; ring

end CovariantSummation

private theorem paraCovariantBandSum_zero_cutoff {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}
    {Ω : Type uΩ} [MeasurableSpace Ω] (I : Inputs S χ Ω) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (i l : Fin 2) (t : Point) (ht : t.1 ≤ 1) :
    paraCovariantBandSum I ϰ 0 i l t = 0 := by
  unfold paraCovariantBandSum
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun k _ => ?_
  unfold paraBandDefectIntegral
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro p ⟨hp, hpa, hat⟩
  have h : rhoEps I.ρ (((2 : ℝ) ^ (0 : ℕ))⁻¹) (t.1 - p.1.1) = 0 := by
    apply rhoEps_eq_zero_of_mem_Icc_lag hρ (by norm_num)
    norm_num only [pow_zero, inv_one, one_pow]
    exact ⟨(sub_pos.mpr (hpa.trans hat)).le, (sub_le_self _ hp.le).trans ht⟩
  simp only [paraBandDefectIntegrand, paraBandCovarianceWeight, h, mul_zero, zero_smul]

private theorem para_eps_max (m n : ℕ) :
    max (((2 : ℝ) ^ m)⁻¹) (((2 : ℝ) ^ n)⁻¹) = (((2 : ℝ) ^ min m n)⁻¹) := by
  have h {a b : ℕ} (h : a ≤ b) : ((2 : ℝ) ^ b)⁻¹ ≤ ((2 : ℝ) ^ a)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two h)
  rcases le_total m n with hm | hn
  · rw [min_eq_left hm, max_eq_left (h hm)]
  · rw [min_eq_right hn, max_eq_right (h hn)]

/-- Internal (#106). The spatial essential supremum is a.e. strongly measurable in time. -/
theorem para_spatialNorm_aesm {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    {f : ℝ → Torus2 → E} (hf : AEStronglyMeasurable (Function.uncurry f)
      (μ.prod (volume : Measure Torus2))) :
    AEStronglyMeasurable (fun t => eLpNorm (f t) ⊤ volume) μ := by
  let F := hf.mk (Function.uncurry f)
  have hF := hf.stronglyMeasurable_mk
  have hm : Measurable (fun t => eLpNormEssSup (fun x : Torus2 => F (t, x)) volume) := by
    apply measurable_of_Ioi
    intro c
    let D := {z : Point | c < ‖F z‖ₑ}
    have hD : MeasurableSet D := measurableSet_lt measurable_const hF.enorm
    convert (measurable_measure_prodMk_left (ν := (volume : Measure Torus2)) hD)
      (measurableSet_singleton (0 : ℝ≥0∞)).compl using 1
    ext t
    change c < eLpNormEssSup (fun x : Torus2 => F (t, x)) volume ↔
      volume (Prod.mk t ⁻¹' D) ≠ 0
    rw [← not_le]
    apply not_congr
    constructor
    · intro h
      have hh := ae_iff.mp ((ae_le_eLpNormEssSup (f := fun x : Torus2 => F (t, x))).mono
        fun _ hx => not_lt_of_ge (hx.trans h))
      simpa only [D, preimage_ofPred_eq, not_not] using hh
    · intro h
      have hh : ∀ᵐ x ∂(volume : Measure Torus2), ¬ c < ‖F (t, x)‖ₑ := by
        rw [ae_iff]
        simpa only [D, preimage_ofPred_eq, not_not] using h
      exact eLpNormEssSup_le_of_ae_enorm_bound (hh.mono fun _ hx => le_of_not_gt hx)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with t h
  have ht : StronglyMeasurable (fun x : Torus2 => F (t, x)) :=
    hF.comp_measurable (measurable_const.prodMk measurable_id)
  exact ((eLpNorm_congr_ae h).trans (eLpNorm_exponent_top ht.aestronglyMeasurable)).symm

/-- Internal (#106). A scaled pointwise bound implies the corresponding mixed norm bound. -/
theorem para_mixed_le_scaled {E : Type*} [NormedAddCommGroup E]
    {T q M : ℝ} (hT : 0 < T) (hq : 0 < q) (hM : 0 ≤ M) (f : ℝ → Torus2 → E)
    (hm : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Icc 0 T)).prod (volume : Measure Torus2)))
    (hf : ∀ t ∈ Ioc 0 T, ∀ x, T ^ (1 / q) * ‖f t x‖ ≤ M) :
    eLpNorm (fun t => eLpNorm (f t) ⊤ volume) (ENNReal.ofReal q)
      (volume.restrict (Icc 0 T)) ≤ ENNReal.ofReal M := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  let g := fun t => eLpNorm (f t) ⊤ volume
  have hP : 0 < T ^ (1 / q) := Real.rpow_pos_of_pos hT _
  have hU : ∀ᵐ t ∂μ, t ∈ Ioc 0 T := by
    dsimp [μ]
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  have hb : ∀ᵐ t ∂μ, ‖g t‖ₑ ≤ ENNReal.ofReal (M / T ^ (1 / q)) := by
    filter_upwards [hU, Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with t ht h
    have hs : StronglyMeasurable (fun x : Torus2 => hm.mk (Function.uncurry f) (t, x)) :=
      hm.stronglyMeasurable_mk.comp_measurable (measurable_const.prodMk measurable_id)
    have he : f t =ᵐ[(volume : Measure Torus2)] fun x => hm.mk (Function.uncurry f) (t, x) := h
    have hm' : AEStronglyMeasurable (f t) volume := hs.aestronglyMeasurable.congr he.symm
    change ‖eLpNorm (f t) ⊤ volume‖ₑ ≤ _
    rw [enorm_eq_self, eLpNorm_exponent_top hm']
    exact eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall fun x => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hP).2 (by simpa [mul_comm] using hf t ht x)))
  refine (eLpNorm_le_of_ae_enorm_bound (para_spatialNorm_aesm hm) hb).trans_eq ?_
  have hμ : μ univ = ENNReal.ofReal T := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
  rw [smul_eq_mul, hμ, ENNReal.toReal_ofReal hq.le, ← one_div,
    ENNReal.ofReal_rpow_of_nonneg hT.le (by positivity),
    ← ENNReal.ofReal_mul (div_nonneg hM hP.le), div_mul_cancel₀ _ hP.ne']

/-- Internal (#106). The mixed norm obeys the triangle inequality on jointly measurable fields. -/
theorem para_mixed_add_le {E : Type*} [NormedAddCommGroup E]
    {T q : ℝ} (hq : 1 ≤ q) {f g : ℝ → Torus2 → E}
    (hf : AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (Icc 0 T)).prod volume))
    (hg : AEStronglyMeasurable (Function.uncurry g) ((volume.restrict (Icc 0 T)).prod volume)) :
    let N (u : ℝ → Torus2 → E) := eLpNorm (fun t => eLpNorm (u t) ⊤ volume)
      (ENNReal.ofReal q) (volume.restrict (Icc 0 T))
    N (f + g) ≤ N f + N g := by
  intro N
  have hq' : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hfg : AEStronglyMeasurable (Function.uncurry (f + g))
      ((volume.restrict (Icc 0 T)).prod (volume : Measure Torus2)) := hf.add hg
  refine (eLpNorm_mono_enorm (para_spatialNorm_aesm hfg) (g :=
    (fun t => eLpNorm (f t) ⊤ volume) + (fun t => eLpNorm (g t) ⊤ volume)) ?_).trans
    (eLpNorm_add_le hq')
  intro t
  simp only [enorm_eq_self, Pi.add_apply]
  exact eLpNorm_add_le le_top

/-- Internal (#106). Mixed-norm control of the covariant remainder after flat subtraction. -/
@[expose] noncomputable def RemainingCovariantRate
    (S : YMHSetting n 𝔤 V) (χ : ℝ → ℝ) : Prop :=
  UniformBound.{uΩ} S χ (fun I ϰ C =>
    ∀ i l : Fin 2, ∀ n₀ : ℕ, lowDyadicScale I.T = (2 : ℝ) ^ n₀ →
      let R := fun m t x =>
        let ε := ((2 : ℝ) ^ m)⁻¹
        paraMeanDefect I ϰ i l m t x -
          (flatExplicitResonantCovariance I.ρ χ (thetaOf ϰ) ε n₀ t x i l -
            (if i = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0)) •
              noiseCovarianceTensor 𝔤 V
      MixedNormControl I.T (8 / kappaOf ϰ) R
        (C * I.T ^ (-3 * deltaLossOf ϰ)) (C * I.T ^ (-3 * deltaLossOf ϰ)) (kappaOf ϰ / 8))

private theorem para_eventually_kappa_le_theta :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), kappaOf ϰ ≤ thetaOf ϰ := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ϰ h
  exact pow_le_pow_of_le_one h.1.le h.2.le (by decide : (16 : ℕ) ≤ 64)

/-- Internal (#106). The covariant remainder has the mixed norm cutoff rate of the plan. -/
theorem remainingCovariantRate (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) : RemainingCovariantRate.{uΩ} S χ := by
  have h := paraCovariantBandSum_scaled_difference_le.{uΩ} S hχ
  unfold UniformBound at h
  unfold RemainingCovariantRate UniformBound
  filter_upwards [h, eventually_paraMeanDefect_eq_band_sum.{uΩ} S hχ,
    eventually_aestronglyMeasurable_paraMeanDefect S hχ] with C₀ h hId hMeas
  filter_upwards [h, hId, hMeas, para_eventually_smallParameters,
    para_eventually_kappa_le_theta] with ϰ h hId hMeas hp hκθ
  obtain ⟨T₁, hT₁, C, hC, hRate⟩ := h
  obtain ⟨T₂, hT₂, hId⟩ := hId
  let κ := kappaOf ϰ
  let q := 8 / κ
  let ν := κ / 16
  have hq : 1 < q := (lt_div_iff₀ hp.1).2 (by linarith [hp.2.1])
  have hθ : 0 < thetaOf ϰ := hp.1.trans_le hκθ
  have hκ₁ : κ < 1 := hp.2.1.trans_lt (by norm_num)
  have hν : 0 < ν := div_pos hp.1 (by norm_num)
  have hνq : ν < 1 / q := by dsimp only [q, ν]; rw [one_div, inv_div]; linarith [hp.1]
  obtain ⟨_, _, b, hb, hFlat⟩ := exists_uniform_flatParaMeanDefect_rate (F := Y₂) hχ hθ
    (hp.2.2.trans_lt (by norm_num)) hq hν hνq (by dsimp [ν]; linarith [hp.1])
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, C, hC, ?_⟩
  intro Ω _ I hI i l n₀ hlo R
  have hI₁ := para_admissible_larger_horizon I hI (min_le_left T₁ T₂)
  have hI₂ := para_admissible_larger_horizon I hI (min_le_right T₁ T₂)
  have hT := hI.2.2.1.1
  have hT₀ := hI₁.2.2.1.2.trans hT₁.2
  have hT' : I.T ≤ 1 := hT₀.trans (by norm_num)
  let μ := (volume : Measure ℝ).restrict (Icc 0 I.T)
  let σ := noiseCovarianceTensor 𝔤 V
  let L := C * I.T ^ (-3 * deltaLossOf ϰ)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hEq (m : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
      R m t x = paraCovariantBandSum I ϰ m i l (t, x) := by
    have h := hId I hI₂ hp.1 hκ₁ hp.2.2 m i l (t, x) ht
    dsimp only [R]
    rw [h, paraFlatResonant_eq_capped_sum S hI.2.2.2.1 hχ hlo hp.2.2 m i l (t, x)
      ⟨ht.1.le, ht.2.trans hT'⟩]
    exact add_sub_cancel_right _ _
  have hM (m : ℕ) : AEStronglyMeasurable (Function.uncurry (R m)) (μ.prod volume) := by
    have hMean := hMeas I hT₁.2 hp.1 hκ₁ hp.2.2 hI₁ m i l
    have hF := (hFlat hT hT₀ hlo hI.2.2.2.1 m i l σ).1
    have hb' : AEStronglyMeasurable b μ :=
      hb.aestronglyMeasurable.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)
    let c := if i = l then (4 : ℝ)⁻¹ else 0
    have hLog : AEStronglyMeasurable Real.log μ := Real.measurable_log.aestronglyMeasurable
    have hB : AEStronglyMeasurable (fun t => (c * (b t + (8 * Real.pi)⁻¹ * Real.log t)) • σ) μ :=
      ((hb'.add (hLog.const_mul (8 * Real.pi)⁻¹)).const_mul c).smul
        (aestronglyMeasurable_const (b := σ))
    refine (hMean.sub (hF.add hB.comp_fst)).congr (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, R, c, Pi.sub_apply, Pi.add_apply]
    rw [← add_smul]
    congr 2
    split_ifs <;> ring
  refine ⟨hM, iSup_le fun m => ?_, fun m n => ?_⟩
  · refine para_mixed_le_scaled hT (zero_lt_one.trans hq) hL _ (hM m) fun t ht x => ?_
    have h := hRate I hI₁ m 0 i l (t, x) ⟨ht.1.le, ht.2⟩
    rw [paraCovariantBandSum_zero_cutoff I hI.2.2.2.1 ϰ i l (t, x)
      (ht.2.trans hT'), sub_zero] at h
    have hm : ((2 : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    simp only [pow_zero, inv_one, max_eq_right hm, Real.one_rpow, mul_one] at h
    rw [hEq m t ht x]
    exact h
  · let b := (((2 : ℝ) ^ min m n)⁻¹) ^ (κ / 8)
    refine para_mixed_le_scaled hT (zero_lt_one.trans hq) (mul_nonneg hL (by positivity)) _
      ((hM m).sub (hM n))
      fun t ht x => ?_
    rw [Pi.sub_apply, Pi.sub_apply, hEq m t ht x, hEq n t ht x]
    have h := hRate I hI₁ m n i l (t, x) ⟨ht.1.le, ht.2⟩
    simpa only [para_eps_max, L, b, q, κ] using h

private theorem para_limit_of_dyadic_pair_bound {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] (f : ℕ → E) {a B γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (hf : ∀ m n : ℕ, m ≤ n → a * ‖f m - f n‖ ≤ B * (((2 : ℝ) ^ m)⁻¹) ^ γ) :
    ∃ g : E, Tendsto f atTop (𝓝 g) ∧ ∀ m,
      a * ‖f m - g‖ ≤ B * (((2 : ℝ) ^ m)⁻¹) ^ γ := by
  let r : ℝ := (2 : ℝ) ^ (-γ)
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hγ)
  have he (m : ℕ) : (((2 : ℝ) ^ m)⁻¹) ^ γ = r ^ m := by
    dsimp only [r]
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hC : CauchySeq f := by
    apply cauchySeq_of_dist_le_of_summable (fun m => (B / a) * r ^ m)
    · intro m
      rw [dist_eq_norm, ← mul_div_right_comm, le_div_iff₀ ha, mul_comm, ← he]
      exact hf m (m + 1) (Nat.le_succ _)
    · exact (summable_geometric_of_lt_one hr hr₁).mul_left _
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨g, hg, fun m => ?_⟩
  have h : Tendsto (fun n => a * ‖f m - f n‖) atTop (𝓝 (a * ‖f m - g‖)) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.sub hg).norm :
      Tendsto (fun n => ‖f m - f n‖) atTop (𝓝 ‖f m - g‖))
  exact le_of_tendsto h ((eventually_ge_atTop m).mono fun n hn => hf m n hn)

/-- Internal (#106). The covariant sums converge pointwise with their time-scaled cutoff rate. -/
theorem paraCovariantBandSum_exists_limit (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound.{uΩ} S χ (fun I ϰ C =>
      ∀ i l : Fin 2, ∀ t : ℝ × Torus2, t.1 ∈ Icc 0 I.T →
        let κ := kappaOf ϰ
        ∃ g : Y₂, Tendsto (fun m => paraCovariantBandSum I ϰ m i l t) atTop (𝓝 g) ∧
          ∀ m, I.T ^ (1 / (8 / κ)) * ‖paraCovariantBandSum I ϰ m i l t - g‖ ≤
            C * I.T ^ (-3 * deltaLossOf ϰ) * (((2 : ℝ) ^ m)⁻¹) ^ (κ / 8)) := by
  have h := paraCovariantBandSum_scaled_difference_le.{uΩ} S hχ
  unfold UniformBound at h ⊢
  filter_upwards [h] with C₀ h
  filter_upwards [h, para_eventually_smallParameters] with ϰ h hκ
  obtain ⟨T₀, hT₀, C, hC, h⟩ := h
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI i l t ht κ
  refine para_limit_of_dyadic_pair_bound _ (Real.rpow_pos_of_pos hI.2.2.1.1 _) (by
    exact div_pos hκ.1 (by norm_num)) fun m n hmn => ?_
  simpa only [para_eps_max, min_eq_left hmn] using h I hI m n i l t ht

end YangMillsGlobal.Proofs.CutoffEnhancement

end
