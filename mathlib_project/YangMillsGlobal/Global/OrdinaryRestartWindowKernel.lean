/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryRestartWindowNoise
public import YangMillsGlobal.Stochastic.CylindricalKernelCovariantRowBounds

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import YangMillsGlobal.Stochastic.CylindricalPathIntegral
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator

/-! # Obtaining the restart window's Fourier coefficients from a kernel family -/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace YangMillsGlobal

section KernelMeasurability

variable {H Y : Type*} [MeasurableSpace H] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace (Y →L[ℝ] Y)] [BorelSpace (Y →L[ℝ] Y)]

private theorem measurable_pairKernelEntry_apply
    {K : H → Torus2 → Y →L[ℝ] Y} (hK : Measurable fun z : H × Torus2 => K z.1 z.2)
    (hSmooth : ∀ h, ContDiff ℝ (⊤ : ℕ∞) (K h ∘ torusProj))
    (i j : Fin (Module.finrank ℝ Y)) :
    Measurable fun z : H × Torus2 => (pairKernelEntry K i j z.1 : Torus2 → ℝ) z.2 := by
  let e := stdOrthonormalBasis ℝ Y
  have hEntry : Continuous (fun A : Y →L[ℝ] Y => inner ℝ (e j) (A (e i))) :=
    continuous_const.inner (ContinuousLinearMap.apply ℝ Y (e i)).continuous
  convert hEntry.measurable.comp hK using 1
  ext z
  have hm : (fun y => inner ℝ ((stdOrthonormalBasis ℝ Y) j)
      (K z.1 y ((stdOrthonormalBasis ℝ Y) i))) ∈ testFunctions :=
    (pairKernelMatrixTest (K z.1) (hSmooth z.1) i j).2
  simp only [pairKernelEntry, dite_eq_left hm, Function.comp_apply]
  rfl

/-- Joint measurability and smooth spatial slices imply the required Fourier
coefficient measurability for the kernel and its time derivative. -/
theorem measurable_restartWindowNoise_of_jointly_measurable
    [MeasurableSpace Y] [BorelSpace Y]
    {K : H → ℝ → Torus2 → Y →L[ℝ] Y} {d : H → ℝ≥0} (hd : Measurable d) (r : ℝ≥0)
    (hK : Measurable fun z : (H × ℝ) × Torus2 => K z.1.1 z.1.2 z.2)
    (hK' : Measurable fun z : (H × ℝ) × Torus2 => restartWindowKernelDeriv K z.1 z.2)
    (hSmooth : ∀ h s, ContDiff ℝ (⊤ : ℕ∞) (K h s ∘ torusProj))
    (hSmooth' : ∀ z, ContDiff ℝ (⊤ : ℕ∞) (restartWindowKernelDeriv K z ∘ torusProj)) :
    Measurable (restartWindowNoise K d r) :=
  measurable_restartWindowNoise hd r
    (fun i j k => measurable_testCosCoeff_of_measurable
      (measurable_pairKernelEntry_apply (K := fun z : H × ℝ => K z.1 z.2)
        hK (fun z => hSmooth z.1 z.2) i j) k)
    (fun i j k => measurable_testSinCoeff_of_measurable
      (measurable_pairKernelEntry_apply (K := fun z : H × ℝ => K z.1 z.2)
        hK (fun z => hSmooth z.1 z.2) i j) k)
    (fun i j k => measurable_testCosCoeff_of_measurable
      (measurable_pairKernelEntry_apply hK' hSmooth' i j) k)
    (fun i j k => measurable_testSinCoeff_of_measurable
      (measurable_pairKernelEntry_apply hK' hSmooth' i j) k)

/-- A time derivative of a jointly measurable family is jointly measurable
when the time sections are differentiable. The forward difference quotients
use the input and spatial point unchanged. -/
theorem measurable_restartWindowKernelDeriv
    {K : H → ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : Measurable fun z : (H × ℝ) × Torus2 => K z.1.1 z.1.2 z.2)
    (hDiff : ∀ (h : H) (s : ℝ) (y : Torus2), DifferentiableAt ℝ (fun u => K h u y) s) :
    Measurable fun z : (H × ℝ) × Torus2 => restartWindowKernelDeriv K z.1 z.2 := by
  let step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hStep : Tendsto step atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => mem_Ioi.mpr (by dsimp only [step]; positivity)⟩
  let D (n : ℕ) (z : (H × ℝ) × Torus2) :=
    (step n)⁻¹ • (K z.1.1 (z.1.2 + step n) z.2 - K z.1.1 z.1.2 z.2)
  have hD (n : ℕ) : Measurable (D n) := by
    have hShift : Measurable (fun z : (H × ℝ) × Torus2 => ((z.1.1, z.1.2 + step n), z.2)) :=
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).add measurable_const)).prodMk measurable_snd
    have hScalar : Measurable (fun _ : (H × ℝ) × Torus2 => (step n)⁻¹) := measurable_const
    exact hScalar.smul ((hK.comp hShift).sub hK)
  refine measurable_of_tendsto_metrizable hD (tendsto_pi_nhds.2 fun z => ?_)
  exact (hDiff z.1.1 z.1.2 z.2).hasDerivAt.tendsto_slope_zero_right.comp hStep

end KernelMeasurability

section RegularizedWindow

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A smooth extension in the source variables for the positive window
starting at `r`. The source cutoff is already one on that window. -/
@[expose] noncomputable def restartWindowRegularizedKernel
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (ρ : ℝ → ℝ)
    (ε r T : ℝ) (x : Torus2) (b : ℝ≥0) (s : ℝ) (y : Torus2) : Y →L[ℝ] Y :=
  if r / 8 < s ∧ s < (b : ℝ) ∧ (b : ℝ) ≤ T then
    ρ (4 * s / r) • regularizedCovariantHeatKernel K ρ ε (b : ℝ) x s y
  else 0

/-- On the entire closed positive window, the extension agrees with the
actual regulated kernel, including the vanishing terminal endpoint. -/
theorem eqOn_restartWindowRegularizedKernel
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) {ρ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) {ε r T : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (x : Torus2) {b : ℝ≥0} (hb : (b : ℝ) ≤ T) :
    EqOn (restartWindowRegularizedKernel K ρ ε r T x b)
      (regularizedCovariantHeatKernel K ρ ε (b : ℝ) x) (Icc r (b : ℝ)) := by
  intro s hs
  funext y
  by_cases hsb : s < (b : ℝ)
  · have hs₀ : r / 8 < s := by linarith [hs.1]
    have hρs : ρ (4 * s / r) = 1 := hρ.2.2.2.2.1 _
      ((le_div_iff₀ hr).2 (by linarith [hs.1]))
    have hgood : r / 8 < s ∧ s < (b : ℝ) ∧ (b : ℝ) ≤ T := ⟨hs₀, hsb, hb⟩
    simp only [restartWindowRegularizedKernel, ite_eq_left hgood, hρs, one_smul]
  · have he : s = (b : ℝ) := hs.2.antisymm (le_of_not_gt hsb)
    subst s
    simp only [restartWindowRegularizedKernel, lt_irrefl, false_and, and_false, ite_false,
      regularizedCovariantHeatKernel, sub_self, deriv_rhoEps_eq_zero_of_mem_Icc hρ hε
        (show (0 : ℝ) ∈ Icc 0 (ε ^ 2) from ⟨le_rfl, sq_nonneg _⟩), zero_smul]

variable [FiniteDimensional ℝ Y]

/-- The extension computes the same positive-window path integral as the
actual kernel for every input path. -/
theorem noisePathIntegral_restartWindowRegularizedKernel
    (w : ℝ → TestDual Y) (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) {ρ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) {ε r T : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (x : Torus2) {b : ℝ≥0} (hrb : r ≤ (b : ℝ)) (hb : (b : ℝ) ≤ T) :
    noisePathIntegral w (restartWindowRegularizedKernel K ρ ε r T x b) r (b : ℝ) =
      noisePathIntegral w (regularizedCovariantHeatKernel K ρ ε (b : ℝ) x) r (b : ℝ) := by
  let U := restartWindowRegularizedKernel K ρ ε r T x b
  let V := regularizedCovariantHeatKernel K ρ ε (b : ℝ) x
  have h := eqOn_restartWindowRegularizedKernel K hρ hε hr x hb
  have hDeriv (s : ℝ) (hs : s ∈ Ioo r (b : ℝ)) :
      (fun y => deriv (fun u => U u y) s) = fun y => deriv (fun u => V u y) s := by
    funext y
    have hn : ∀ᶠ u in 𝓝 s, u ∈ Ioo r (b : ℝ) := isOpen_Ioo.mem_nhds hs
    have hNear : (fun u => U u y) =ᶠ[𝓝 s] fun u => V u y :=
      hn.mono fun u hu => congrFun (h ⟨hu.1.le, hu.2.le⟩) y
    exact hNear.deriv_eq
  change noisePathIntegral w U r (b : ℝ) = noisePathIntegral w V r (b : ℝ)
  unfold noisePathIntegral
  rw [show U r = V r from h ⟨le_rfl, hrb⟩, show U b = V b from h ⟨hrb, le_rfl⟩]
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le hrb fun s hs =>
    congrArg (pairKernel (w s)) (hDeriv s hs)

/-- For any fixed terminal parameter, the source-time and space lift of
the extended kernel is smooth across both cutoff boundaries. -/
theorem contDiff_restartWindowRegularizedKernel_lift
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (x : Torus2) (b : ℝ≥0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      restartWindowRegularizedKernel K ρ ε r T x b z.1 (torusProj z.2)) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  apply contDiff_iff_contDiffAt.2
  intro p
  by_cases hb : (b : ℝ) ≤ T
  swap
  · refine (contDiffAt_const (c := (0 : Y →L[ℝ] Y))).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun z => by simp [restartWindowRegularizedKernel, hb]
  by_cases hlo : r / 8 < p.1
  swap
  · have hp : p.1 < r / 4 := by linarith [le_of_not_gt hlo]
    have ho : IsOpen {z : ℝ × (Fin 2 → ℝ) | z.1 < r / 4} :=
      isOpen_lt continuous_fst continuous_const
    have hnear : ∀ᶠ z : ℝ × (Fin 2 → ℝ) in 𝓝 p, z.1 < r / 4 := ho.mem_nhds hp
    refine (contDiffAt_const (c := (0 : Y →L[ℝ] Y))).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with z hz
    unfold restartWindowRegularizedKernel
    split_ifs with h
    · have hz₀ : 0 ≤ 4 * z.1 / r := div_nonneg (by linarith [h.1]) hr.le
      rw [hρ.2.2.1 _ ⟨hz₀, (div_le_one₀ hr).2 (by linarith)⟩, zero_smul]
    · rfl
  by_cases hhi : p.1 < (b : ℝ)
  swap
  · have hp : (b : ℝ) - ε ^ 2 < p.1 := by linarith [le_of_not_gt hhi, sq_pos_of_pos hε]
    have ho : IsOpen {z : ℝ × (Fin 2 → ℝ) | (b : ℝ) - ε ^ 2 < z.1} :=
      isOpen_lt continuous_const continuous_fst
    have hnear : ∀ᶠ z : ℝ × (Fin 2 → ℝ) in 𝓝 p, (b : ℝ) - ε ^ 2 < z.1 := ho.mem_nhds hp
    refine (contDiffAt_const (c := (0 : Y →L[ℝ] Y))).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with z hz
    unfold restartWindowRegularizedKernel
    split_ifs with h
    · rw [regularizedCovariantHeatKernel, deriv_rhoEps_eq_zero_of_mem_Icc hρ hε
        ⟨sub_nonneg.mpr h.2.1.le, by linarith⟩, zero_smul, smul_zero]
    · rfl
  have hSmooth := (contDiffOn_regularizedCovariantHeatKernel_source hK hρ ε hb ξ).contDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, hhi⟩, mem_univ _⟩)
  have hFactor : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => ρ (4 * z.1 / r)) :=
    hρ.1.comp ((contDiff_const.mul contDiff_fst).div_const r)
  apply (hFactor.contDiffAt.smul hSmooth).congr_of_eventuallyEq
  have hnear : ∀ᶠ z : ℝ × (Fin 2 → ℝ) in 𝓝 p, r / 8 < z.1 ∧ z.1 < (b : ℝ) :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).mem_nhds ⟨hlo, hhi⟩
  exact hnear.mono fun z hz => by
    have hgood : r / 8 < z.1 ∧ z.1 < (b : ℝ) ∧ (b : ℝ) ≤ T := ⟨hz.1, hz.2, hb⟩
    simp only [restartWindowRegularizedKernel, ite_eq_left hgood]
    rfl

/-- The extended kernel is jointly measurable in terminal duration, source
time and source position. Only positive gaps are used in the fundamental
solution, even when the terminal duration is the closed endpoint. -/
theorem measurable_restartWindowRegularizedKernel
    [MeasurableSpace (Y →L[ℝ] Y)] [BorelSpace (Y →L[ℝ] Y)]
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε : ℝ) {r : ℝ} (hr : 0 < r) (x : Torus2) :
    Measurable (fun z : (ℝ≥0 × ℝ) × Torus2 =>
      restartWindowRegularizedKernel K ρ ε r T x z.1.1 z.1.2 z.2) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  classical
  let S : Set (ℝ≥0 × ℝ) := {p | r / 8 < p.2 ∧ p.2 < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ T}
  let D : Set ((ℝ≥0 × ℝ) × Torus2) := Prod.fst ⁻¹' S
  have hb : Continuous (fun p : ℝ≥0 × ℝ => (p.1 : ℝ)) := NNReal.continuous_coe.comp continuous_fst
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd hb.measurable).inter
      (measurableSet_le hb.measurable measurable_const))
  have hRaw : Continuous (fun z : S × Torus2 => K z.1.1.2 z.2 (z.1.1.1 : ℝ) (torusProj ξ)) := by
    apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    let lift (z : S × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) :=
      (z.1.1.2, z.2, z.1.1.1, ξ)
    have hLift : Continuous lift :=
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_snd.prodMk ((hb.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          continuous_const))
    exact hK.1.continuousOn.comp_continuous hLift fun z =>
      ⟨(by positivity : 0 < r / 8).trans z.1.2.1, z.1.2.2.1, z.1.2.2.2⟩
  have hSmoothReg : ContDiff ℝ (⊤ : ℕ∞) (deriv (rhoEps ρ ε)) :=
    (contDiff_infty_iff_deriv.1 (hρ.1.comp (contDiff_const.mul contDiff_id))).2
  let F (z : (ℝ≥0 × ℝ) × Torus2) :=
    ρ (4 * z.1.2 / r) • regularizedCovariantHeatKernel K ρ ε (z.1.1 : ℝ)
      (torusProj ξ) z.1.2 z.2
  have hF : ContinuousOn F D := by
    rw [continuousOn_iff_continuous_domRestrict]
    let p (z : D) : S × Torus2 := (⟨z.1.1, z.2⟩, z.1.2)
    have hp : Continuous p := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
    have hs : Continuous (fun z : D => z.1.1.2) :=
      continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
    have ht : Continuous (fun z : D => (z.1.1.1 : ℝ)) :=
      hb.comp (continuous_fst.comp continuous_subtype_val)
    have hχ : Continuous (fun z : D => ρ (4 * z.1.1.2 / r)) :=
      hρ.1.continuous.comp (((continuous_const (y := (4 : ℝ))).mul hs).div_const r)
    have hReg := hSmoothReg.continuous.comp (ht.sub hs)
    exact hχ.smul (hReg.smul (hRaw.comp hp))
  have hMeas : Measurable (D.piecewise F (fun _ => 0)) :=
    hF.measurable_piecewise continuousOn_const (hS.preimage measurable_fst)
  convert hMeas using 1
  funext z
  by_cases hz : z ∈ D
  · have hz' : r / 8 < z.1.2 ∧ z.1.2 < (z.1.1 : ℝ) ∧ (z.1.1 : ℝ) ≤ T := hz
    simp only [Set.piecewise, ite_eq_left hz, restartWindowRegularizedKernel, ite_eq_left hz', F]
  · have hz' : ¬ (r / 8 < z.1.2 ∧ z.1.2 < (z.1.1 : ℝ) ∧ (z.1.1 : ℝ) ≤ T) := hz
    simp only [Set.piecewise, ite_eq_right hz, restartWindowRegularizedKernel, ite_eq_right hz']

/-- A jointly measurable positive-window noise integral from one deterministic
heat kernel, evaluated at a variable terminal duration. -/
theorem measurable_restartWindowNoise_regularizedKernel
    [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace (Y →L[ℝ] Y)] [BorelSpace (Y →L[ℝ] Y)]
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    {r : ℝ≥0} (hr : 0 < (r : ℝ)) (x : Torus2) :
    Measurable (restartWindowNoise (restartWindowRegularizedKernel K ρ ε r T x) id r) := by
  let J := restartWindowRegularizedKernel K ρ ε r T x
  let F (b : ℝ≥0) (p : ℝ × (Fin 2 → ℝ)) := J b p.1 (torusProj p.2)
  have hF (b : ℝ≥0) : ContDiff ℝ (⊤ : ℕ∞) (F b) :=
    contDiff_restartWindowRegularizedKernel_lift hK hρ hε hr x b
  have hJ : Measurable (fun z : (ℝ≥0 × ℝ) × Torus2 => J z.1.1 z.1.2 z.2) :=
    measurable_restartWindowRegularizedKernel hK hρ ε hr x
  have hDiff (b : ℝ≥0) (s : ℝ) (y : Torus2) : DifferentiableAt ℝ (fun u => J b u y) s := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact ((hF b).comp (contDiff_id.prodMk (contDiff_const (c := η)))).differentiable (by simp) s
  refine measurable_restartWindowNoise_of_jointly_measurable (K := J) measurable_id r hJ
    (measurable_restartWindowKernelDeriv hJ hDiff) ?_ ?_
  · intro b s
    exact (hF b).comp (contDiff_const.prodMk contDiff_id)
  · rintro ⟨b, s⟩
    have hPoint (η : Fin 2 → ℝ) :
        restartWindowKernelDeriv J (b, s) (torusProj η) = fderiv ℝ (F b) (s, η) (1, 0) := by
      have hLine : HasDerivAt (fun u => (u, η)) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s η)
      exact (((hF b).differentiable (by simp) (s, η)).hasFDerivAt.comp_hasDerivAt s hLine).deriv
    change ContDiff ℝ (⊤ : ℕ∞) (fun η => restartWindowKernelDeriv J (b, s) (torusProj η))
    simp_rw [hPoint]
    have hDeriv : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (F b)) := (hF b).fderiv_right (by simp)
    exact (hDeriv.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : MeasureTheory.Measure Ω}
  {W : Ω → ℝ → TestDual Y}

/-- On a fresh tested Wiener path, the measurable deterministic-kernel
window is the actual regulated path integral through the terminal duration. -/
theorem IsCylindricalWiener.restartWindowNoise_regularizedKernel_testedWienerPath
    (hW : IsCylindricalWiener 𝓕 P W) (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε T : ℝ} (hε : 0 < ε)
    {r b : ℝ≥0} (hr : 0 < (r : ℝ)) (hrb : r ≤ b) (hb : (b : ℝ) ≤ T)
    (x : Torus2) (sample : Ω) :
    restartWindowNoise (restartWindowRegularizedKernel K ρ ε r T x) id r
        (b, testedWienerPath W sample) =
      noisePathIntegral (W sample) (regularizedCovariantHeatKernel K ρ ε b x) r b :=
  (hW.restartWindowNoise_testedWienerPath (restartWindowRegularizedKernel K ρ ε r T x)
    id r b sample).trans
    (noisePathIntegral_restartWindowRegularizedKernel (W sample) K hρ hε hr x hrb hb)

/-- The same measurable kernel evaluates to the actual regulated path
integral on the shifted Wiener path. -/
theorem IsCylindricalWiener.restartWindowNoise_regularizedKernel_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) (σ : Ω → WithTop ℝ≥0)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε T : ℝ} (hε : 0 < ε)
    {r b : ℝ≥0} (hr : 0 < (r : ℝ)) (hrb : r ≤ b) (hb : (b : ℝ) ≤ T)
    (x : Torus2) (sample : Ω) :
    restartWindowNoise (restartWindowRegularizedKernel K ρ ε r T x) id r
        (b, testedWienerPath (shiftNoise W σ) sample) =
      noisePathIntegral (shiftNoise W σ sample) (regularizedCovariantHeatKernel K ρ ε b x) r b :=
  (hW.restartWindowNoise_shiftNoise σ (restartWindowRegularizedKernel K ρ ε r T x)
    id r b sample).trans
    (noisePathIntegral_restartWindowRegularizedKernel (shiftNoise W σ sample) K hρ hε hr x hrb hb)

end RegularizedWindow

end YangMillsGlobal

end
