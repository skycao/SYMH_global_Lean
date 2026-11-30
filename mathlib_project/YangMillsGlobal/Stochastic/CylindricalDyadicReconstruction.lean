/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalProfileIndependence
public import YangMillsGlobal.Stochastic.CylindricalScalarTimeIntegral

import Mathlib.Analysis.Calculus.Deriv.Add
import YangMillsGlobal.Stochastic.CylindricalPathIntegral
import YangMillsGlobal.Stochastic.CylindricalSmoothKernel

/-!
# Reconstruction of the regulated linear stochastic integral

The time partition of unity reconstructs the regulated kernel from the
finitely many active dyadic bands. On positive lower tails, this
reconstruction commutes with the frozen pathwise integral.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem dyadic_band_below_cutoff {k j : ℕ} (h : k + 2 ≤ j) :
    16 * (((2 : ℝ) ^ j) ^ 2)⁻¹ ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := by
  have hp := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) h
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ (1 / 2 : ℝ) ^ j) hp 2
  rw [← inv_pow ((2 : ℝ) ^ j) 2, ← inv_pow (2 : ℝ) j]
  norm_num
  rw [pow_add (1 / 2 : ℝ) k 2] at hq
  norm_num at hq
  nlinarith only [hq]

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The finite band sum reconstructs the actual regulated kernel once the cutoff
vanishes on all higher lag bands. -/
theorem sum_range_lagLocalizedCovariantHeatKernel
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (hPart : ∀ u ∈ Ioc (0 : ℝ) 1,
      (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1)
    {ε : ℝ} (hε : 0 < ε) {J : ℕ}
    (hScale : 16 * (((2 : ℝ) ^ J) ^ 2)⁻¹ ≤ ε ^ 2)
    {s t : ℝ} (hLag : t - s ∈ Icc (0 : ℝ) 1) (x y : Torus2) :
    (∑ j ∈ Finset.range J,
      lagLocalizedCovariantHeatKernel K ρ χ ε ((2 : ℝ) ^ j) t x s y) =
      rhoEps ρ ε (t - s) • K s y t x := by
  let c (j : ℕ) := rhoEps ρ ε (t - s) * χ (((2 : ℝ) ^ j) ^ 2 * (t - s))
  have hScaleJ (j : ℕ) (hj : J ≤ j) :
      16 * (((2 : ℝ) ^ j) ^ 2)⁻¹ ≤ ε ^ 2 := by
    have hpow : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hj
    have hpow2 := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ J) hpow 2
    have hinv : (((2 : ℝ) ^ j) ^ 2)⁻¹ ≤ (((2 : ℝ) ^ J) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity : 0 < ((2 : ℝ) ^ J) ^ 2) hpow2
    exact (mul_le_mul_of_nonneg_left hinv (by norm_num)).trans hScale
  by_cases hu : 0 < t - s
  · have hz (j : ℕ) (hj : j ∉ Finset.range J) : c j = 0 := by
      have hj' : J ≤ j := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hj)
      by_cases hχj : χ (((2 : ℝ) ^ j) ^ 2 * (t - s)) = 0
      · simp [c, hχj]
      · have hmem : ((2 : ℝ) ^ j) ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16 := hSupp hχj
        have huupper : t - s ≤ 16 * (((2 : ℝ) ^ j) ^ 2)⁻¹ := by
          apply (le_div_iff₀ (by positivity : 0 < ((2 : ℝ) ^ j) ^ 2)).2
          simpa only [mul_comm] using hmem.2
        have hρ0 : rhoEps ρ ε (t - s) = 0 :=
          rhoEps_eq_zero_of_mem_Icc_lag hρ hε
            ⟨le_of_lt hu, huupper.trans (hScaleJ j hj')⟩
        simp [c, hρ0]
    have htsum : (∑' j : ℕ, c j) = ∑ j ∈ Finset.range J, c j := tsum_eq_sum hz
    have hscalar : (∑ j ∈ Finset.range J, c j) = rhoEps ρ ε (t - s) := by
      calc
        _ = ∑' j : ℕ, c j := htsum.symm
        _ = rhoEps ρ ε (t - s) := by
          simp only [c, tsum_mul_left, hPart (t - s) ⟨hu, hLag.2⟩, mul_one]
    calc
      (∑ j ∈ Finset.range J, c j • K s y t x) =
          (∑ j ∈ Finset.range J, c j) • K s y t x := by
        rw [← Finset.sum_smul]
      _ = rhoEps ρ ε (t - s) • K s y t x := by rw [hscalar]
  · have hu0 : t - s = 0 := le_antisymm (le_of_not_gt hu) hLag.1
    have hρ0 : rhoEps ρ ε (t - s) = 0 := by
      rw [hu0]
      exact rhoEps_eq_zero_of_mem_Icc_lag hρ hε
        ⟨by norm_num, sq_nonneg ε⟩
    simp [lagLocalizedCovariantHeatKernel, hρ0]

/-- The regulated kernel is exactly its finite dyadic reconstruction
at every physical lag in `[0,1]`. -/
theorem sum_dyadic_lagLocalizedCovariantHeatKernel
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (hPart : ∀ u ∈ Ioc (0 : ℝ) 1, (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1)
    (k : ℕ) {s t : ℝ} (hLag : t - s ∈ Icc (0 : ℝ) 1) (x y : Torus2) :
    ∑ j ∈ Finset.range (k + 2),
      lagLocalizedCovariantHeatKernel K ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) t x s y =
      rhoEps ρ ((1 / 2 : ℝ) ^ k) (t - s) • K s y t x :=
  sum_range_lagLocalizedCovariantHeatKernel K hρ hSupp hPart
    (by positivity) (dyadic_band_below_cutoff le_rfl) hLag x y

variable [FiniteDimensional ℝ Y]

/-- Agreement on the closed integration interval suffices for equality of the
pathwise integrals. The differentiated terms use only its interior. -/
theorem noisePathIntegral_congr_of_eqOn_Icc
    (w : ℝ → TestDual Y) {K J : ℝ → Torus2 → Y →L[ℝ] Y} {r t : ℝ}
    (hrt : r ≤ t) (h : EqOn K J (Icc r t)) :
    noisePathIntegral w K r t = noisePathIntegral w J r t := by
  have hh (s : ℝ) (hs : s ∈ Ioo r t) :
      (fun y => deriv (fun u => K u y) s) = fun y => deriv (fun u => J u y) s := by
    funext y
    have hn : ∀ᶠ u in 𝓝 s, u ∈ Ioo r t := isOpen_Ioo.mem_nhds hs
    have he : (fun u => K u y) =ᶠ[𝓝 s] fun u => J u y :=
      hn.mono fun u hu => congrFun (h ⟨hu.1.le, hu.2.le⟩) y
    exact he.deriv_eq
  have hi : (∫ s in r..t, pairKernel (w s) (fun y => deriv (fun u => K u y) s)) =
      ∫ s in r..t, pairKernel (w s) (fun y => deriv (fun u => J u y) s) :=
    intervalIntegral.integral_congr_Ioo_of_le hrt fun s hs => congrArg (pairKernel (w s)) (hh s hs)
  have ht : K t = J t := h ⟨hrt, le_rfl⟩
  have hr : K r = J r := h ⟨le_rfl, hrt⟩
  unfold noisePathIntegral
  rw [ht, hr, hi]

private theorem pairKernel_add_of_contDiff
    (w : TestDual Y) (K L : Torus2 → Y →L[ℝ] Y)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj))
    (hL : ContDiff ℝ (⊤ : ℕ∞) (L ∘ torusProj)) :
    pairKernel w (fun y => K y + L y) = pairKernel w K + pairKernel w L := by
  have hKL : ContDiff ℝ (⊤ : ℕ∞) ((fun y => K y + L y) ∘ torusProj) := hK.add hL
  have he (i j : Fin (Module.finrank ℝ Y)) :
      pairKernelMatrixTest (fun y => K y + L y) hKL i j =
        pairKernelMatrixTest K hK i j + pairKernelMatrixTest L hL i j := by
    apply Subtype.ext
    funext y
    exact inner_add_right _ _ _
  rw [pairKernel_eq_sum_matrixTests _ _ hKL, pairKernel_eq_sum_matrixTests _ _ hK,
    pairKernel_eq_sum_matrixTests _ _ hL]
  simp only [he, map_add, inner_add_left, add_smul, Finset.sum_add_distrib]

private theorem pairKernel_finsetSum_of_contDiff {ι : Type*}
    (w : TestDual Y) (I : Finset ι) (K : ι → Torus2 → Y →L[ℝ] Y)
    (hK : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (K i ∘ torusProj)) :
    pairKernel w (fun y => ∑ i ∈ I, K i y) = ∑ i ∈ I, pairKernel w (K i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_smul] using pairKernel_smul_of_contDiff w
      (fun _ => (0 : Y →L[ℝ] Y)) contDiff_const 0
  | insert i I hi ih =>
    have hI (j : ι) (hj : j ∈ I) := hK j (Finset.mem_insert_of_mem hj)
    have hSum : ContDiff ℝ (⊤ : ℕ∞) ((fun y => ∑ j ∈ I, K j y) ∘ torusProj) :=
      ContDiff.sum hI
    simp only [Finset.sum_insert hi]
    rw [pairKernel_add_of_contDiff _ _ _ (hK i (Finset.mem_insert_self _ _))
      hSum, ih hI]

omit [FiniteDimensional ℝ Y] in
private theorem contDiff_kernelSlice
    {L : ℝ → Torus2 → Y →L[ℝ] Y} {U : Set ℝ}
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => L p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) {s : ℝ} (hs : s ∈ U) :
    ContDiff ℝ (⊤ : ℕ∞) (L s ∘ torusProj) := by
  apply contDiffOn_univ.mp
  exact hL.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨hs, mem_univ _⟩)

omit [FiniteDimensional ℝ Y] in
private theorem contDiffOn_kernelTimeDeriv
    {L : ℝ → Torus2 → Y →L[ℝ] Y} {U : Set ℝ} (hU : IsOpen U)
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => L p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => torusTimeDeriv L p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ))) := by
  let F (p : ℝ × (Fin 2 → ℝ)) := L p.1 (torusProj p.2)
  have hO : IsOpen (U ×ˢ (univ : Set (Fin 2 → ℝ))) := hU.prod isOpen_univ
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) (U ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    hL.fderiv_of_isOpen hO (by simp)
  let e : ℝ × (Fin 2 → ℝ) := (1, 0)
  refine (((ContinuousLinearMap.apply ℝ (Y →L[ℝ] Y) e).contDiff).comp_contDiffOn hd).congr ?_
  intro p hp
  have hD := (hL.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ => (s, p.2)) (1, (0 : Fin 2 → ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hD.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}

private theorem noisePathIntegral_finsetSum_of_contDiffOn
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω)
    {ι : Type*} (I : Finset ι) (K : ι → ℝ → Torus2 → Y →L[ℝ] Y)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hrt : r ≤ t)
    (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hK : ∀ i ∈ I, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K i p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    noisePathIntegral (W ω) (fun s y => ∑ i ∈ I, K i s y) r t =
      ∑ i ∈ I, noisePathIntegral (W ω) (K i) r t := by
  have hr : (r : ℝ) ≤ t := NNReal.coe_le_coe.mpr hrt
  have hPair (s : ℝ) (hs : s ∈ Icc (r : ℝ) t) :
      pairKernel (W ω s) (fun y => ∑ i ∈ I, K i s y) =
        ∑ i ∈ I, pairKernel (W ω s) (K i s) :=
    pairKernel_finsetSum_of_contDiff _ I _ (fun i hi => contDiff_kernelSlice (hK i hi) (hS hs))
  have hInt (i : ι) (hi : i ∈ I) : IntervalIntegrable
      (fun s => pairKernel (W ω s) (torusTimeDeriv (K i) s)) volume r t :=
    (hW.continuousOn_pairKernel_timeDerivative ω (K i) hU hS (hK i hi)).intervalIntegrable_of_Icc hr
  have hDer (s : ℝ) (hs : s ∈ Ioo (r : ℝ) t) :
      (fun y => deriv (fun v => ∑ i ∈ I, K i v y) s) =
        fun y => ∑ i ∈ I, torusTimeDeriv (K i) s y := by
    funext y
    obtain ⟨z, rfl⟩ := torusProj_surjective y
    apply deriv_fun_sum
    intro i hi
    have hOpen : IsOpen (U ×ˢ (univ : Set (Fin 2 → ℝ))) := hU.prod isOpen_univ
    have hsU : (s, z) ∈ U ×ˢ univ := ⟨hS ⟨hs.1.le, hs.2.le⟩, mem_univ _⟩
    have hd := ((hK i hi).contDiffAt (hOpen.mem_nhds hsU)).differentiableAt (by simp)
    have hline : DifferentiableAt ℝ (fun v : ℝ => (v, z)) s :=
      (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const z)
    exact hd.comp s hline
  have hIntegral :
      (∫ s in (r : ℝ)..(t : ℝ), pairKernel (W ω s)
        (fun y => deriv (fun v => ∑ i ∈ I, K i v y) s)) =
        ∑ i ∈ I, ∫ s in (r : ℝ)..(t : ℝ), pairKernel (W ω s) (torusTimeDeriv (K i) s) := by
    rw [← intervalIntegral.integral_finsetSum hInt]
    apply intervalIntegral.integral_congr_Ioo_of_le hr
    intro s hs
    change pairKernel (W ω s) (fun y => deriv (fun v => ∑ i ∈ I, K i v y) s) =
      ∑ i ∈ I, pairKernel (W ω s) (torusTimeDeriv (K i) s)
    rw [hDer s hs]
    exact pairKernel_finsetSum_of_contDiff _ I _
      (fun i hi => contDiff_kernelSlice (contDiffOn_kernelTimeDeriv hU (hK i hi))
        (hS ⟨hs.1.le, hs.2.le⟩))
  unfold noisePathIntegral
  rw [hPair _ ⟨hr, le_rfl⟩, hPair _ ⟨le_rfl, hr⟩, hIntegral]
  simp only [Finset.sum_sub_distrib]
  rfl

private theorem noisePathIntegral_clm_comp (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω)
    (Λ : Y →L[ℝ] Y) (K : ℝ → Torus2 → Y →L[ℝ] Y)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hrt : r ≤ t) (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    noisePathIntegral (W ω) (fun s y => Λ.comp (K s y)) r t =
      Λ (noisePathIntegral (W ω) K r t) := by
  have hr : (r : ℝ) ≤ t := NNReal.coe_le_coe.mpr hrt
  have hInt : IntervalIntegrable
      (fun s => pairKernel (W ω s) (torusTimeDeriv K s)) volume r t :=
    (hW.continuousOn_pairKernel_timeDerivative ω K hU hS hK).intervalIntegrable_of_Icc hr
  have hDer (s : ℝ) (hs : s ∈ Ioo (r : ℝ) t) :
      (fun y => deriv (fun v => Λ.comp (K v y)) s) =
        fun y => Λ.comp (torusTimeDeriv K s y) := by
    funext y
    obtain ⟨z, rfl⟩ := torusProj_surjective y
    have hOpen : IsOpen (U ×ˢ (univ : Set (Fin 2 → ℝ))) := hU.prod isOpen_univ
    have hsU : (s, z) ∈ U ×ˢ univ := ⟨hS ⟨hs.1.le, hs.2.le⟩, mem_univ _⟩
    have hd := (hK.contDiffAt (hOpen.mem_nhds hsU)).differentiableAt (by simp)
    have hline : DifferentiableAt ℝ (fun v : ℝ => (v, z)) s :=
      (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const z)
    have hK' : DifferentiableAt ℝ (fun v => K v (torusProj z)) s :=
      DifferentiableAt.comp (g := fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2)) s hd hline
    exact ((ContinuousLinearMap.compL ℝ Y Y Y Λ).hasFDerivAt.comp_hasDerivAt s
      hK'.hasDerivAt).deriv
  have hIntegral :
      (∫ s in (r : ℝ)..(t : ℝ), pairKernel (W ω s)
        (fun y => deriv (fun v => Λ.comp (K v y)) s)) =
        Λ (∫ s in (r : ℝ)..(t : ℝ), pairKernel (W ω s) (torusTimeDeriv K s)) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm Λ hInt]
    apply intervalIntegral.integral_congr_Ioo_of_le hr
    intro s hs
    change pairKernel (W ω s) (fun y => deriv (fun v => Λ.comp (K v y)) s) =
      Λ (pairKernel (W ω s) (torusTimeDeriv K s))
    rw [hDer s hs]
    exact pairKernel_clm_comp_of_contDiff _ _
      (contDiff_kernelSlice (contDiffOn_kernelTimeDeriv hU hK) (hS ⟨hs.1.le, hs.2.le⟩)) Λ
  unfold noisePathIntegral
  rw [pairKernel_clm_comp_of_contDiff _ _ (contDiff_kernelSlice hK (hS ⟨hr, le_rfl⟩)),
    pairKernel_clm_comp_of_contDiff _ _ (contDiff_kernelSlice hK (hS ⟨le_rfl, hr⟩)), hIntegral]
  simp only [map_sub]
  rfl

/-- The frozen path integral commutes with finite sums of smooth kernels
postcomposed by fixed continuous linear maps, for every path. -/
theorem IsCylindricalWiener.noisePathIntegral_sum_clm_comp (hW : IsCylindricalWiener 𝓕 P W)
    (ω : Ω) {ι : Type*} [Fintype ι] (Λ : ι → Y →L[ℝ] Y) (K : ι → ℝ → Torus2 → Y →L[ℝ] Y)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hrt : r ≤ t) (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hK : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => K i p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    noisePathIntegral (W ω) (fun s y => ∑ i, (Λ i).comp (K i s y)) r t =
      ∑ i, Λ i (noisePathIntegral (W ω) (K i) r t) := by
  rw [noisePathIntegral_finsetSum_of_contDiffOn hW ω Finset.univ
    (fun i s y => (Λ i).comp (K i s y)) hU hrt hS
    (fun i _ => (contDiffOn_const (c := Λ i)).clm_comp (hK i))]
  exact Finset.sum_congr rfl fun i _ => noisePathIntegral_clm_comp hW ω (Λ i) (K i) hU hrt hS (hK i)

/-- The lag cutoff makes the band kernel smooth across the terminal diagonal. -/
theorem contDiffOn_lagLocalizedBand
    {D : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn D T K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) {t : ℝ} (ht : t ≤ T) (x : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => lagLocalizedCovariantHeatKernel K ρ χ ε N t x
        p.1 (torusProj p.2)) (Ioi (0 : ℝ) ×ˢ (univ : Set (Fin 2 → ℝ))) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let X := Fin 2 → ℝ
  let δ := (1 / 16 : ℝ) / N ^ 2
  let A : Set (ℝ × X) := Ioo 0 t ×ˢ univ
  let B : Set (ℝ × X) := Ioi (t - δ) ×ˢ univ
  let J (p : ℝ × X) := lagLocalizedCovariantHeatKernel K ρ χ ε N t
    (torusProj ξ) p.1 (torusProj p.2)
  have hn : 0 < N ^ 2 := pow_pos hN _
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) J A := by
    have hLag : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × X => t - p.1) :=
      contDiff_const.sub contDiff_fst
    have hR : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
      hρ.1.comp (contDiff_const.mul contDiff_id)
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × X =>
        rhoEps ρ ε (t - p.1) * χ (N ^ 2 * (t - p.1))) :=
      (hR.comp hLag).mul (hχ.comp (contDiff_const.mul hLag))
    let g (p : ℝ × X) : ℝ × X × ℝ × X := (p.1, p.2, t, ξ)
    have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    exact hc.contDiffOn.smul (hK.1.comp hg.contDiffOn
      (fun _ hp => ⟨hp.1.1, hp.1.2, ht⟩))
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) J B := by
    refine (contDiffOn_const (c := (0 : Y →L[ℝ] Y))).congr ?_
    intro p hp
    have hs : t - p.1 < δ := by
      have hp' : t - δ < p.1 := hp.1
      linarith
    have hSmall : N ^ 2 * (t - p.1) < 1 / 16 := by
      simpa only [mul_comm] using (lt_div_iff₀ hn).1 hs
    exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t
      (torusProj ξ) p.1 (torusProj p.2) (fun hm => (not_le_of_gt hSmall) hm.1)
  refine (hA.union_of_isOpen hB (isOpen_Ioo.prod isOpen_univ)
    (isOpen_Ioi.prod isOpen_univ)).mono ?_
  intro p hp
  by_cases hs : p.1 < t
  · exact Or.inl ⟨⟨hp.1, hs⟩, mem_univ _⟩
  · exact Or.inr ⟨(sub_lt_self _ hδ).trans_le (le_of_not_gt hs), mem_univ _⟩

/-- On every positive lower tail, the finite sum of dyadic integrals
equals the frozen integral of the undivided regulated kernel for each
path. The upper endpoint requires no extension of the fundamental
solution past the diagonal. -/
theorem IsCylindricalWiener.noisePathIntegral_dyadic_reconstruction
    (hW : IsCylindricalWiener 𝓕 P W)
    {D : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ} (hT : T ≤ 1)
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn D T K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (hPart : ∀ u ∈ Ioc (0 : ℝ) 1, (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1)
    (k : ℕ) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ T)
    (x : Torus2) (ω : Ω) :
    noisePathIntegral (W ω) (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) (t - s) • K s y t x) r t =
      ∑ j ∈ Finset.range (k + 2), noisePathIntegral (W ω)
        (lagLocalizedCovariantHeatKernel K ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) t x) r t := by
  let L (j : ℕ) := lagLocalizedCovariantHeatKernel K ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) t x
  have hLag (s : ℝ) (hs : s ∈ Icc r t) : t - s ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 hs.2, (sub_le_self _ (hr.le.trans hs.1)).trans (ht.trans hT)⟩
  calc
    _ = noisePathIntegral (W ω) (fun s y => ∑ j ∈ Finset.range (k + 2), L j s y) r t := by
      apply noisePathIntegral_congr_of_eqOn_Icc _ hrt
      intro s hs
      funext y
      exact (sum_dyadic_lagLocalizedCovariantHeatKernel K hρ hSupp hPart k (hLag s hs) x y).symm
    _ = _ := by
      let r' : ℝ≥0 := ⟨r, hr.le⟩
      let t' : ℝ≥0 := ⟨t, hr.le.trans hrt⟩
      exact noisePathIntegral_finsetSum_of_contDiffOn hW ω (Finset.range (k + 2)) L isOpen_Ioi
        (r := r') (t := t') (NNReal.coe_le_coe.mp hrt)
        (fun _ hs => hr.trans_le hs.1) (fun j _ => contDiffOn_lagLocalizedBand hK hρ hχ
          hSupp ((1 / 2 : ℝ) ^ k) (by positivity) ht x)

/-- The lower-cutoff limits of a finite family of dyadic bands assemble
to the lower-cutoff limit of the undivided kernel. The statement is for a
fixed terminal time and spatial point. -/
theorem IsCylindricalWiener.ae_tendsto_noisePathIntegral_dyadic_reconstruction
    (hW : IsCylindricalWiener 𝓕 P W)
    {D : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ} (hT : T ≤ 1)
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn D T K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (hPart : ∀ u ∈ Ioc (0 : ℝ) 1, (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1)
    (k : ℕ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2)
    (F : ℕ → Ω → Y)
    (hF : ∀ j ∈ Finset.range (k + 2), ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω)
        (lagLocalizedCovariantHeatKernel K ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) t x) r t)
        (𝓝[>] (0 : ℝ)) (𝓝 (F j ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
      (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) (t - s) • K s y t x) r t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ j ∈ Finset.range (k + 2), F j ω)) := by
  have he := (ae_ball_iff (Finset.range (k + 2)).finite_toSet.countable).2 hF
  filter_upwards [he] with ω hω
  refine (tendsto_finsetSum (Finset.range (k + 2)) hω).congr' ?_
  have hr : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < t :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.1)
  filter_upwards [self_mem_nhdsWithin, hr] with r hr₀ hrt
  exact (hW.noisePathIntegral_dyadic_reconstruction hT hK hρ hχ hSupp hPart
    k hr₀ hrt.le ht.2 x ω).symm

omit [FiniteDimensional ℝ Y] in
private theorem intervalIntegrable_sum_and_integral_eq
    {a b : ℝ} (hab : a ≤ b) {ι : Type*} (I : Finset ι) (F : ι → ℝ → Y)
    (hF : ∀ j ∈ I, IntervalIntegrable (F j) volume a b) :
    IntervalIntegrable (fun t => ∑ j ∈ I, F j t) volume a b ∧
      (∫ t in a..b, ∑ j ∈ I, F j t) = ∑ j ∈ I, ∫ t in a..b, F j t := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 ?_,
    intervalIntegral.integral_finsetSum hF⟩
  exact integrable_finsetSum I (fun j hj => (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
    (hF j hj))

section Curvature

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [IsProbabilityMeasure P]

/-- At a fixed point and time interval the integrated undivided
curvature cutoff has a limit on the original Wiener space that is
independent of the regulator profile. The quantitative comparison
of the finite reconstructions also holds for the undivided versions. -/
theorem IsInitialClassFlow.exists_sameNoise_dyadic_curvature_reconstruction
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {w : Ω → ℝ → TestDual (OneFormVal 𝔤)} (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ σ χ : ℝ → ℝ}, ρ ∈ mollifierClass → σ ∈ mollifierClass →
      ContDiff ℝ (⊤ : ℕ∞) χ → (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      (∀ u ∈ Ioc (0 : ℝ) 1, (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1) →
      ∀ (x : Torus2) {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
      ∃ (U Z : ℕ → ℝ × Ω → OneFormVal 𝔤) (L : Ω → OneFormVal 𝔤),
        (∀ k, Measurable (U k) ∧ Measurable (Z k)) ∧
        (∀ k, ∀ t ∈ Ioc (0 : ℝ) T,
          (∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (w ω)
            (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) (t - s) • q s y t x) r t)
              (𝓝[>] (0 : ℝ)) (𝓝 (U k (t, ω)))) ∧
          (∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (w ω)
            (fun s y => rhoEps σ ((1 / 2 : ℝ) ^ k) (t - s) • q s y t x) r t)
              (𝓝[>] (0 : ℝ)) (𝓝 (Z k (t, ω))))) ∧
        AEMeasurable L P ∧
        (∀ᵐ ω ∂P,
          (∀ k, IntervalIntegrable (fun t => U k (t, ω)) volume a b ∧
            IntervalIntegrable (fun t => Z k (t, ω)) volume a b) ∧
          Tendsto (fun k => ∫ t in a..b, U k (t, ω)) atTop (𝓝 (L ω)) ∧
          Tendsto (fun k => ∫ t in a..b, Z k (t, ω)) atTop (𝓝 (L ω))) ∧
        ∀ (k : ℕ) (p : ℝ), 2 ≤ p →
          eLpNorm (fun ω => (∫ t in a..b, U k (t, ω)) - ∫ t in a..b, Z k (t, ω))
            (ENNReal.ofReal p) P ≤ ENNReal.ofReal
              (4 * (Real.sqrt (2 * (p + 2) * (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) *
                C * (b - a)) * G * (1 / 2 : ℝ) ^ k)) := by
  intro G
  obtain ⟨C, hC, hCompare⟩ :=
    hI.exists_sameNoise_dyadic_integrated_curvature_profile_independence hW hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ σ χ hρ hσ hχ hχRange hSupp hPart x a b ha hab hb
  obtain ⟨A, E, hMeas, hPath, hL, hAE, hBound⟩ :=
    hCompare hρ hσ hχ hχRange hSupp x ha hab hb
  let U (k : ℕ) (p : ℝ × Ω) := ∑ j ∈ Finset.range (k + 2), A k j p
  let Z (k : ℕ) (p : ℝ × Ω) := ∑ j ∈ Finset.range (k + 2), E k j p
  let L (ω : Ω) := ∑' j, ∫ t in a..b, A (j + 3) j (t, ω)
  have hq' : IsFundamentalSolOn _ T q := hq
  have hInt : ∀ᵐ ω ∂P, ∀ k,
      (IntervalIntegrable (fun t => U k (t, ω)) volume a b ∧
        (∫ t in a..b, U k (t, ω)) = ∑ j ∈ Finset.range (k + 2), ∫ t in a..b, A k j (t, ω)) ∧
      (IntervalIntegrable (fun t => Z k (t, ω)) volume a b ∧
        (∫ t in a..b, Z k (t, ω)) = ∑ j ∈ Finset.range (k + 2), ∫ t in a..b, E k j (t, ω)) := by
    filter_upwards [hAE] with ω hω k
    exact ⟨intervalIntegrable_sum_and_integral_eq hab _ _ (fun j _ => (hω.1 k j).1),
      intervalIntegrable_sum_and_integral_eq hab _ _ (fun j _ => (hω.1 k j).2)⟩
  refine ⟨U, Z, L, fun k => ⟨(Finset.range _).measurable_sum (fun j _ => (hMeas k j).1),
    (Finset.range _).measurable_sum (fun j _ => (hMeas k j).2)⟩, ?_, hL, ?_, ?_⟩
  · intro k t ht
    exact ⟨hW.ae_tendsto_noisePathIntegral_dyadic_reconstruction hT hq' hρ hχ hSupp hPart
      k ht x (fun j ω => A k j (t, ω)) (fun j _ => (hPath k j t ht).1),
      hW.ae_tendsto_noisePathIntegral_dyadic_reconstruction hT hq' hσ hχ hSupp hPart
        k ht x (fun j ω => E k j (t, ω)) (fun j _ => (hPath k j t ht).2)⟩
  · filter_upwards [hInt, hAE] with ω hi hω
    exact ⟨fun k => ⟨(hi k).1.1, (hi k).2.1⟩,
      hω.2.2.2.2.2.2.1.congr (fun k => (hi k).1.2.symm),
      hω.2.2.2.2.2.2.2.congr (fun k => (hi k).2.2.symm)⟩
  · intro k p hp
    refine (eLpNorm_congr_ae ?_).le.trans (hBound k p hp)
    filter_upwards [hInt] with ω hw
    exact congrArg₂ (· - ·) (hw k).1.2 (hw k).2.2

end Curvature

section Higgs

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [IsProbabilityMeasure P] [MeasurableSpace V] [BorelSpace V]

/-- The finitely many active Higgs bands reconstruct the undivided
regulated integral of the frozen Higgs projection, including its
samplewise time integral on a fixed interval. -/
theorem IsInitialClassFlow.exists_measurable_dyadic_higgs_reconstruction
    {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)} (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hT : T ≤ 1)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχRange : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (hPart : ∀ u ∈ Ioc (0 : ℝ) 1, (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1)
    (k : ℕ) (x : Torus2) :
    ∃ X : ℕ → ℝ × Ω → V,
      (∀ j, Measurable (X j)) ∧
      (∀ j, ∀ t ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral (fun s => YangMillsGlobal.noiseHiggs (w ω s))
          (lagLocalizedCovariantHeatKernel K ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) t x) r t)
          (𝓝[>] (0 : ℝ)) (𝓝 (X j (t, ω)))) ∧
      let U (p : ℝ × Ω) := ∑ j ∈ Finset.range (k + 2), X j p
      Measurable U ∧
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral (fun s => YangMillsGlobal.noiseHiggs (w ω s))
          (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) (t - s) • K s y t x) r t)
          (𝓝[>] (0 : ℝ)) (𝓝 (U (t, ω)))) ∧
      ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
        ∀ᵐ ω ∂P, IntervalIntegrable (fun t => U (t, ω)) volume a b ∧
          (∫ t in a..b, U (t, ω)) = ∑ j ∈ Finset.range (k + 2), ∫ t in a..b, X j (t, ω) := by
  obtain ⟨_, _, hBands⟩ := hI.exists_measurable_timeIntegral_lagLocalizedHiggs_le hW hT hK
  have hε : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have hN (j : ℕ) : 0 < (2 : ℝ) ^ j := by positivity
  choose _F X hMeas _hRows hRaw _hFixed hTime using
    fun j : ℕ => hBands hρ hχ hχRange hSupp hε (hN j) x
  refine ⟨X, hMeas, hRaw, (Finset.range _).measurable_sum (fun j _ => hMeas j), ?_, ?_⟩
  · intro t ht
    exact hW.noiseHiggs.ae_tendsto_noisePathIntegral_dyadic_reconstruction hT
      (show IsFundamentalSolOn _ T K from hK) hρ hχ hSupp hPart
      k ht x (fun j ω => X j (t, ω)) (fun j _ => hRaw j t ht)
  · intro a b ha hab hb
    have hBand (j : ℕ) : ∀ᵐ ω ∂P, IntervalIntegrable (fun t => X j (t, ω)) volume a b :=
      ((hTime j ha hab hb).1).mono (fun _ h => h.1)
    filter_upwards [ae_all_iff.2 hBand] with ω hω
    exact intervalIntegrable_sum_and_integral_eq hab _ _ (fun j _ => hω j)

end Higgs

end YangMillsGlobal
