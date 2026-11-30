/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.DerivativeDuhamelWickMoments

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-!
# Terminal-time families for the two-derivative Wick product

The cutoff makes the outer kernel zero in a neighborhood of the
terminal diagonal. This allows its Duhamel integral to use a fixed
compact intermediate domain while the terminal time varies.
-/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace YangMillsGlobal

section KernelContinuity

private abbrev SpatialLift := Fin 2 → ℝ
private abbrev KernelLift := ℝ × SpatialLift × ℝ × SpatialLift

private def positiveSlab (T : ℝ) : Set KernelLift :=
  {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T}

private theorem uniqueDiffOn_positiveSlab {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (positiveSlab T) := by
  let s : KernelLift →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (SpatialLift × ℝ × SpatialLift)
  let u : KernelLift →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ SpatialLift).comp
    ((LinearMap.snd ℝ SpatialLift (ℝ × SpatialLift)).comp (LinearMap.snd ℝ ℝ _))
  have hConv : Convex ℝ (positiveSlab T) := by
    rw [show positiveSlab T = ({z | 0 < s z} ∩ {z | 0 < (u - s) z}) ∩
        {z | u z ≤ T} by
      ext z
      change (0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T) ↔
        (0 < z.1 ∧ 0 < z.2.2.1 - z.1) ∧ z.2.2.1 ≤ T
      simp only [sub_pos, and_assoc]]
    exact ((convex_halfSpace_gt s.isLinear (0 : ℝ)).inter
      (convex_halfSpace_gt (u - s).isLinear 0)).inter (convex_halfSpace_le u.isLinear T)
  let U : Set KernelLift := {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < T}
  have hu : Continuous (fun z : KernelLift => z.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst hu).inter (isOpen_lt hu continuous_const))
  have hSub : U ⊆ positiveSlab T := fun _ z => ⟨z.1, z.2.1, z.2.2.le⟩
  let z : KernelLift := (T / 3, 0, 2 * T / 3, 0)
  have hz : z ∈ U := ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith,
    by dsimp only [z]; linarith⟩
  exact uniqueDiffOn_convex hConv ⟨z, interior_maximal hSub hU hz⟩

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem contDiffOn_terminalPartial_lift
    {T : ℝ} (hT : 0 < T) {L : ℝ → (Torus2 → Y) → Torus2 → Y}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    (k : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : KernelLift =>
      torusPartial k (K z.1 (torusProj z.2.1) z.2.2.1) (torusProj z.2.2.2)) (positiveSlab T) := by
  let D := positiveSlab T
  let Q (z : KernelLift) := K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2)
  let w : KernelLift := (0, 0, 0, Pi.single k 1)
  have hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q D := hK.1
  have hDer := hQ.fderivWithin (m := (⊤ : ℕ∞)) (uniqueDiffOn_positiveSlab hT) (by simp)
  refine ((ContinuousLinearMap.apply ℝ (Y →L[ℝ] Y) w).contDiff.comp_contDiffOn hDer).congr ?_
  rintro ⟨s, η, t, ξ⟩ hz
  let z : KernelLift := (s, η, t, ξ)
  let g (v : SpatialLift) : KernelLift := (s, η, t, v)
  let A : SpatialLift →L[ℝ] KernelLift := (0 : SpatialLift →L[ℝ] ℝ).prod
    ((0 : SpatialLift →L[ℝ] SpatialLift).prod ((0 : SpatialLift →L[ℝ] ℝ).prod
      (ContinuousLinearMap.id ℝ SpatialLift)))
  have hg : HasFDerivAt g A ξ := (hasFDerivAt_const s ξ).prodMk
    ((hasFDerivAt_const η ξ).prodMk ((hasFDerivAt_const t ξ).prodMk (hasFDerivAt_id ξ)))
  have hD : HasFDerivWithinAt Q (fderivWithin ℝ Q D z) D z :=
    (hQ.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have h := hD.comp_hasFDerivAt ξ hg (Eventually.of_forall (fun v => show g v ∈ D from hz))
  change HasFDerivAt (K s (torusProj η) t ∘ torusProj) _ ξ at h
  change torusPartial k (K s (torusProj η) t) (torusProj ξ) = fderivWithin ℝ Q D z w
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

private theorem continuousOn_lifted_fixedTerminalPosition
    {E : Type*} [TopologicalSpace E] {F : (ℝ × ℝ) × Torus2 → E} {D : Set (ℝ × ℝ)}
    (h : ContinuousOn (fun z : (ℝ × ℝ) × SpatialLift => F (z.1, torusProj z.2)) (D ×ˢ univ)) :
    ContinuousOn F (D ×ˢ (univ : Set Torus2)) := by
  let π : (ℝ × ℝ) × SpatialLift → (ℝ × ℝ) × Torus2 := Prod.map id torusProj
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  apply continuousOn_iff_continuous_domRestrict.2
  apply (hπ.restrictPreimage (D ×ˢ (univ : Set Torus2))).continuous_comp_iff.1
  exact continuousOn_iff_continuous_domRestrict.1 h

private theorem continuousOn_fixedTerminalDerivative
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ} (hT : 0 < T)
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    (k : Fin 2) (x : Torus2) {C : ℝ → Torus2 → Y →L[ℝ] Y}
    (hC : ContinuousOn (fun t => C t x) (Ioc 0 T)) :
    ContinuousOn (fun a : (ℝ × ℝ) × Torus2 =>
      covDTerminalKernel (C a.1.2) k (K a.1.1 a.2 a.1.2) x)
      ({a : ℝ × ℝ | 0 < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ T} ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let D : Set (ℝ × ℝ) := {a | 0 < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ T}
  let A := (ℝ × ℝ) × SpatialLift
  let L (z : A) : KernelLift := (z.1.1, z.2, z.1.2, ξ)
  have hL : Continuous L := (continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_const))
  have hMap : MapsTo L (D ×ˢ univ) (positiveSlab T) := fun _ hz => hz.1
  have hPar := (contDiffOn_terminalPartial_lift hT hK k).continuousOn.comp hL.continuousOn hMap
  have hRaw := hK.1.continuousOn.comp hL.continuousOn hMap
  have hCon : ContinuousOn (fun z : A => C z.1.2 (torusProj ξ)) (D ×ˢ univ) :=
    hC.comp (continuous_snd.comp continuous_fst).continuousOn
      (fun z hz => ⟨hz.1.1.trans hz.1.2.1, hz.1.2.2⟩)
  apply continuousOn_lifted_fixedTerminalPosition (D := D)
    (F := fun a => covDTerminalKernel (C a.1.2) k (K a.1.1 a.2 a.1.2) (torusProj ξ))
  exact hPar.add (hCon.clm_comp hRaw)

end KernelContinuity

section CutoffContinuity

private theorem continuous_of_lag_zero {A E : Type*} [TopologicalSpace A]
    [TopologicalSpace E] [Zero E] {lag : A → ℝ} (hlag : Continuous lag)
    {δ : ℝ} (hδ : 0 < δ) {f : A → E}
    (hf : ContinuousOn f (lag ⁻¹' Ioi 0)) (hzero : ∀ a, lag a < δ → f a = 0) :
    Continuous f := by
  have h₁ : IsOpen (lag ⁻¹' Ioi (0 : ℝ)) := isOpen_Ioi.preimage hlag
  have h₂ : IsOpen (lag ⁻¹' Iio δ) := isOpen_Iio.preimage hlag
  have hV : ContinuousOn f (lag ⁻¹' Iio δ) :=
    (continuousOn_const (c := (0 : E))).congr (fun a ha => hzero a ha)
  apply continuousOn_univ.1
  exact (hf.union_of_isOpen hV h₁ h₂).mono fun a _ => by
    by_cases ha : 0 < lag a
    · exact Or.inl ha
    · exact Or.inr ((le_of_not_gt ha).trans_lt hδ)

private theorem chi_eq_zero_of_small_lag {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {N d : ℝ} (hN : 0 < N) (hd : d < (N ^ 2)⁻¹ / 32) :
    χ (N ^ 2 * d) = 0 := by
  by_contra h
  have hscaled := mul_lt_mul_of_pos_left hd (pow_pos hN 2)
  rw [← mul_div_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hN.ne')] at hscaled
  have hs := (hSupp h).1
  linarith only [hscaled, hs]

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem continuous_oneFormDiagonalKernel : Continuous (oneFormDiagonalKernel (E := Y)) := by
  have hLip : LipschitzWith 1 (oneFormDiagonalKernel (E := Y)) := by
    apply LipschitzWith.of_dist_le_mul
    intro A B
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    have hEq : oneFormDiagonalKernel A - oneFormDiagonalKernel B =
        oneFormDiagonalKernel (A - B) := by
      apply ContinuousLinearMap.ext
      intro u
      apply PiLp.ext
      intro i
      change oneFormDiagonalKernel A u i - oneFormDiagonalKernel B u i =
        oneFormDiagonalKernel (A - B) u i
      simp only [oneFormDiagonalKernel_apply, sub_apply]
    rw [hEq]
    exact norm_oneFormDiagonalKernel_le _
  exact hLip.continuous

end CutoffContinuity

section YMConnections

open Proofs

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem continuousOn_connectionComponent (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (k : Fin 2) (x : Torus2) : ContinuousOn (fun t => B t x k) (Ioc 0 T) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have h := hB.1.continuousOn.comp (continuous_id.prodMk (continuous_const (y := ξ))).continuousOn
    (s := Ioc (0 : ℝ) T) (fun _ hz => ⟨hz, mem_univ _⟩)
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).continuous.comp_continuousOn h

private theorem continuousOn_kernelConnection (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (k : Fin 2) (x : Torus2) :
    ContinuousOn (fun t => kernelConnection S.bracket (B t) k x) (Ioc 0 T) :=
  S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
    (continuousOn_connectionComponent S hB k x)

private theorem continuousOn_oneFormKernelConnection (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (k : Fin 2) (x : Torus2) :
    ContinuousOn (fun t => oneFormKernelConnection S.bracket (B t) k x) (Ioc 0 T) := by
  let diag : 𝔤 →L[ℝ] (Fin 2 → Fin 2 → 𝔤) := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun l => if l = i then ContinuousLinearMap.id ℝ 𝔤 else 0
  refine (((curvatureHeatAction S.bracket).comp diag).continuous.comp_continuousOn
    (continuousOn_connectionComponent S hB k x)).congr ?_
  intro t _
  change oneFormKernelConnection S.bracket (B t) k x =
    ((curvatureHeatAction S.bracket).comp diag) (B t x k)
  rw [oneFormKernelConnection, ContinuousLinearMap.comp_apply]
  apply congrArg (curvatureHeatAction S.bracket)
  funext i l
  change (if l = i then B t x k else 0) =
    (if l = i then ContinuousLinearMap.id ℝ 𝔤 else 0) (B t x k)
  split_ifs <;> rfl

private theorem continuous_lagLocalizedDuhamelTerminalKernel_time
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {T r : ℝ}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hT : 0 < T) (hr : 0 < r)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket T B p) (k : Fin 2) (x : Torus2)
    {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) {M : ℝ} (hM : 0 < M) :
    Continuous (fun a : Icc (0 : ℝ) T × (Icc r T × Torus2) =>
      lagLocalizedDuhamelTerminalKernel S B p k χ M a.1 x a.2.1 a.2.2) := by
  let A := Icc (0 : ℝ) T × (Icc r T × Torus2)
  let lag (a : A) := (a.1 : ℝ) - a.2.1
  let D : Set A := lag ⁻¹' Ioi 0
  let J (a : A) : (ℝ × ℝ) × Torus2 := (((a.2.1 : ℝ), (a.1 : ℝ)), a.2.2)
  have ht : Continuous (fun a : A => (a.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hs : Continuous (fun a : A => (a.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hJ : Continuous J := (hs.prodMk ht).prodMk (continuous_snd.comp continuous_snd)
  have hLag : Continuous lag := ht.sub hs
  have hDer := continuousOn_fixedTerminalDerivative hT
    (show IsFundamentalSolOn (fun u => covLap S.bracket (B u)) T p from hp) k x
    (C := fun t => kernelConnection S.bracket (B t) k) (continuousOn_kernelConnection S hB k x)
  have hMap : MapsTo J D ({a : ℝ × ℝ | 0 < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ T} ×ˢ univ) :=
    fun a ha => ⟨⟨hr.trans_le a.2.1.2.1, sub_pos.1 ha, a.1.2.2⟩, mem_univ _⟩
  have hRaw : ContinuousOn (fun a : A => covDTerminalKernel
       (kernelConnection S.bracket (B a.1) k) k (p a.2.1 a.2.2 a.1) x) D :=
    hDer.comp hJ.continuousOn hMap
  have hCoeff : Continuous (fun a : A => χ (M ^ 2 * lag a)) :=
    hχ.comp (continuous_const.mul hLag)
  let f (a : A) := lagLocalizedDuhamelTerminalKernel S B p k χ M a.1 x a.2.1 a.2.2
  have hf : ContinuousOn f D :=
    hCoeff.continuousOn.smul (continuous_oneFormDiagonalKernel.comp_continuousOn hRaw)
  apply continuous_of_lag_zero hLag (show 0 < (M ^ 2)⁻¹ / 32 by positivity) hf
  intro a ha
  change χ (M ^ 2 * lag a) • oneFormDiagonalKernel
    (covDTerminalKernel (kernelConnection S.bracket (B a.1) k) k (p a.2.1 a.2.2 a.1) x) = 0
  rw [chi_eq_zero_of_small_lag hSupp hM ha, zero_smul]

private theorem continuous_lagLocalizedFixedTerminalDerivative
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r : ℝ}
    (hT : 0 < T) (hr : 0 < r)
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : IsFundamentalSolOn L T K) (k : Fin 2) (x y : Torus2)
    {C : ℝ → Torus2 → Y →L[ℝ] Y} (hC : ContinuousOn (fun t => C t x) (Ioc 0 T))
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : Continuous χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) :
    Continuous (fun t : Icc (0 : ℝ) T =>
      lagLocalizedCovariantHeatKernel (fun s z t w => covDTerminalKernel (C t) k (K s z t) w)
        ρ χ ε N t x r y) := by
  let A := Icc (0 : ℝ) T
  let lag (t : A) := (t : ℝ) - r
  let D : Set A := lag ⁻¹' Ioi 0
  let J (t : A) : (ℝ × ℝ) × Torus2 := ((r, t), y)
  have hJ : Continuous J := (continuous_const.prodMk continuous_subtype_val).prodMk continuous_const
  have hLag : Continuous lag := continuous_subtype_val.sub continuous_const
  have hDer := continuousOn_fixedTerminalDerivative hT hK k x hC
  have hMap : MapsTo J D ({a : ℝ × ℝ | 0 < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ T} ×ˢ univ) :=
    fun t ht => ⟨⟨hr, sub_pos.1 ht, t.2.2⟩, mem_univ _⟩
  have hRaw : ContinuousOn (fun t : A => covDTerminalKernel (C t) k (K r y t) x) D :=
    hDer.comp hJ.continuousOn hMap
  have hCoeff : Continuous (fun t : A => rhoEps ρ ε (lag t) * χ (N ^ 2 * lag t)) :=
    (hρ.1.continuous.comp (continuous_const.mul hLag)).mul
      (hχ.comp (continuous_const.mul hLag))
  let f (t : A) := lagLocalizedCovariantHeatKernel
    (fun s z t w => covDTerminalKernel (C t) k (K s z t) w)
    ρ χ ε N t x r y
  have hf : ContinuousOn f D := hCoeff.continuousOn.smul hRaw
  apply continuous_of_lag_zero hLag (show 0 < (N ^ 2)⁻¹ / 32 by positivity) hf
  intro t ht
  change (rhoEps ρ ε (lag t) * χ (N ^ 2 * lag t)) •
    covDTerminalKernel (C t) k (K r y t) x = 0
  rw [chi_eq_zero_of_small_lag hSupp hN ht, mul_zero, zero_smul]

end YMConnections

section FixedIntermediateDomain

private theorem continuous_integral_compact {A X E : Type*} [TopologicalSpace A]
    [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure A} [IsFiniteMeasure μ] {f : X × A → E} (hf : Continuous f) :
    Continuous (fun t => ∫ a, f (t, a) ∂μ) := by
  let F : C(A × X, E) := ⟨f ∘ Prod.swap, hf.comp continuous_swap⟩
  have hInt : Integrable F.curry μ :=
    F.curry.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact ((∫ a, F.curry a ∂μ).continuous).congr
    (fun t => ContinuousMap.integral_apply hInt t)

private theorem continuous_lagLocalizedKernel_fixed_source_timeSpace
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r : ℝ} (hr : 0 < r)
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {I : Set ℝ} (hI : I ⊆ Iic T)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : Continuous χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) (y : Torus2) :
    Continuous (fun a : I × Torus2 =>
      lagLocalizedCovariantHeatKernel K ρ χ ε N a.1 a.2 r y) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let A := I × Torus2
  let lag (a : A) := (a.1 : ℝ) - r
  let D : Set A := lag ⁻¹' Ioi 0
  have hLag : Continuous lag := (continuous_subtype_val.comp continuous_fst).sub continuous_const
  have hRaw : ContinuousOn (fun a : A => K r (torusProj η) a.1 a.2) D := by
    let π : I × SpatialLift → A := Prod.map id torusProj
    have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
    apply continuousOn_iff_continuous_domRestrict.2
    apply (hπ.restrictPreimage D).continuous_comp_iff.1
    let g (a : I × SpatialLift) : KernelLift := (r, η, a.1, a.2)
    have hg : Continuous g := continuous_const.prodMk (continuous_const.prodMk
      (continuous_subtype_val.prodMap continuous_id))
    exact hK.1.continuousOn.comp_continuous (hg.comp continuous_subtype_val)
      (fun a => ⟨hr, sub_pos.1 a.2, hI a.1.1.2⟩)
  have hCoeff : Continuous (fun a : A => rhoEps ρ ε (lag a) * χ (N ^ 2 * lag a)) :=
    (hρ.1.continuous.comp (continuous_const.mul hLag)).mul
      (hχ.comp (continuous_const.mul hLag))
  let f (a : A) := lagLocalizedCovariantHeatKernel K ρ χ ε N a.1 a.2 r (torusProj η)
  have hf : ContinuousOn f D := hCoeff.continuousOn.smul hRaw
  apply continuous_of_lag_zero hLag (show 0 < (N ^ 2)⁻¹ / 32 by positivity) hf
  intro a ha
  change (rhoEps ρ ε (lag a) * χ (N ^ 2 * lag a)) • K r (torusProj η) a.1 a.2 = 0
  rw [chi_eq_zero_of_small_lag hSupp hN ha, mul_zero, zero_smul]

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private noncomputable def fixedIntermediateTime (N T : ℝ) : Set ℝ := Icc ((N ^ 2)⁻¹ / 16) T

private theorem duhamel_row_eq_fixed_setIntegral
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (k : Fin 2) (ρ : ℝ → ℝ) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε : ℝ)
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N) {r t T : ℝ} (hr : 0 ≤ r) (ht : t ≤ T)
    (x y : Torus2) :
    derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N r y t x =
      ∫ s in fixedIntermediateTime N T, ∫ z : Torus2,
        (lagLocalizedDuhamelTerminalKernel S B p k χ M t x s z).comp
          (lagLocalizedCovariantHeatKernel q ρ χ ε N s z r y) := by
  classical
  rw [derivativeDuhamelCurvatureKernel_eq_setIntegral S B p q k ρ hSupp ε hM hN r y t x,
    ← integral_indicator (measurableSet_duhamelLagWindow M N r t),
    ← integral_indicator (show MeasurableSet (fixedIntermediateTime N T) from measurableSet_Icc)]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ duhamelLagWindow M N r t
  · have hInner : (N ^ 2)⁻¹ / 16 ≤ s - r := by
      rw [show (N ^ 2)⁻¹ / 16 = (1 / 16) / N ^ 2 by ring, div_le_iff₀ (pow_pos hN 2), mul_comm]
      exact hs.2.1
    have hMem : s ∈ fixedIntermediateTime N T := ⟨by linarith only [hInner, hr],
      (duhamelLagWindow_subset_Ioc hM hN hs).2.trans ht⟩
    rw [indicator_of_mem hs, indicator_of_mem hMem]
    rfl
  · rw [indicator_of_notMem hs]
    by_cases hMem : s ∈ fixedIntermediateTime N T
    · rw [indicator_of_mem hMem]
      symm
      apply integral_eq_zero_of_ae
      filter_upwards with z
      by_cases hOuter : M ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
      · rw [lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N
          s z r y (fun hInner => hs ⟨hOuter, hInner⟩), ContinuousLinearMap.comp_zero]
        rfl
      · have hzero : χ (M ^ 2 * (t - s)) = 0 := by
          by_contra h
          exact hOuter (hSupp h)
        rw [lagLocalizedDuhamelTerminalKernel, hzero, zero_smul, ContinuousLinearMap.zero_comp]
        rfl
    · rw [indicator_of_notMem hMem]

private theorem continuous_derivativeDuhamel_row_time
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {T r : ℝ}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hT : 0 < T) (hr : 0 < r)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (k : Fin 2) (x y : Torus2)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : Continuous χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    Continuous (fun t : Icc (0 : ℝ) T =>
      derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N r y t x) := by
  let I := fixedIntermediateTime N T
  let U := Icc (0 : ℝ) T
  let A := I × Torus2
  let ν : Measure I := (volume : Measure ℝ).comap Subtype.val
  have : IsFiniteMeasure ν := ⟨by
    have hI : MeasurableSet I := measurableSet_Icc
    change ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)) univ < ∞
    rw [comap_subtype_coe_apply hI, image_univ, Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top⟩
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
  let O (a : U × A) := lagLocalizedDuhamelTerminalKernel S B p k χ M
    a.1 x a.2.1 a.2.2
  let Q (a : A) := lagLocalizedCovariantHeatKernel q ρ χ ε N a.1 a.2 r y
  have hO : Continuous O := continuous_lagLocalizedDuhamelTerminalKernel_time S hB hT
    (show 0 < (N ^ 2)⁻¹ / 16 by positivity) hp k x hχ hSupp hM
  have hSub : I ⊆ Iic T := fun _ hs => hs.2
  have hQ : Continuous Q := continuous_lagLocalizedKernel_fixed_source_timeSpace hr
    (show IsFundamentalSolOn (fun u => covLapCurv S S.bracket (B u)) T q from hq)
    hSub hρ hχ hSupp ε hN y
  let G (a : U × A) := (O a).comp (Q a.2)
  have hG : Continuous G := hO.clm_comp (hQ.comp continuous_snd)
  refine (continuous_integral_compact (μ := ν.prod volume) hG).congr ?_
  intro t
  have hGt : Integrable (fun a : A => G (t, a)) (ν.prod volume) :=
    (hG.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_prod _ hGt, duhamel_row_eq_fixed_setIntegral S B p q k ρ hSupp ε hM hN hr.le
    t.2.2 x y]
  exact integral_subtype_comap (μ := (volume : Measure ℝ))
    (show MeasurableSet I from measurableSet_Icc)
    (fun s => ∫ z : Torus2, (lagLocalizedDuhamelTerminalKernel S B p k χ M t x s z).comp
      (lagLocalizedCovariantHeatKernel q ρ χ ε N s z r y))

end FixedIntermediateDomain

section UniformBounds

open Proofs

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem exists_heat_le_inv_lag :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ x, torusHeatKernel d x ≤ C / d := by
  obtain ⟨C, hC, hH⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨C, hC, fun hd h₁ x => (hH hd h₁ x).trans ?_⟩
  apply div_le_div_of_nonneg_right _ hd.le
  exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)))

private theorem exists_heat_double_le_inv_lag :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ x, torusHeatKernel (2 * d) x ≤ C / d := by
  obtain ⟨C, hC, hH⟩ := exists_heat_le_inv_lag
  refine ⟨C, hC, fun {d} hd h₁ x => ?_⟩
  have hCont : Continuous (torusHeatKernel d) := continuous_torusHeatKernel hd
  rw [two_mul, ← integral_torusHeatKernel_mul_sub hd hd]
  calc
    _ ≤ ∫ y : Torus2, (C / d) * torusHeatKernel d y :=
      integral_mono_of_nonneg
        (ae_of_all _ fun y => mul_nonneg (torusHeatKernel_pos hd y).le
          (torusHeatKernel_pos hd (x - y)).le)
        ((hCont.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
        (ae_of_all _ fun y => (mul_comm _ _).le.trans
          (mul_le_mul_of_nonneg_right (hH hd h₁ (x - y)) (torusHeatKernel_pos hd y).le))
    _ = _ := by rw [integral_const_mul, integral_torusHeatKernel hd, mul_one]

private theorem norm_lagLocalized_le
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (ε N : ℝ) {s t : ℝ} (hst : s ≤ t) (x y : Torus2) :
    ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y‖ ≤ ‖K s y t x‖ := by
  have hr : rhoEps ρ ε (t - s) ∈ Icc (0 : ℝ) 1 :=
    hρ.2.1 _ (by
      rw [zpow_neg, zpow_ofNat]
      exact mul_nonneg (inv_nonneg.2 (sq_nonneg ε))
        (sub_nonneg.2 hst))
  have hc := hχ (N ^ 2 * (t - s)) (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hst))
  rw [lagLocalizedCovariantHeatKernel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hr.1 hc.1)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul_of_nonneg_right hr.2 hc.1).trans
    (by simpa only [one_mul] using hc.2))

private theorem exists_uniform_norm_lagLocalizedCurvatureGradient
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (j : Fin 2)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Ioc (0 : ℝ) t, ∀ (x y : Torus2),
      ‖lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
        ρ χ ε N t x s y‖ ≤ C := by
  obtain ⟨A, hA, hGrad⟩ := exists_norm_sq_curvatureTerminalGradientKernel_le
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C, D, hLoss⟩ := hI.exists_terminalGradient_loss_bounds hκ
  obtain ⟨E, hE, hHeat⟩ := exists_heat_le_inv_lag
  let α := (1 + κ) / 2
  let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let H := T ^ (1 - α) / (1 - α)
  let G := Real.exp (4 * (L * (C : ℝ) * H)) * A * (1 + (L * (D : ℝ) * H) ^ 2)
  let K := curvatureTerminalGradientKernel S B q j
  refine ⟨Real.sqrt (G * E * (16 * N ^ 2) ^ 3), Real.sqrt_nonneg _, ?_⟩
  intro t ht s hs x y
  let d := t - s
  by_cases hb : N ^ 2 * d ∈ Icc (1 / 16 : ℝ) 16
  · have hd : 0 < d := by
      by_contra! h
      exact (not_le_of_gt (by norm_num : 0 < (1 / 16 : ℝ)))
        (hb.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h))
    have hd₁ : d ≤ 1 := (sub_le_self _ hs.1.le).trans (ht.2.trans hT)
    have hInv : 1 / d ≤ 16 * N ^ 2 := (div_le_iff₀ hd).2 (by nlinarith only [hb.1])
    obtain ⟨hJ, hD₀, hD⟩ := hLoss hs.1 (sub_pos.1 hd) ht.2
    have hExp := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hJ (by norm_num : (0 : ℝ) ≤ 4))
    have hD₂ := pow_le_pow_left₀ hD₀ hD 2
    have hK₀ := (torusHeatKernel_pos hd (x - y)).le
    have hG : 0 ≤ G := by dsimp only [G]; positivity
    apply Real.le_sqrt_of_sq_le
    calc
      _ ≤ ‖K s y t x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_lagLocalized_le K hρ hχ ε N hs.2 x y) 2
      _ ≤ _ := hGrad S hI.1.2.1 hq hs.1 (sub_pos.1 hd) ht.2 hd₁ j y x
      _ ≤ Real.exp (4 * (L * (C : ℝ) * H)) *
          (A * (1 + (L * (D : ℝ) * H) ^ 2) * (E / d) / d ^ 2) := by
        have hh := hHeat hd hd₁ (x - y)
        gcongr
      _ = G * E * (1 / d) ^ 3 := by
        dsimp only [G]
        field_simp [hd.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hInv 3)
        (mul_nonneg hG hE.le)
  · rw [lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x s y hb, norm_zero]
    exact Real.sqrt_nonneg _

private theorem exists_uniform_norm_derivativeDuhamel
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (k : Fin 2) {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Ioc (0 : ℝ) t, ∀ (x y : Torus2),
      ‖derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N s y t x‖ ≤ C := by
  obtain ⟨A, hA, hD⟩ := hI.exists_norm_derivativeDuhamelCurvatureKernel_le hκ hT hp hq
  obtain ⟨E, hE, hHeat⟩ := exists_heat_double_le_inv_lag
  let δ := ((M ^ 2)⁻¹ + (N ^ 2)⁻¹) / 16
  let D := A * M * (max M N ^ 2)⁻¹
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D * (E / δ), mul_nonneg hD₀ (div_nonneg hE.le hδ.le), ?_⟩
  intro t ht s hs x y
  by_cases hb : t - s ∈ Icc δ (16 * ((M ^ 2)⁻¹ + (N ^ 2)⁻¹))
  · have hd : 0 < t - s := hδ.trans_le hb.1
    have hOne : t - s ≤ 1 := (sub_le_self _ hs.1.le).trans (ht.2.trans hT)
    exact (hD k hρ hχ hSupp ε hM hN hs.1 (sub_pos.1 hd) ht.2 y x).trans
      (mul_le_mul_of_nonneg_left ((hHeat hd hOne _).trans
        (div_le_div_of_nonneg_left hE.le hδ hb.1)) hD₀)
  · rw [derivativeDuhamelCurvatureKernel_eq_zero_outside_lag S B p q k ρ hSupp ε hM hN y x hb,
      norm_zero]
    exact mul_nonneg hD₀ (div_nonneg hE.le hδ.le)

end UniformBounds

section ClosedTestContinuity

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem continuous_closedTest_of_kernel_time
    {T : ℝ} (K : Icc (0 : ℝ) T → ℝ → Torus2 → Y →L[ℝ] Y)
    (hK : ∀ r y, 0 < r → Continuous (fun t => K t r y))
    (hZero : ∀ (t : Icc (0 : ℝ) T) r, (t : ℝ) < r → ∀ y, K t r y = 0)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ (t : Icc (0 : ℝ) T) r, r ∈ Ioc (0 : ℝ) t →
      ∀ y, ‖K t r y‖ ≤ C) (u : Y)
    (F : Icc (0 : ℝ) T → cylindricalIntervalClosure Y)
    (hF : ∀ t, (F t : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K t z.1 z.2).adjoint u)) :
    Continuous F := by
  let X := Icc (0 : ℝ) T
  let Z := ℝ × Torus2
  let μ : Measure Z := volume
  let f (t : X) : Lp Y 2 μ := F t
  let R (t : X) := (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
    (fun z : Z => (K t z.1 z.2).adjoint u)
  let D : Set Z := Prod.fst ⁻¹' Ioc (0 : ℝ) T
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hμ : μ D ≠ ∞ := by
    have he : D = Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2) := by
      ext z
      change z.1 ∈ Ioc (0 : ℝ) T ↔ z.1 ∈ Ioc (0 : ℝ) T ∧ z.2 ∈ (univ : Set Torus2)
      simp only [mem_univ, and_true]
    change (volume : Measure Z) D ≠ ∞
    rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hz (t : X) (z : Z) (hn : z ∉ D) : R t z = 0 :=
    indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) from
      fun hm => hn ⟨hm.1, hm.2.trans t.2.2⟩) _
  let M := C * ‖u‖
  have hM : 0 ≤ M := mul_nonneg hC (norm_nonneg _)
  have hR (t : X) (z : Z) : ‖R t z‖ ≤ M := by
    by_cases hm : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)
    · rw [show R t z = (K t z.1 z.2).adjoint u from indicator_of_mem hm _]
      exact ((K t z.1 z.2).adjoint.le_opNorm u).trans (by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul_of_nonneg_right (hBound t z.1 hm z.2) (norm_nonneg _))
    · rw [show R t z = 0 from indicator_of_notMem hm _, norm_zero]
      exact hM
  have hCont (z : Z) : Continuous (fun t => R t z) := by
    by_cases hp : 0 < z.1
    · have hc : Continuous (fun t => (K t z.1 z.2).adjoint u) :=
        ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp (hK z.1 z.2 hp)).clm_apply
          continuous_const
      apply hc.congr
      intro t
      by_cases ht : z.1 ≤ (t : ℝ)
      · exact (show R t z = (K t z.1 z.2).adjoint u from
          indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) from ⟨hp, ht⟩) _).symm
      · rw [show R t z = 0 from indicator_of_notMem
            (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) from fun h => ht h.2) _,
          hZero t z.1 (lt_of_not_ge ht) z.2, map_zero, zero_apply]
    · exact (continuous_const (y := (0 : Y))).congr (fun t => (hz t z (fun h => hp h.1)).symm)
  apply continuous_induced_rng.2
  change Continuous f
  apply continuous_iff_continuousAt.2
  intro t
  change Tendsto f (𝓝 t) (𝓝 (f t))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm' f (f t)]
  let G (a : X) (z : Z) := ‖R a z - R t z‖ₑ ^ (2 : ℕ)
  let E := D.indicator (fun _ => ENNReal.ofReal ((2 * M) ^ 2))
  have hMeas (a : X) : AEStronglyMeasurable (R a - R t) μ :=
    ((Lp.aestronglyMeasurable (f a)).congr (hF a)).sub
      ((Lp.aestronglyMeasurable (f t)).congr (hF t))
  have hE : (∫⁻ z, E z ∂μ) ≠ ∞ := by
    rw [lintegral_indicator_const hD]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ
  have hp (s : ℝ≥0∞) : s ^ (2 : ℝ) = s ^ (2 : ℕ) := by
    exact_mod_cast ENNReal.rpow_natCast s 2
  have hlim : Tendsto (fun a => ∫⁻ z, G a z ∂μ) (𝓝 t) (𝓝 0) := by
    rw [← lintegral_zero (α := Z) (μ := μ)]
    apply tendsto_lintegral_filter_of_dominated_convergence' E ?_ ?_ hE ?_
    · exact Eventually.of_forall fun a =>
        (show AEMeasurable (fun z => ‖(R a - R t) z‖ₑ) μ from (hMeas a).enorm).pow_const _
    · refine Eventually.of_forall fun a => ae_of_all _ fun z => ?_
      by_cases hm : z ∈ D
      · change ‖R a z - R t z‖ₑ ^ (2 : ℕ) ≤ D.indicator
          (fun _ => ENNReal.ofReal ((2 * M) ^ 2)) z
        rw [indicator_of_mem hm, ENNReal.ofReal_pow (by positivity)]
        refine pow_le_pow_left' (b := ENNReal.ofReal (2 * M)) ?_ 2
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith only [hR a z, hR t z]))
      · simp only [G, hz a z hm, hz t z hm, sub_zero, enorm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0), zero_le]
    · refine ae_of_all _ fun z => ?_
      have hc : Continuous (fun a : X => ‖R a z - R t z‖ₑ ^ (2 : ℝ)) :=
        (ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp
          ((hCont z).sub (continuous_const (y := R t z))).enorm
      simpa only [G, sub_self, enorm_zero, hp,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using hc.tendsto t
  have hNorm (a : X) :
      eLpNorm (⇑(f a) - ⇑(f t)) 2 μ = (∫⁻ z, G a z ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_congr_ae ((hF a).sub (hF t)),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hMeas a),
      ENNReal.toReal_ofNat]
    simp only [G, Pi.sub_apply]
    congr 1
    exact lintegral_congr fun z => hp _
  simp_rw [hNorm]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    (((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim)

end ClosedTestContinuity

section ActualRows

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The actual adjoint tests of the two derivative bands have continuous
representatives as closed cylindrical integration inputs in terminal time. -/
theorem IsInitialClassFlow.exists_continuous_derivativeDuhamelWick_inputs
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχs : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {M N₁ N₂ : ℝ} (hM : 0 < M) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (x : Torus2) (k j : Fin 2) (u v : OneFormVal 𝔤) :
    let X := Icc (0 : ℝ) T
    let K₁ (t : X) (r : ℝ) (y : Torus2) :=
      derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N₁ r y t x
    let K₂ (t : X) := lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
      ρ χ ε N₂ t x
    ∃ a b : X → cylindricalIntervalClosure (OneFormVal 𝔤),
      Continuous a ∧ Continuous b ∧
      (∀ t, (a t : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₁ t z.1 z.2).adjoint u)) ∧
      (∀ t, (b t : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₂ t z.1 z.2).adjoint v)) := by
  intro X K₁ K₂
  choose a ha using fun t : X =>
    hI.exists_closed_derivativeDuhamel_test hκ hT hp hq hρ hχs hχ hSupp k ε hM hN₁ t.2 x u
  choose F hF using fun t : X =>
    hI.exists_closed_lagLocalizedCurvatureGradient_inputs_at hκ hT hq j hρ hχs hχ hSupp
      ε hN₂ t.2 x
  let b (t : X) := cylindricalVectorTest (F t) (innerSL ℝ v)
  have hb (t : X) :
      (b t : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₂ t z.1 z.2).adjoint v) :=
    ae_cylindricalVectorTest_eq_adjoint (K₂ t) 0 t (F t) v (hF t)
  obtain ⟨C, hC, hBound⟩ := exists_uniform_norm_derivativeDuhamel hI hκ hT hp hq
    k hρ hχ hSupp ε hM hN₁
  obtain ⟨D, hD, hBound'⟩ := exists_uniform_norm_lagLocalizedCurvatureGradient hI hκ hT hq
    j hρ hχ hSupp ε N₂
  refine ⟨a, b, ?_, ?_, ha, hb⟩
  · refine continuous_closedTest_of_kernel_time K₁ (fun r y hr => ?_) (fun t r hr y => ?_)
      hC (fun t r h y => hBound t t.2 r h x y) u a ha
    · exact continuous_derivativeDuhamel_row_time S hI.1.2.1 hI.1.1 hr
        hp hq k x y hρ hχs.continuous hSupp ε hM hN₁
    · apply derivativeDuhamelCurvatureKernel_eq_zero_outside_lag S B p q k ρ hSupp ε hM hN₁ y x
      exact fun h => (not_le_of_gt (sub_neg.2 hr))
        ((show 0 ≤ ((M ^ 2)⁻¹ + (N₁ ^ 2)⁻¹) / 16 by positivity).trans h.1)
  · refine continuous_closedTest_of_kernel_time K₂ (fun r y hr => ?_) (fun t r hr y => ?_)
      hD (fun t r h y => hBound' t t.2 r h x y) v b hb
    · exact continuous_lagLocalizedFixedTerminalDerivative hI.1.1 hr
        (show IsFundamentalSolOn (fun s => covLapCurv S S.bracket (B s)) T q from hq) j x y
        (C := fun t => oneFormKernelConnection S.bracket (B t) j)
        (continuousOn_oneFormKernelConnection S hI.1.2.1 j x) hρ hχs.continuous hSupp ε hN₂
    · change lagLocalizedCovariantHeatKernel _ ρ χ ε N₂ t x r y = 0
      rw [lagLocalizedCovariantHeatKernel, chi_eq_zero_of_small_lag hSupp hN₂
        ((sub_neg.2 hr).trans (by positivity)), mul_zero, zero_smul]

end ActualRows

section Versions

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual Y}

private theorem exists_measurable_centeredCylindricalPair_family
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    (hW : IsCylindricalWiener 𝓕 P w)
    (a b : A → cylindricalIntervalClosure Y) (ha : Continuous a) (hb : Continuous b) :
    ∃ X Z Q : A × Ω → ℝ,
      Measurable X ∧ Measurable Z ∧ Measurable Q ∧
      (∀ t, (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalIntegration (a t)) ∧
      (∀ t, (fun ω => Z (t, ω)) =ᵐ[P] hW.cylindricalIntegration (b t)) ∧
      (∀ t ω, Q (t, ω) = X (t, ω) * Z (t, ω) - ∫ ω', X (t, ω') * Z (t, ω') ∂P) ∧
      (∀ t, (fun ω => Q (t, ω)) =ᵐ[P] hW.centeredPairLp (a t) (b t)) := by
  let : MeasurableSpace (cylindricalIntervalClosure Y) := borel _
  let : BorelSpace (cylindricalIntervalClosure Y) := ⟨rfl⟩
  obtain ⟨X, hX, hXeq⟩ := hW.exists_measurable_cylindricalIntegration_family a
    ha.measurable (isCompact_range ha).isSeparable
  obtain ⟨Z, hZ, hZeq⟩ := hW.exists_measurable_cylindricalIntegration_family b
    hb.measurable (isCompact_range hb).isSeparable
  let c (t : A) := inner ℝ (a t) (b t)
  have hc : Continuous c := ha.inner hb
  let Q (z : A × Ω) := X z * Z z - c z.1
  have hQ : Measurable Q := (hX.mul hZ).sub (hc.measurable.comp measurable_fst)
  have hm (t : A) : (∫ ω, X (t, ω) * Z (t, ω) ∂P) = c t := calc
    _ = ∫ ω, hW.cylindricalIntegration (a t) ω * hW.cylindricalIntegration (b t) ω ∂P :=
      integral_congr_ae ((hXeq t).mul (hZeq t))
    _ = _ := hW.integral_mul_cylindricalIntegration (a t) (b t)
  refine ⟨X, Z, Q, hX, hZ, hQ, hXeq, hZeq, fun t ω => ?_, fun t => ?_⟩
  · change X (t, ω) * Z (t, ω) - c t =
      X (t, ω) * Z (t, ω) - ∫ ω', X (t, ω') * Z (t, ω') ∂P
    rw [hm t]
  · filter_upwards [hXeq t, hZeq t, hW.ae_centeredPairLp (a t) (b t)] with ω h₁ h₂ h₃
    change X (t, ω) * Z (t, ω) - inner ℝ (a t) (b t) = _
    rw [h₁, h₂, h₃]

end Versions

section MixedVersion

variable {n : ℕ} {𝔤 V Ω : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- The tested two-derivative Wick product on the admitted time interval
has a joint measurable version with the ordinary samplewise centering
of the two same-noise fields. The row and random variable identities hold
for each fixed terminal time. -/
theorem IsInitialClassFlow.exists_measurable_derivativeDuhamelWick_time
    (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχs : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {M N₁ N₂ : ℝ} (hM : 0 < M) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (x : Torus2) (k j : Fin 2) (u v : OneFormVal 𝔤) :
    let D := Icc (0 : ℝ) T
    let K₁ (t : D) (r : ℝ) (y : Torus2) :=
      derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N₁ r y t x
    let K₂ (t : D) := lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
      ρ χ ε N₂ t x
    ∃ (a b : D → cylindricalIntervalClosure (OneFormVal 𝔤)) (X Z Q : D × Ω → ℝ),
      Continuous a ∧ Continuous b ∧
      (∀ t, (a t : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₁ t z.1 z.2).adjoint u)) ∧
      (∀ t, (b t : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₂ t z.1 z.2).adjoint v)) ∧
      Measurable X ∧ Measurable Z ∧ Measurable Q ∧
      (∀ t, (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalIntegration (a t)) ∧
      (∀ t, (fun ω => Z (t, ω)) =ᵐ[P] hW.cylindricalIntegration (b t)) ∧
      (∀ t ω, Q (t, ω) = X (t, ω) * Z (t, ω) - ∫ ω', X (t, ω') * Z (t, ω') ∂P) ∧
      (∀ t, (fun ω => Q (t, ω)) =ᵐ[P] hW.centeredPairLp (a t) (b t)) := by
  intro D K₁ K₂
  let : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨a, b, ha, hb, h₁, h₂⟩ := hI.exists_continuous_derivativeDuhamelWick_inputs
    hκ hT hp hq hρ hχs hχ hSupp ε hM hN₁ hN₂ x k j u v
  obtain ⟨X, Z, Q, hX, hZ, hQ, hAeX, hAeZ, hProd, hAeQ⟩ :=
    exists_measurable_centeredCylindricalPair_family hW a b ha hb
  exact ⟨a, b, X, Z, Q, ha, hb, h₁, h₂, hX, hZ, hQ, hAeX, hAeZ, hProd, hAeQ⟩

end MixedVersion

section TimeCovariance

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual Y}

/-- Internal (Isserlis for centered pairs). `E[(I(a)I(b) − ⟨a, b⟩)(I(c)I(d) − ⟨c, d⟩)] =
⟨a, c⟩⟨b, d⟩ + ⟨a, d⟩⟨b, c⟩`, as an inner product of `centeredPairLp` in `L²(P)`. -/
theorem inner_centeredPairLp_eq
    (hW : IsCylindricalWiener 𝓕 P w) (a b c d : cylindricalIntervalClosure Y) :
    inner ℝ (hW.centeredPairLp a b) (hW.centeredPairLp c d) =
      inner ℝ a c * inner ℝ b d + inner ℝ a d * inner ℝ b c := by
  rw [L2.inner_def]
  calc
    _ = ∫ ω, (hW.cylindricalIntegration a ω * hW.cylindricalIntegration b ω - inner ℝ a b) *
        (hW.cylindricalIntegration c ω * hW.cylindricalIntegration d ω - inner ℝ c d) ∂P := by
      apply integral_congr_ae
      filter_upwards [hW.ae_centeredPairLp a b, hW.ae_centeredPairLp c d] with ω ha hc
      change inner ℝ (hW.centeredPairLp a b ω) (hW.centeredPairLp c d ω) = _
      rw [ha, hc, RCLike.inner_apply, conj_trivial, mul_comm]
    _ = _ := hW.integral_centeredPair_mul_centeredPair_cylindricalIntegration ![a, b, c, d]

/-- Continuous cylindrical rows give a continuous centered pair in `L²`. -/
theorem continuous_centeredPairLp_of_continuous
    {A : Type*} [TopologicalSpace A]
    (hW : IsCylindricalWiener 𝓕 P w) {a b : A → cylindricalIntervalClosure Y}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => hW.centeredPairLp (a t) (b t)) := by
  let Z (t : A) := hW.centeredPairLp (a t) (b t)
  let K (t s : A) := inner ℝ (a t) (a s) * inner ℝ (b t) (b s) +
    inner ℝ (a t) (b s) * inner ℝ (b t) (a s)
  have hInner (t s : A) : inner ℝ (Z t) (Z s) = K t s := inner_centeredPairLp_eq hW _ _ _ _
  have hK {f g : A → A} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun t => K (f t) (g t)) :=
    (((ha.comp hf).inner (ha.comp hg)).mul ((hb.comp hf).inner (hb.comp hg))).add
      (((ha.comp hf).inner (hb.comp hg)).mul ((hb.comp hf).inner (ha.comp hg)))
  apply continuous_iff_continuousAt.2
  intro s
  have heq (t : A) : ‖Z t - Z s‖ ^ 2 = K t t - K t s - K s t + K s s := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [hInner]
    ring
  have hc : Continuous (fun t => K t t - K t s - K s t + K s s) :=
    (((hK continuous_id continuous_id).sub (hK continuous_id continuous_const)).sub
      (hK continuous_const continuous_id)).add continuous_const
  have hd : Continuous (fun t : A => dist (Z t) (Z s)) := by
    apply (Real.continuous_sqrt.comp hc).congr
    intro t
    change Real.sqrt (K t t - K t s - K s t + K s s) = _
    rw [← heq, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  change Tendsto Z (𝓝 s) (𝓝 (Z s))
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_self] using hd.tendsto s)

/-- An indicator test vanishes almost everywhere outside its terminal lag window. -/
theorem ae_closedTest_zero_outside_lag
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {t R : ℝ} {u : Y} {f : cylindricalIntervalClosure Y}
    (hf : (f : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K z.1 z.2).adjoint u))
    (hK : ∀ r y, R < t - r → K r y = 0) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)), (t < z.1 ∨ R < t - z.1) →
      (f : Lp Y 2 (volume : Measure (ℝ × Torus2))) z = 0 := by
  filter_upwards [hf] with z hz hLag
  rw [hz]
  by_cases h : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
  · rw [indicator_of_mem h, hK _ _ (hLag.resolve_left (not_lt_of_ge h.2)),
      map_zero, zero_apply]
  · exact indicator_of_notMem h _

omit [FiniteDimensional ℝ Y] in
private theorem inner_closedTest_eq_zero_of_separated
    {s t R : ℝ} {f g : cylindricalIntervalClosure Y}
    (hf : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)), s < z.1 →
      (f : Lp Y 2 (volume : Measure (ℝ × Torus2))) z = 0)
    (hg : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)), R < t - z.1 →
      (g : Lp Y 2 (volume : Measure (ℝ × Torus2))) z = 0)
    (hGap : R < t - s) : inner ℝ f g = 0 := by
  change inner ℝ (f : Lp Y 2 (volume : Measure (ℝ × Torus2)))
    (g : Lp Y 2 (volume : Measure (ℝ × Torus2))) = 0
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hf, hg] with z hz hw
  by_cases h : s < z.1
  · rw [hz h, inner_zero_left]
    rfl
  · rw [hw (hGap.trans_le (sub_le_sub_left (le_of_not_gt h) t)), inner_zero_right]
    rfl

/-- Centered pairs at times separated by the shorter lag window are orthogonal. -/
theorem inner_centeredPairLp_eq_zero_of_separated
    (hW : IsCylindricalWiener 𝓕 P w) {T R₁ R₂ : ℝ}
    (a b : Icc (0 : ℝ) T → cylindricalIntervalClosure Y)
    (ha : ∀ t : Icc (0 : ℝ) T, ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      ((t : ℝ) < z.1 ∨ R₁ < (t : ℝ) - z.1) →
      (a t : Lp Y 2 (volume : Measure (ℝ × Torus2))) z = 0)
    (hb : ∀ t : Icc (0 : ℝ) T, ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      ((t : ℝ) < z.1 ∨ R₂ < (t : ℝ) - z.1) →
      (b t : Lp Y 2 (volume : Measure (ℝ × Torus2))) z = 0)
    (s t : Icc (0 : ℝ) T) (hGap : min R₁ R₂ < |(t : ℝ) - s|) :
    inner ℝ (hW.centeredPairLp (a s) (b s)) (hW.centeredPairLp (a t) (b t)) = 0 := by
  suffices h : ∀ u v : Icc (0 : ℝ) T, min R₁ R₂ < (v : ℝ) - u →
      inner ℝ (hW.centeredPairLp (a u) (b u)) (hW.centeredPairLp (a v) (b v)) = 0 by
    rcases le_total (s : ℝ) t with hst | hts
    · exact h s t (by simpa only [abs_of_nonneg (sub_nonneg.2 hst)] using hGap)
    · rw [real_inner_comm]
      exact h t s (by simpa only [abs_of_nonpos (sub_nonpos.2 hts), neg_sub] using hGap)
  intro u v hGap'
  have h₁ := (ha u).mono (fun _ hz hu => hz (Or.inl hu))
  have h₂ := (hb u).mono (fun _ hz hu => hz (Or.inl hu))
  rw [inner_centeredPairLp_eq]
  rcases le_total R₁ R₂ with hR | hR
  · rw [min_eq_left hR] at hGap'
    have hv := (ha v).mono (fun _ hz hu => hz (Or.inr hu))
    rw [inner_closedTest_eq_zero_of_separated h₁ hv hGap',
      inner_closedTest_eq_zero_of_separated h₂ hv hGap', zero_mul, mul_zero, add_zero]
  · rw [min_eq_right hR] at hGap'
    have hv := (hb v).mono (fun _ hz hu => hz (Or.inr hu))
    rw [inner_closedTest_eq_zero_of_separated h₁ hv hGap',
      inner_closedTest_eq_zero_of_separated h₂ hv hGap', mul_zero, zero_mul, add_zero]

/-- The second-moment norm of a centered pair is bounded by the product of the row norms. -/
theorem norm_centeredPairLp_le_row_norms
    (hW : IsCylindricalWiener 𝓕 P w) (a b : cylindricalIntervalClosure Y) :
    ‖hW.centeredPairLp a b‖ ≤ Real.sqrt 2 * (‖a‖ * ‖b‖) := by
  have hab : inner ℝ a b * inner ℝ b a ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [real_inner_comm a b, ← pow_two, ← sq_abs (inner ℝ a b)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a b) 2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    ← real_inner_self_eq_norm_sq (hW.centeredPairLp a b), inner_centeredPairLp_eq]
  simp only [real_inner_self_eq_norm_sq]
  nlinarith only [hab]

end TimeCovariance

section TimeMoment

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual Y}

/-- The ordinary time integral of a jointly measurable version of a
continuous second-chaos family has the covariance bandwidth gain.
The coefficient is any valid uniform bound on its second moment norm. -/
theorem IsCylindricalWiener.intervalIntegral_eLpNorm_le_of_secondChaos_covarianceSupport
    (hW : IsCylindricalWiener 𝓕 P w) {T R B : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (Z : Icc (0 : ℝ) T → Lp ℝ 2 P) (hZ : Continuous Z)
    (hChaos : ∀ t, Z t ∈ hW.secondChaos)
    {Q : Icc (0 : ℝ) T × Ω → ℝ} (hQ : Measurable Q)
    (hAe : ∀ t, (fun ω => Q (t, ω)) =ᵐ[P] Z t)
    (hNorm : ∀ t, ‖Z t‖ ≤ B)
    (hOrth : ∀ s t : Icc (0 : ℝ) T, R < |(t : ℝ) - s| → inner ℝ (Z s) (Z t) = 0)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ T) :
    let f (t : ℝ) (ω : Ω) := Q (projIcc (0 : ℝ) T hT t, ω)
    (∀ᵐ ω ∂P, IntervalIntegrable (fun t => f t ω) volume l r) ∧
      ∀ p : ℝ, 1 ≤ p →
        MemLp (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (24 * p * (Real.sqrt ((r - l) * min (r - l) (2 * R)) * B)) := by
  intro f
  let η : Measure ℝ := volume.restrict (Ioc l r)
  let c := projIcc (0 : ℝ) T hT
  let V : ℝ → Lp ℝ 2 P := Z ∘ c
  have hV : Continuous V := hZ.comp continuous_projIcc
  have hInt : Integrable V η := (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).1
    (hV.continuousOn.intervalIntegrable_of_Icc hlr)
  have hf : Measurable (fun z : ℝ × Ω => f z.1 z.2) :=
    hQ.comp ((continuous_projIcc.measurable.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨hProd, hEq⟩ := integrable_and_ae_integral_eq_integral_Lp_two_of_joint
    hInt hf (ae_of_all η fun t => hAe (c t))
  let F : Lp ℝ 2 P := ∫ t, V t ∂η
  have hAE : (fun ω => ∫ t in l..r, f t ω) =ᵐ[P] F := by
    simpa only [intervalIntegral.integral_of_le hlr] using hEq
  have hFChaos : F ∈ hW.secondChaos :=
    hW.integral_mem_secondChaos hInt (ae_of_all η fun t => hChaos (c t))
  have hc {t : ℝ} (h : t ∈ Ioc l r) : (c t : ℝ) = t := by
    change (projIcc (0 : ℝ) T hT t : ℝ) = t
    rw [coe_projIcc, min_eq_right (h.2.trans hr), max_eq_right (hl.trans h.1.le)]
  have hSquare : ‖F‖ ^ 2 ≤ (r - l) * min (r - l) (2 * R) * B ^ 2 :=
    norm_setIntegral_Ioc_sq_le_of_inner_eq_zero hlr hR (sq_nonneg _) hInt
      (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hNorm (c t)) 2)
      (fun s hs t ht h => hOrth (c s) (c t) (by simpa only [hc hs, hc ht] using h))
  have hnonneg : 0 ≤ (r - l) * min (r - l) (2 * R) :=
    mul_nonneg (sub_nonneg.2 hlr) (le_min (sub_nonneg.2 hlr) (by positivity))
  have hF : ‖F‖ ≤ Real.sqrt ((r - l) * min (r - l) (2 * R)) * B := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp
    rwa [mul_pow, Real.sq_sqrt hnonneg]
  refine ⟨hProd.prod_left_ae.mono (fun _ h =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).2 h), fun p hp => ?_⟩
  have hMoment : eLpNorm (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (24 * p * (Real.sqrt ((r - l) * min (r - l) (2 * R)) * B)) := by
    rw [eLpNorm_congr_ae hAE]
    exact (hW.eLpNorm_le_of_mem_secondChaos hFChaos hp).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hF (by positivity)))
  exact ⟨memLp_iff.2 (hMoment.trans_lt ENNReal.ofReal_lt_top), hMoment⟩

private theorem intervalIntegral_centeredPair_moment_of_separated
    (hW : IsCylindricalWiener 𝓕 P w) {T R B : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (a b : Icc (0 : ℝ) T → cylindricalIntervalClosure Y)
    (ha : Continuous a) (hb : Continuous b)
    {Q : Icc (0 : ℝ) T × Ω → ℝ} (hQ : Measurable Q)
    (hAe : ∀ t, (fun ω => Q (t, ω)) =ᵐ[P] hW.centeredPairLp (a t) (b t))
    (hNorm : ∀ t, ‖hW.centeredPairLp (a t) (b t)‖ ≤ B)
    (hOrth : ∀ s t : Icc (0 : ℝ) T, R < |(t : ℝ) - s| →
      inner ℝ (hW.centeredPairLp (a s) (b s)) (hW.centeredPairLp (a t) (b t)) = 0)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ T) :
    let J (t : ℝ) (ω : Ω) := Q (projIcc (0 : ℝ) T hT t, ω)
    (∀ᵐ ω ∂P, IntervalIntegrable (fun t => J t ω) volume l r) ∧
      ∀ p : ℝ, 1 ≤ p →
        MemLp (fun ω => ∫ t in l..r, J t ω) (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => ∫ t in l..r, J t ω) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (24 * p * (Real.sqrt ((r - l) * min (r - l) (2 * R)) * B)) := by
  exact hW.intervalIntegral_eLpNorm_le_of_secondChaos_covarianceSupport hT hR hB
    (fun t => hW.centeredPairLp (a t) (b t))
    (continuous_centeredPairLp_of_continuous hW ha hb)
    (fun t => hW.centeredPairLp_mem_secondChaos (a t) (b t)) hQ hAe hNorm hOrth hl hlr hr

end TimeMoment

/-- The sum of the two Duhamel lag widths, followed by the overlap
with the curvature-gradient lag, gives the source bandwidth. -/
theorem derivativeDuhamelWick_two_lagWidths_le
    {M N₁ N₂ : ℝ} (hM : 0 < M) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    2 * min (16 * ((M ^ 2)⁻¹ + (N₁ ^ 2)⁻¹)) (16 * (N₂ ^ 2)⁻¹) ≤
      64 * (max (min M N₁) N₂ ^ 2)⁻¹ := by
  let m := min M N₁
  have hm : 0 < m := lt_min hM hN₁
  have hM' : (M ^ 2)⁻¹ ≤ (m ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos hm 2) (pow_le_pow_left₀ hm.le (min_le_left M N₁) 2)
  have hN' : (N₁ ^ 2)⁻¹ ≤ (m ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos hm 2) (pow_le_pow_left₀ hm.le (min_le_right M N₁) 2)
  change _ ≤ 64 * (max m N₂ ^ 2)⁻¹
  rcases le_total m N₂ with h | h
  · rw [max_eq_right h]
    calc
      _ ≤ 2 * (16 * (N₂ ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ ≤ _ := by nlinarith only [show 0 ≤ (N₂ ^ 2)⁻¹ by positivity]
  · rw [max_eq_left h]
    calc
      _ ≤ 2 * (16 * ((M ^ 2)⁻¹ + (N₁ ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ ≤ _ := by linarith only [hM', hN']

section ActualTimeMoment

open Proofs

variable {n : ℕ} {𝔤 V Ω : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- A lag-localized kernel vanishes past the upper edge of its dyadic band. -/
theorem lagLocalized_eq_zero_of_lag_upper
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {χ : ℝ → ℝ} (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ρ : ℝ → ℝ) (ε : ℝ) {N : ℝ} (hN : 0 < N) {s t : ℝ} (x y : Torus2)
    (h : 16 * (N ^ 2)⁻¹ < t - s) :
    lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y = 0 := by
  apply lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x s y
  intro hBand
  apply (not_le_of_gt h)
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hN 2), mul_comm]
  exact hBand.2

private theorem norm_centeredPairLp_le_of_eLpNorm_two_le
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {W : Ω → ℝ → TestDual Y} (hW : IsCylindricalWiener 𝓕 P W)
    (a b : cylindricalIntervalClosure Y) {C : ℝ} (hC : 0 ≤ C)
    (h : eLpNorm (fun ω => hW.cylindricalIntegration a ω * hW.cylindricalIntegration b ω -
      ∫ ξ, hW.cylindricalIntegration a ξ * hW.cylindricalIntegration b ξ ∂P) 2 P ≤
        ENNReal.ofReal C) :
    ‖hW.centeredPairLp a b‖ ≤ C := by
  apply (ENNReal.ofReal_le_ofReal_iff hC).1
  rw [ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae (hW.ae_centeredPairLp a b)]
  rw [hW.integral_mul_cylindricalIntegration] at h
  exact h

/-- The time integral of the genuine tested mixed Wick product gains
the smaller of the integration length and the covariance bandwidth.
Both tested factors and the centered product use one cylindrical
Wiener process. -/
theorem IsInitialClassFlow.exists_derivativeDuhamelWick_timeIntegral_eLpNorm_le
    (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {p₀ : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp₀ : IsCovHeatKernel S.bracket T B p₀)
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
        ∀ (x : Torus2) (k j : Fin 2) (u v : OneFormVal 𝔤),
        let J := Icc (0 : ℝ) T
        let K₁ (t : J) (r : ℝ) (y : Torus2) :=
          derivativeDuhamelCurvatureKernel S B p₀ q k ρ χ ε M N₁ r y t x
        let K₂ (t : J) := lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
          ρ χ ε N₂ t x
        let G := C₀ * Real.exp (4 * (L * (C : ℝ) * H)) * (1 + (L * (D : ℝ) * H) ^ 2)
        let R := min (16 * ((M ^ 2)⁻¹ + (N₁ ^ 2)⁻¹)) (16 * (N₂ ^ 2)⁻¹)
        let C₂ := 48 * Real.sqrt 2 * Real.sqrt A * Real.sqrt G * (N₂ / max M N₁) * ‖u‖ * ‖v‖
        ∃ (a b : J → cylindricalIntervalClosure (OneFormVal 𝔤)) (Q : J × Ω → ℝ),
          Continuous a ∧ Continuous b ∧ Measurable Q ∧
          (∀ t, (a t : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₁ t z.1 z.2).adjoint u)) ∧
          (∀ t, (b t : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₂ t z.1 z.2).adjoint v)) ∧
          (∀ t, (fun ω => Q (t, ω)) =ᵐ[P] hW.centeredPairLp (a t) (b t)) ∧
          ∀ {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ T →
            let f (t : ℝ) (ω : Ω) := Q (projIcc (0 : ℝ) T hI.1.1.le t, ω)
            (∀ᵐ ω ∂P, IntervalIntegrable (fun t => f t ω) volume l r) ∧
              ∀ p : ℝ, 1 ≤ p →
                MemLp (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ∧
                eLpNorm (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ≤
                  ENNReal.ofReal (24 * p * (Real.sqrt ((r - l) * min (r - l) (2 * R)) * C₂)) := by
  intro α L H
  obtain ⟨A, C₀, hA, hC₀, C, D, hLoss, hFixed⟩ :=
    hI.exists_lagLocalized_derivativeDuhamel_wick_eLpNorm_le hW hκ hT hp₀ hq
  refine ⟨A, C₀, hA, hC₀, C, D, hLoss, ?_⟩
  intro ρ χ hρ hχs hχ hSupp ε M N₁ N₂ hM hN₁ hN₂ x k j u v J K₁ K₂ G R C₂
  obtain ⟨a, b, X, Y, Q, ha, hb, ha', hb', hX, hY, hQ, hXe, hYe, hProd, hAe⟩ :=
    hI.exists_measurable_derivativeDuhamelWick_time hW hκ hT hp₀ hq hρ hχs hχ hSupp
      ε hM hN₁ hN₂ x k j u v
  refine ⟨a, b, Q, ha, hb, hQ, ha', hb', hAe, ?_⟩
  have hC₂ : 0 ≤ C₂ := by
    have hMax : 0 < max M N₁ := hM.trans_le (le_max_left _ _)
    dsimp only [C₂]
    positivity
  have hNorm (t : J) : ‖hW.centeredPairLp (a t) (b t)‖ ≤ C₂ := by
    obtain ⟨f, g, hf, hg, hfg⟩ := hFixed hρ hχs hχ hSupp ε hM hN₁ hN₂ t t.2 x k j u v
    have h₁ : f = a t := Subtype.ext (Lp.ext (hf.trans (ha' t).symm))
    have h₂ : g = b t := Subtype.ext (Lp.ext (hg.trans (hb' t).symm))
    rw [h₁, h₂] at hfg
    apply norm_centeredPairLp_le_of_eLpNorm_two_le hW (a t) (b t) hC₂
    have h₂p := (hfg (p := 2) (by norm_num)).2
    simpa only [C₂, show ENNReal.ofReal (2 : ℝ) = 2 by norm_num,
      show (24 : ℝ) * 2 = 48 by norm_num] using h₂p
  let R₁ := 16 * ((M ^ 2)⁻¹ + (N₁ ^ 2)⁻¹)
  let R₂ := 16 * (N₂ ^ 2)⁻¹
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hSupp₁ (t : J) := ae_closedTest_zero_outside_lag (ha' t)
    (R := R₁) (fun r y hr =>
      derivativeDuhamelCurvatureKernel_eq_zero_outside_lag S B p₀ q k ρ hSupp ε
        hM hN₁ y x (fun h => (not_le_of_gt hr) h.2))
  have hSupp₂ (t : J) := ae_closedTest_zero_outside_lag (hb' t)
    (R := R₂) (fun r y hr => lagLocalized_eq_zero_of_lag_upper
      (curvatureTerminalGradientKernel S B q j) hSupp ρ ε hN₂ x y hr)
  have hOrth : ∀ s t : J, R < |(t : ℝ) - s| →
      inner ℝ (hW.centeredPairLp (a s) (b s)) (hW.centeredPairLp (a t) (b t)) = 0 :=
    inner_centeredPairLp_eq_zero_of_separated hW a b hSupp₁ hSupp₂
  exact fun _ _ hl hlr hr => intervalIntegral_centeredPair_moment_of_separated hW
    hI.1.1.le hR hC₂ a b ha hb hQ hAe hNorm hOrth hl hlr hr

end ActualTimeMoment

end YangMillsGlobal
