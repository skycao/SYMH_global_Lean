/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffDerivativeFirstContractions
public import YangMillsGlobal.Stochastic.CutoffDerivativeCrossContractionRows
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod

/-! # Covariance identities for the actual cutoff bands -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y

section Covariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] [CompleteSpace E] in
private theorem bilinear_basis_expand
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] E) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Y)
    (x y : Y) :
    Q x y = ∑ p : ι × ι, (inner ℝ (e p.1) x * inner ℝ (e p.2) y) • Q (e p.1) (e p.2) := by
  rw [← Finset.univ_product_univ, Finset.sum_product]
  conv_lhs => rw [← e.sum_repr' x, ← e.sum_repr' y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

private theorem cutoffCross_rowOn_eq_adjoint
    (I : Inputs S χ Ω) (m j : ℕ) (w : List (Option (Fin 2)))
    (v u : ℝ × Torus2) (i : Fin (Module.finrank ℝ Y)) :
    cylindricalKernelRowOn (cutoffLinearWordKernel I m j w v.1 v.2) i 0 v.1 u =
      (cutoffCrossNoiseKernel I m j w v u).adjoint (stdOrthonormalBasis ℝ Y i) := by
  by_cases hu : u.1 ∈ Ioc 0 v.1
  · have hmem : u ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) v.1 := hu
    rw [cylindricalKernelRowOn, indicator_of_mem hmem, cylindricalKernelRow_eq_adjoint,
      cutoffCrossNoiseKernel, indicator_of_mem hu]
  · have hmem : u ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) v.1 := hu
    rw [cylindricalKernelRowOn, indicator_of_notMem hmem, cutoffCrossNoiseKernel,
      indicator_of_notMem hu, map_zero, zero_apply]

/-- Internal. The expectation of a bilinear pairing of two actual cutoff words
is the genuine space-time integral of their deterministic kernel trace. -/
theorem cutoffDerivative_bandPair_integral_eq_trace
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] E)
    (m j j' : ℕ) (w w' : List (Option (Fin 2))) (v v' : ℝ × Torus2)
    (hv : v.1 ∈ Ioc 0 I.T) (hv' : v'.1 ∈ Ioc 0 I.T) :
    let X (ω : Ω) := spaceTimeDerivativeWord (yAct S) I.B I.T
      ((I.D ϰ ω m).ansatz.linear j) w v.1 v.2
    let Z (ω : Ω) := spaceTimeDerivativeWord (yAct S) I.B I.T
      ((I.D ϰ ω m).ansatz.linear j') w' v'.1 v'.2
    let A (u : ℝ × Torus2) := cutoffCrossNoiseKernel I m j w v u
    let B (u : ℝ × Torus2) := cutoffCrossNoiseKernel I m j' w' v' u
    let e := stdOrthonormalBasis ℝ Y
    Integrable (fun ω => Q (X ω) (Z ω)) I.P ∧
      Integrable (fun u => ∑ i, Q (A u (e i)) (B u (e i))) volume ∧
      (∫ ω, Q (X ω) (Z ω) ∂I.P) = ∫ u, ∑ i, Q (A u (e i)) (B u (e i)) := by
  classical
  intro X Z A B e
  let : IsProbabilityMeasure I.P := hI.1
  let W := hI.2.1
  let D := Fin (Module.finrank ℝ Y)
  let μ : Measure (ℝ × Torus2) := volume
  obtain ⟨F, hF, hX⟩ := exists_ae_cutoffLinearWord_rows I hχ hT₀ hκ hκ₁ hI m j w hv v.2
  obtain ⟨G, hG, hZ⟩ := exists_ae_cutoffLinearWord_rows I hχ hT₀ hκ hκ₁ hI m j' w' hv' v'.2
  have hfx (i : D) : (fun ω => inner ℝ (e i) (X ω)) =ᵐ[I.P] W.cylindricalIntegration (F i) := by
    exact (hX.fun_comp (innerSL ℝ (e i))).trans
      (ae_of_all _ (W.inner_basis_cylindricalVectorIntegral F i))
  have hgz (i : D) : (fun ω => inner ℝ (e i) (Z ω)) =ᵐ[I.P] W.cylindricalIntegration (G i) := by
    exact (hZ.fun_comp (innerSL ℝ (e i))).trans
      (ae_of_all _ (W.inner_basis_cylindricalVectorIntegral G i))
  obtain ⟨hQ, hMean, _⟩ := cutoffQuadratic_bilinearPair I W e e Q F G hfx hgz
  let H (p : D × D) (u : ℝ × Torus2) := inner ℝ ((A u).adjoint (e p.1)) ((B u).adjoint (e p.2))
  have hH (p : D × D) : (fun u => inner ℝ ((F p.1 : Lp Y 2 μ) u) ((G p.2 : Lp Y 2 μ) u))
      =ᵐ[μ] H p := by
    filter_upwards [hF p.1, hG p.2] with u hf hg
    rw [hf, hg, cutoffCross_rowOn_eq_adjoint, cutoffCross_rowOn_eq_adjoint]
  have hInt (p : D × D) : Integrable (H p) μ :=
    (L2.integrable_inner (F p.1 : Lp Y 2 μ) (G p.2 : Lp Y 2 μ)).congr (hH p)
  have hEq (p : D × D) : inner ℝ (F p.1) (G p.2) = ∫ u, H p u ∂μ := by
    change inner ℝ (F p.1 : Lp Y 2 μ) (G p.2 : Lp Y 2 μ) = _
    rw [L2.inner_def]
    exact integral_congr_ae (hH p)
  have hPoint (u : ℝ × Torus2) :
      (∑ i, Q (A u (e i)) (B u (e i))) = ∑ p : D × D, H p u • Q (e p.1) (e p.2) := by
    simp_rw [bilinear_basis_expand Q e (A u (e _)) (B u (e _))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.sum_smul]
    congr 1
    dsimp only [H]
    rw [← e.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [(A u).adjoint_inner_left]
    congr 1
    calc
      inner ℝ (e p.2) (B u (e i)) = inner ℝ ((B u).adjoint (e p.2)) (e i) :=
        ((B u).adjoint_inner_left (e i) (e p.2)).symm
      _ = _ := real_inner_comm _ _
  have hTerm (p : D × D) : Integrable (fun u => H p u • Q (e p.1) (e p.2)) μ :=
    (hInt p).smul_const _
  refine ⟨hQ, ?_, ?_⟩
  · simp_rw [hPoint]
    exact integrable_finsetSum _ fun p _ => hTerm p
  · simp_rw [hPoint]
    rw [hMean, integral_finsetSum _ (fun p _ => hTerm p)]
    exact Finset.sum_congr rfl fun p _ => by rw [integral_smul_const, hEq]

end Covariance

section ActualCopy

/-- Internal. At a fixed Duhamel source the two copied factors in (13) give
the integrable deterministic covector used in the kernel, uniformly in the
value inserted at the surviving leaf. -/
theorem cutoffCross_copyPair_eq_integral_covector
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (ℓ : Y₂ →L[ℝ] ℝ)
    (l : Fin 2) (m jK jL jM : ℕ) (v a : ℝ × Torus2)
    (hv : v.1 ∈ Ioc 0 I.T) (ha : a.1 ∈ Ioc 0 I.T) :
    let A := cutoffCrossOuterKernel I jK v a
    let M := cutoffCrossNoiseKernel I m jM [] a
    let J := cutoffCrossNoiseKernel I m jL [some l] v
    let C (b : ℝ × Torus2) := cutoffCrossCovector Q ℓ A (M b) (J b)
    let X (η : Ω) := (I.D ϰ η m).ansatz.linear jM a.1 a.2
    let Z (η : Ω) := covD (yAct S) (I.B v.1) l ((I.D ϰ η m).ansatz.linear jL v.1) v.2
    Integrable C volume ∧ ∀ z : Y,
      Integrable (fun η => ℓ (A (Q (X η) z) ⊗ₜ[ℝ] Z η)) I.P ∧
      (∫ η, ℓ (A (Q (X η) z) ⊗ₜ[ℝ] Z η) ∂I.P) = inner ℝ (∫ b, C b) z := by
  intro A M J C X Z
  let R (z : Y) : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ :=
    TensorProduct.curry (ℓ.toLinearMap.comp
      (TensorProduct.map (A.toLinearMap.comp (Q.flip z)) LinearMap.id))
  have hR (z x y : Y) : R z x y = ℓ (A (Q x z) ⊗ₜ[ℝ] y) := by
    simp only [R, TensorProduct.curry_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
      ContinuousLinearMap.coe_coe, LinearMap.flip_apply, LinearMap.id_apply]
  have hTrace (z : Y) (b : ℝ × Torus2) :
      (∑ i, R z (M b (stdOrthonormalBasis ℝ Y i)) (J b (stdOrthonormalBasis ℝ Y i))) =
        inner ℝ (C b) z := by
    rw [show inner ℝ (C b) z = inner ℝ ((ContinuousLinearMap.id ℝ Y).adjoint (C b)) z by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.id_apply]]
    dsimp only [C]
    rw [cutoffCrossCovector_inner]
    simp only [hR, ContinuousLinearMap.id_apply]
  have hPair (z : Y) :=
    cutoffDerivative_bandPair_integral_eq_trace I hχ hT₀ hκ hκ₁ hI (R z)
      m jM jL [] [some l] a v ha hv
  have hC (z : Y) : Integrable (fun b => inner ℝ (C b) z) volume := by
    have h := (hPair z).2.1
    change Integrable (fun b => ∑ i, R z (M b (stdOrthonormalBasis ℝ Y i))
      (J b (stdOrthonormalBasis ℝ Y i))) volume at h
    simpa only [hTrace] using h
  have hi : Integrable C volume := by
    let e := stdOrthonormalBasis ℝ Y
    have h (j : Fin (Module.finrank ℝ Y)) :
        Integrable (fun b => inner ℝ (e j) (C b) • e j) volume := by
      simpa only [real_inner_comm (e j)] using (hC (e j)).smul_const (e j)
    exact (integrable_finsetSum _ fun j _ => h j).congr (ae_of_all _ fun b => e.sum_repr' (C b))
  refine ⟨hi, fun z => ⟨?_, ?_⟩⟩
  · simpa only [hR, spaceTimeDerivativeWord] using (hPair z).1
  · have hz := (hPair z).2.2
    change (∫ η, R z (X η) (Z η) ∂I.P) =
      ∫ b, ∑ i, R z (M b (stdOrthonormalBasis ℝ Y i))
        (J b (stdOrthonormalBasis ℝ Y i)) at hz
    simp only [hTrace] at hz
    simp only [hR] at hz
    exact hz.trans (by simpa only [real_inner_comm] using (integral_inner (𝕜 := ℝ) hi z))

/-- Internal. The deterministic kernel can integrate the copied covector first
and then apply the adjoint of the surviving Wiener kernel. -/
theorem cutoffCrossTestKernel_eq_integral_copyCovector
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (ℓ : Y₂ →L[ℝ] ℝ)
    (k l : Fin 2) (m jK jL jM jN : ℕ) (v u : ℝ × Torus2) (hv : v.1 ∈ Ioc 0 I.T) :
    cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN v u =
      ∫ a : ℝ × Torus2, (cutoffCrossNoiseKernel I m jN [some k] a u).adjoint
        (∫ b : ℝ × Torus2, cutoffCrossCovector Q ℓ (cutoffCrossOuterKernel I jK v a)
          (cutoffCrossNoiseKernel I m jM [] a b) (cutoffCrossNoiseKernel I m jL [some l] v b)) := by
  unfold cutoffCrossTestKernel
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  let A := cutoffCrossOuterKernel I jK v a
  let L := (cutoffCrossNoiseKernel I m jN [some k] a u).adjoint
  let C (b : ℝ × Torus2) := cutoffCrossCovector Q ℓ A (cutoffCrossNoiseKernel I m jM [] a b)
    (cutoffCrossNoiseKernel I m jL [some l] v b)
  have hi : Integrable C volume := by
    by_cases ha : a.1 ∈ Ioo 0 v.1
    · exact (cutoffCross_copyPair_eq_integral_covector I hχ hT₀ hκ hκ₁ hI Q ℓ
        l m jK jL jM v a hv ⟨ha.1, ha.2.le.trans hv.2⟩).1
    · have he : C = 0 := by
        funext b
        simp [C, A, cutoffCrossOuterKernel, indicator_of_notMem ha, cutoffCrossCovector]
      exact he ▸ integrable_zero _ _ _
  exact L.integral_comp_comm hi

end ActualCopy

section QuadraticMean

private theorem ae_cutoffSum_word_one_eq
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) (k : Fin 2)
    (v : ℝ × Torus2) (hv : v.1 ∈ Ioc 0 I.T) :
    let s := cappedScales I.T (m + 1)
    ∀ᵐ ω ∂I.P, I.L ω m v.1 v.2 =
      ∑ j ∈ s, (I.D ϰ ω m).ansatz.linear j v.1 v.2 ∧
      covD (yAct S) (I.B v.1) k (I.L ω m v.1) v.2 =
        ∑ j ∈ s, covD (yAct S) (I.B v.1) k ((I.D ϰ ω m).ansatz.linear j v.1) v.2 := by
  intro s
  obtain ⟨_, _, hReal⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  filter_upwards [hReal] with ω hω
  have hL : I.L ω m = ∑ j ∈ s, (I.D ϰ ω m).ansatz.linear j := by
    funext r y
    unfold Inputs.L cutoffLinearSum linSum
    simp only [Finset.sum_apply, s]
    exact Finset.sum_congr rfl fun j _ =>
      (cutoffLinear_eq_raw I hχ hI.2.2.2.1 ϰ ω m j r y).symm
  rw [hL]
  refine ⟨by simp only [Finset.sum_apply], ?_⟩
  simpa only [spaceTimeDerivativeWord, Finset.sum_apply] using congrFun
    (spaceTimeDerivativeWord_finset_sum s
      (fun j _ => isParabolicC10On_of_contDiffOn (yAct S) hI.2.2.2.2.1.1.2.1.1
        (hω m j).1) (w := [some k]) (by simp [parabolicOrder]) v.1 hv) v.2

/-- Internal. The whole cutoff forcing mean is the integral of the trace of
the two finite sums of actual value and gradient Wiener kernels. -/
theorem cutoffQuadraticMean_eq_sumKernelTrace
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2)
    (m : ℕ) (v : ℝ × Torus2) (hv : v.1 ∈ Ioc 0 I.T) :
    let s := cappedScales I.T (m + 1)
    let A (b : ℝ × Torus2) := ∑ j ∈ s, cutoffCrossNoiseKernel I m j [] v b
    let B (b : ℝ × Torus2) := ∑ j ∈ s, cutoffCrossNoiseKernel I m j [some k] v b
    let e := stdOrthonormalBasis ℝ Y
    Integrable (fun b => ∑ i, Q (A b (e i)) (B b (e i))) volume ∧
      cutoffQuadraticForcingMean I Q k m v.1 v.2 =
        ∫ b, ∑ i, Q (A b (e i)) (B b (e i)) := by
  intro s A B e
  let X (j : ℕ) (ω : Ω) := (I.D ϰ ω m).ansatz.linear j v.1 v.2
  let Z (j : ℕ) (ω : Ω) := covD (yAct S) (I.B v.1) k ((I.D ϰ ω m).ansatz.linear j v.1) v.2
  let H (j j' : ℕ) (b : ℝ × Torus2) := ∑ i, Q
    (cutoffCrossNoiseKernel I m j [] v b (e i))
    (cutoffCrossNoiseKernel I m j' [some k] v b (e i))
  have hPair (j j' : ℕ) :
      Integrable (fun ω => Q (X j ω) (Z j' ω)) I.P ∧ Integrable (H j j') volume ∧
        (∫ ω, Q (X j ω) (Z j' ω) ∂I.P) = ∫ b, H j j' b :=
    cutoffDerivative_bandPair_integral_eq_trace I hχ hT₀ hκ hκ₁ hI Q
      m j j' [] [some k] v v hv hv
  have hTrace (b : ℝ × Torus2) :
      (∑ i, Q (A b (e i)) (B b (e i))) = ∑ j ∈ s, ∑ j' ∈ s, H j j' b := by
    let h (i : Fin (Module.finrank ℝ Y)) (a a' : ℕ) := Q
      (cutoffCrossNoiseKernel I m a [] v b (e i))
      (cutoffCrossNoiseKernel I m a' [some k] v b (e i))
    calc
      _ = ∑ i, ∑ j' ∈ s, ∑ j ∈ s, h i j j' := by
        simp only [A, B, h, sum_apply, map_sum, LinearMap.sum_apply]
      _ = ∑ i, ∑ j ∈ s, ∑ j' ∈ s, h i j j' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j ∈ s, ∑ i, ∑ j' ∈ s, h i j j' := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hInt (j : ℕ) : Integrable (fun b => ∑ j' ∈ s, H j j' b) volume :=
    integrable_finsetSum _ fun j' _ => (hPair j j').2.1
  refine ⟨(integrable_finsetSum _ fun j _ => hInt j).congr
    (ae_of_all _ fun b => (hTrace b).symm), ?_⟩
  have hCopy :
      (fun ω => Q (I.L ω m v.1 v.2) (covD (yAct S) (I.B v.1) k (I.L ω m v.1) v.2))
        =ᵐ[I.P] (fun ω => ∑ j ∈ s, ∑ j' ∈ s, Q (X j ω) (Z j' ω)) := by
    filter_upwards [ae_cutoffSum_word_one_eq I hχ hT₀ hκ hκ₁ hI m k v hv] with ω hω
    rw [hω.1, hω.2]
    simp only [map_sum, LinearMap.sum_apply, X, Z]
    exact Finset.sum_comm
  have hInt' (j : ℕ) : Integrable (fun ω => ∑ j' ∈ s, Q (X j ω) (Z j' ω)) I.P :=
    integrable_finsetSum _ fun j' _ => (hPair j j').1
  rw [cutoffQuadraticForcingMean, integral_congr_ae hCopy,
    integral_finsetSum _ (fun j _ => hInt' j)]
  simp_rw [hTrace]
  rw [integral_finsetSum _ (fun j _ => hInt j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun j' _ => (hPair j j').1),
    integral_finsetSum _ (fun j' _ => (hPair j j').2.1)]
  exact Finset.sum_congr rfl fun j' _ => (hPair j j').2.2

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem cutoffMean_covD_const_smul
    (act : 𝔤 →ₗ[ℝ] (Y →L[ℝ] Y) →ₗ[ℝ] (Y →L[ℝ] Y))
    (B : Torus2 → OneFormVal 𝔤) (k : Fin 2) (x : Torus2)
    (f : Torus2 → Y →L[ℝ] Y) (c : ℝ) :
    covD act B k (fun y => c • f y) x = c • covD act B k f x := by
  have h := spaceTimeDerivativeWord_smul (act := act) (B := fun _ => B) (T := 1)
    c (fun _ => f) [some k]
  exact congrFun (congrFun h 0) x

private theorem cutoffMean_band_eq_smul_raw
    (I : Inputs S χ Ω)
    (m j : ℕ) (w : List (Option (Fin 2))) (hw : w = [] ∨ ∃ k : Fin 2, w = [some k])
    (v u : ℝ × Torus2) (hu : u.1 ∈ Ioc 0 v.1) :
    let c := rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (v.1 - u.1) *
      dyadicCutoffN χ ((2 : ℝ) ^ j) (v.1 - u.1)
    cutoffCrossNoiseKernel I m j w v u = c •
      mixedKernelRow (yAct S) I.B (yKernel I.q I.p) I.T w [] 0 u.1 u.2 v.1 v.2 := by
  intro c
  have he (x : Torus2) : lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
      (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) v.1 x u.1 u.2 = c •
        yKernel I.q I.p u.1 u.2 v.1 x := rfl
  rw [cutoffCrossNoiseKernel, indicator_of_mem hu]
  rcases hw with rfl | ⟨k, rfl⟩
  · exact he v.2
  · change covD (kernelTerminalAction (yAct S)) (I.B v.1) k
      (fun x => lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
        (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) v.1 x u.1 u.2) v.2 = _
    rw [funext he]
    exact cutoffMean_covD_const_smul _ _ _ _ _ _

private theorem cutoffMean_sum_scalar
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hI : I.Admissible C₀ ϰ T₀) (hT₀ : T₀ ≤ 1 / 128) (m : ℕ)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ I.T) :
    let r := rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - s)
    (∑ j ∈ cappedScales I.T (m + 1), r * dyadicCutoffN χ ((2 : ℝ) ^ j) (t - s)) = r := by
  intro r
  have hT := hI.2.2.1.1
  have hT' := hI.2.2.1.2.trans hT₀
  have hLag : t - s ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 hst, (sub_le_self _ hs.le).trans (ht.trans (hT'.trans (by norm_num)))⟩
  let K (_ : ℝ) (_ : Torus2) (_ : ℝ) (_ : Torus2) : ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.id ℝ ℝ
  have hs₀ := sum_dyadic_lagLocalizedCovariantHeatKernel K hI.2.2.2.1 hχ.2.2.1
    hχ.2.2.2 m hLag 0 0
  have hs₁ := congrArg (fun F : ℝ →L[ℝ] ℝ => F 1) hs₀
  have hsum : (∑ j ∈ Finset.range (m + 2), r * dyadicCutoffN χ ((2 : ℝ) ^ j) (t - s)) = r := by
    simpa only [sum_apply, lagLocalizedCovariantHeatKernel, K,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, r,
      one_div, inv_pow, dyadicCutoffN] using hs₁
  refine Eq.trans ?_ hsum
  unfold cappedScales
  refine Finset.sum_filter_of_ne (fun j _ hj => ?_)
  by_contra! hbad
  apply hj
  rw [dyadicCutoffN_eq_zero_of_lt_lowDyadicScale hχ hT hT' ((sub_le_self _ hs.le).trans ht)
    hbad, mul_zero]

/-- Internal. The cutoff-independent trace density of the value and
terminal gradient of the joint heat kernel. -/
@[expose] noncomputable def cutoffQuadraticRawTrace
    (I : Inputs S χ Ω) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (v u : ℝ × Torus2) : Y :=
  ∑ i, Q (yKernel I.q I.p u.1 u.2 v.1 v.2 (stdOrthonormalBasis ℝ Y i))
    (covD (kernelTerminalAction (yAct S)) (I.B v.1) k
      (fun x => yKernel I.q I.p u.1 u.2 v.1 x) v.2 (stdOrthonormalBasis ℝ Y i))

/-- Internal. The pointwise mean is exactly the cutoff-independent trace
density with a squared temporal regulator on the positive source window. -/
theorem cutoffQuadraticForcingMean_eq_regulatedRawTrace
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2)
    (m : ℕ) (v : ℝ × Torus2) (hv : v.1 ∈ Ioc 0 I.T) :
    let W := Prod.fst ⁻¹' Ioc (0 : ℝ) v.1
    let f := fun u : ℝ × Torus2 =>
      rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (v.1 - u.1) ^ 2 • cutoffQuadraticRawTrace I Q k v u
    IntegrableOn f W volume ∧ cutoffQuadraticForcingMean I Q k m v.1 v.2 = ∫ u in W, f u := by
  intro W f
  have h := cutoffQuadraticMean_eq_sumKernelTrace I hχ hT₀ hκ hκ₁ hI Q k m v hv
  let s := cappedScales I.T (m + 1)
  let A (u : ℝ × Torus2) := ∑ j ∈ s, cutoffCrossNoiseKernel I m j [] v u
  let B (u : ℝ × Torus2) := ∑ j ∈ s, cutoffCrossNoiseKernel I m j [some k] v u
  let M (u : ℝ × Torus2) := ∑ i, Q (A u (stdOrthonormalBasis ℝ Y i))
    (B u (stdOrthonormalBasis ℝ Y i))
  have hEq : M = W.indicator f := by
    funext u
    by_cases hu : u ∈ W
    · have hu' : u.1 ∈ Ioc 0 v.1 := hu
      have hsum (w : List (Option (Fin 2))) (hw : w = [] ∨ ∃ i : Fin 2, w = [some i]) :
          (∑ j ∈ s, cutoffCrossNoiseKernel I m j w v u) =
            rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (v.1 - u.1) •
              mixedKernelRow (yAct S) I.B (yKernel I.q I.p) I.T w [] 0 u.1 u.2 v.1 v.2 := by
        simp_rw [cutoffMean_band_eq_smul_raw I m _ w hw v u hu', ← Finset.sum_smul]
        rw [cutoffMean_sum_scalar I hχ hI hT₀ m hu'.1 hu'.2 hv.2]
      change (∑ i, Q (A u (stdOrthonormalBasis ℝ Y i)) (B u (stdOrthonormalBasis ℝ Y i))) = _
      rw [indicator_of_mem hu]
      dsimp only [A, B]
      rw [hsum [] (Or.inl rfl), hsum [some k] (Or.inr ⟨k, rfl⟩)]
      simp only [f, cutoffQuadraticRawTrace, smul_apply, map_smul,
        LinearMap.smul_apply, smul_smul, pow_two, Finset.smul_sum]
      rfl
    · have hu' : u.1 ∉ Ioc 0 v.1 := hu
      simp [M, W, hu, A, B, cutoffCrossNoiseKernel, indicator_of_notMem hu']
  change Integrable M volume ∧ _ = ∫ u, M u at h
  rw [hEq] at h
  have hW : MeasurableSet W := measurableSet_Ioc.preimage measurable_fst
  exact ⟨(integrable_indicator_iff hW).mp h.1, h.2.trans (integral_indicator hW)⟩

/-- Internal. The raw trace is integrable up to the initial time on every
source window whose lag is bounded away from zero. -/
theorem integrableOn_cutoffQuadraticRawTrace_of_lag_ge
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2)
    (v : ℝ × Torus2) (hv : v.1 ∈ Ioc 0 I.T) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (cutoffQuadraticRawTrace I Q k v)
      (Prod.fst ⁻¹' Ioc (0 : ℝ) v.1 ∩ {u : ℝ × Torus2 | δ ≤ v.1 - u.1}) volume := by
  let W : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) v.1
  let U := W ∩ {u : ℝ × Torus2 | δ ≤ v.1 - u.1}
  have hε : Tendsto (fun m : ℕ => (((2 : ℝ) ^ m)⁻¹)) atTop (𝓝 0) := by
    simpa only [inv_pow, one_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hscale : Tendsto (fun m : ℕ => 2 * (((2 : ℝ) ^ m)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (hε.pow 2).const_mul 2
  obtain ⟨m, hm⟩ := (hscale.eventually (Iio_mem_nhds hδ)).exists
  have hm' : 2 * (((2 : ℝ) ^ m)⁻¹) ^ 2 < δ := hm
  have hW : MeasurableSet W := measurableSet_Ioc.preimage measurable_fst
  have hU : MeasurableSet U := hW.inter
    (measurableSet_le measurable_const (measurable_const.sub measurable_fst))
  refine (integrableOn_congr_fun ?_ hU).mp
    ((cutoffQuadraticForcingMean_eq_regulatedRawTrace I hχ hT₀ hκ hκ₁ hI Q k m v hv).1.mono_set
      inter_subset_left)
  intro u hu
  change rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (v.1 - u.1) ^ 2 • cutoffQuadraticRawTrace I Q k v u =
    cutoffQuadraticRawTrace I Q k v u
  rw [rhoEps_eq_one_of_two_sq_le_lag hI.2.2.2.1 (by positivity) (hm'.le.trans hu.2),
    one_pow, one_smul]

/-- Internal. The entire two-cutoff difference of the quadratic forcing mean
is supported at lags below the plateau threshold of the coarser cutoff. -/
theorem cutoffQuadraticForcingMean_sub_eq_shortTrace
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2)
    (m m' : ℕ) (v : ℝ × Torus2) (hv : v.1 ∈ Ioc 0 I.T) :
    let ε (j : ℕ) := (((2 : ℝ) ^ j)⁻¹)
    let W := Prod.fst ⁻¹' Ioc (0 : ℝ) v.1
    let U := W ∩ {u : ℝ × Torus2 | v.1 - u.1 < 2 * (ε (min m m')) ^ 2}
    cutoffQuadraticForcingMean I Q k m v.1 v.2 - cutoffQuadraticForcingMean I Q k m' v.1 v.2 =
      ∫ u in U, (rhoEps I.ρ (ε m) (v.1 - u.1) ^ 2 -
        rhoEps I.ρ (ε m') (v.1 - u.1) ^ 2) • cutoffQuadraticRawTrace I Q k v u := by
  intro ε W U
  have hm := cutoffQuadraticForcingMean_eq_regulatedRawTrace I hχ hT₀ hκ hκ₁ hI Q k m v hv
  have hm' := cutoffQuadraticForcingMean_eq_regulatedRawTrace I hχ hT₀ hκ hκ₁ hI Q k m' v hv
  rw [hm.2, hm'.2, ← integral_sub hm.1 hm'.1]
  simp_rw [← sub_smul]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioc.preimage measurable_fst) inter_subset_left
  intro u hu
  have hLag : 2 * (ε (min m m')) ^ 2 ≤ v.1 - u.1 :=
    le_of_not_gt fun h => hu.2 ⟨hu.1, h⟩
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hβ (j : ℕ) (hj : min m m' ≤ j) : 2 * (ε j) ^ 2 ≤ 2 * (ε (min m m')) ^ 2 := by
    gcongr
    dsimp only [ε]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hj)
  rw [rhoEps_eq_one_of_two_sq_le_lag hI.2.2.2.1 (hε m) ((hβ m (min_le_left _ _)).trans hLag),
    rhoEps_eq_one_of_two_sq_le_lag hI.2.2.2.1 (hε m') ((hβ m' (min_le_right _ _)).trans hLag)]
  simp

/-- Internal. The cutoff mean and its difference are bounded by the mass
of the raw trace on the corresponding source windows. -/
theorem cutoffQuadraticForcingMean_enorm_le_traceMass
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2)
    (m m' : ℕ) (v : ℝ × Torus2) (hv : v.1 ∈ Ioc 0 I.T) :
    let ε (j : ℕ) := (((2 : ℝ) ^ j)⁻¹)
    let W := Prod.fst ⁻¹' Ioc (0 : ℝ) v.1
    let U := W ∩ {u : ℝ × Torus2 | v.1 - u.1 < 2 * (ε (min m m')) ^ 2}
    ‖cutoffQuadraticForcingMean I Q k m v.1 v.2‖ₑ ≤
      (∫⁻ u in W, ‖cutoffQuadraticRawTrace I Q k v u‖ₑ) ∧
    ‖cutoffQuadraticForcingMean I Q k m v.1 v.2 -
      cutoffQuadraticForcingMean I Q k m' v.1 v.2‖ₑ ≤
      (∫⁻ u in U, ‖cutoffQuadraticRawTrace I Q k v u‖ₑ) := by
  intro ε W U
  have hρ := hI.2.2.2.1
  have hW : MeasurableSet W := measurableSet_Ioc.preimage measurable_fst
  have hU : MeasurableSet U := hW.inter
    (measurableSet_lt (measurable_const.sub measurable_fst) measurable_const)
  have h (j : ℕ) (u : ℝ × Torus2) (hu : u ∈ W) :
      rhoEps I.ρ (ε j) (v.1 - u.1) ^ 2 ∈ Icc (0 : ℝ) 1 := by
    have hu' : u.1 ∈ Ioc 0 v.1 := hu
    have hb := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε j) (sub_nonneg.2 hu'.2)
    exact ⟨sq_nonneg _, pow_le_one₀ hb.1 hb.2⟩
  have hSmul (c : ℝ) (hc : |c| ≤ 1) (x : Y) : ‖c • x‖ₑ ≤ ‖x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_smul, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) hc)
  constructor
  · rw [(cutoffQuadraticForcingMean_eq_regulatedRawTrace I hχ hT₀ hκ hκ₁ hI Q k m v hv).2]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem hW] with u hu
    exact hSmul _ (by rw [abs_of_nonneg (h m u hu).1]; exact (h m u hu).2) _
  · rw [cutoffQuadraticForcingMean_sub_eq_shortTrace I hχ hT₀ hκ hκ₁ hI Q k m m' v hv]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem hU] with u hu
    have hl := h m u hu.1
    have hr := h m' u hu.1
    exact hSmul _ (abs_le.2 ⟨by linarith [hl.1, hr.2], by linarith [hl.2, hr.1]⟩) _

/-- Internal. Trace cancellation estimates the actual raw density by the two
kernel errors relative to any common isometric transport. -/
theorem cutoffQuadraticRawTrace_norm_le_of_traceZero
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hTrace : ∑ i, Q (stdOrthonormalBasis ℝ Y i) (stdOrthonormalBasis ℝ Y i) = 0) :
    ∃ C > (0 : ℝ), ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
      (I : Inputs S χ Ω) (k : Fin 2) (v u : ℝ × Torus2) (U : Y ≃ₗᵢ[ℝ] Y) (a b : ℝ),
      let K := yKernel I.q I.p u.1 u.2 v.1 v.2
      let D := covD (kernelTerminalAction (yAct S)) (I.B v.1) k
        (fun x => yKernel I.q I.p u.1 u.2 v.1 x) v.2
      ‖cutoffQuadraticRawTrace I Q k v u‖ ≤ C *
        (‖K‖ * ‖D - b • U.toContinuousLinearMap‖ + ‖K - a • U.toContinuousLinearMap‖ * |b|) := by
  obtain ⟨B, hB, hBound⟩ := Q.toContinuousBilinearMap.isBoundedBilinearMap.bound
  let d := (Module.finrank ℝ Y : ℝ)
  refine ⟨(d + 1) * B, by dsimp [d]; positivity, ?_⟩
  intro χ Ω _ I k v u U a b K D
  let e := stdOrthonormalBasis ℝ Y
  let D₀ := D - b • U.toContinuousLinearMap
  let K₀ := K - a • U.toContinuousLinearMap
  have hUnit (L : Y →L[ℝ] Y) (i : Fin (Module.finrank ℝ Y)) : ‖L (e i)‖ ≤ ‖L‖ := by
    simpa only [e.norm_eq_one, mul_one] using L.le_opNorm (e i)
  have hb (i : Fin (Module.finrank ℝ Y)) : ‖b • U (e i)‖ = |b| := by
    rw [norm_smul, U.norm_map, e.norm_eq_one, mul_one, Real.norm_eq_abs]
  have h₁ (i : Fin (Module.finrank ℝ Y)) :
      ‖Q (K (e i)) (D₀ (e i))‖ ≤ B * (‖K‖ * ‖D₀‖) := by
    refine (hBound _ _).trans ?_
    rw [mul_assoc]
    gcongr
    exacts [hUnit K i, hUnit D₀ i]
  have h₂ (i : Fin (Module.finrank ℝ Y)) :
      ‖Q (K₀ (e i)) (b • U (e i))‖ ≤ B * (‖K₀‖ * |b|) := by
    refine (hBound _ _).trans ?_
    rw [hb, mul_assoc]
    gcongr
    exact hUnit K₀ i
  have he := quadraticTraceZero_split Q hTrace e U K D a b
  change ‖∑ i, Q (K (e i)) (D (e i))‖ ≤ _
  rw [he]
  change ‖(∑ i, Q (K (e i)) (D₀ (e i))) + ∑ i, Q (K₀ (e i)) (b • U (e i))‖ ≤ _
  calc
    _ ≤ (∑ i, ‖Q (K (e i)) (D₀ (e i))‖) + ∑ i, ‖Q (K₀ (e i)) (b • U (e i))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
    _ ≤ (∑ _ : Fin (Module.finrank ℝ Y), B * (‖K‖ * ‖D₀‖)) +
        ∑ _ : Fin (Module.finrank ℝ Y), B * (‖K₀‖ * |b|) :=
      add_le_add (Finset.sum_le_sum fun i _ => h₁ i) (Finset.sum_le_sum fun i _ => h₂ i)
    _ = d * B * (‖K‖ * ‖D₀‖ + ‖K₀‖ * |b|) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d]
      ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one

end QuadraticMean

end YangMillsGlobal.Proofs.CutoffEnhancement
