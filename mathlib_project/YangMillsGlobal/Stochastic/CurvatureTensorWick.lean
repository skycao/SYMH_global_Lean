/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import YangMillsGlobal.Stochastic.DerivativeDuhamelWickTime
public import YangMillsGlobal.Stochastic.SharpDerivativeWickMoments
public import YangMillsGlobal.Stochastic.SharpDerivativeWickTime

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability
import Mathlib.MeasureTheory.Group.Arithmetic

/-! # Hilbert tensor Wick products for the differentiated curvature block

The jointly measurable product retains the scalar row bounds under an
orthonormal-basis reconstruction. The time-integrated bound uses the same
product and its shorter covariance bandwidth.
-/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal

open Proofs

variable {E F ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι] [Fintype κ]

/-- Assemble the coordinates in the canonical Hilbert tensor product. -/
@[expose] noncomputable def orthonormalTensorOfCoeffs
    (e : OrthonormalBasis ι ℝ E) (f : OrthonormalBasis κ ℝ F) (c : ι × κ → ℝ) :
    E ⊗[ℝ] F :=
  (e.tensorProduct f).repr.symm (WithLp.toLp 2 c)

@[simp] theorem repr_orthonormalTensorOfCoeffs
    (e : OrthonormalBasis ι ℝ E) (f : OrthonormalBasis κ ℝ F) (c : ι × κ → ℝ) (ij : ι × κ) :
    (e.tensorProduct f).repr (orthonormalTensorOfCoeffs e f c) ij = c ij := by
  change ((e.tensorProduct f).repr ((e.tensorProduct f).repr.symm (WithLp.toLp 2 c))) ij = c ij
  simp only [LinearIsometryEquiv.apply_symm_apply, PiLp.toLp_apply]

theorem orthonormalTensorOfCoeffs_eq_sum
    (e : OrthonormalBasis ι ℝ E) (f : OrthonormalBasis κ ℝ F) (c : ι × κ → ℝ) :
    orthonormalTensorOfCoeffs e f c = ∑ ij, c ij • (e ij.1 ⊗ₜ[ℝ] f ij.2) := by
  symm
  simpa only [repr_orthonormalTensorOfCoeffs, OrthonormalBasis.tensorProduct_apply'] using
    (e.tensorProduct f).sum_repr (orthonormalTensorOfCoeffs e f c)

theorem continuous_orthonormalTensorOfCoeffs_of_continuous
    {A : Type*} [TopologicalSpace A]
    (e : OrthonormalBasis ι ℝ E) (f : OrthonormalBasis κ ℝ F) (c : ι × κ → A → ℝ)
    (hc : ∀ ij, Continuous (c ij)) :
    Continuous (fun a => orthonormalTensorOfCoeffs e f (fun ij => c ij a)) := by
  simp_rw [orthonormalTensorOfCoeffs_eq_sum]
  exact continuous_finsetSum _ fun ij _ =>
    (continuous_id.smul (continuous_const (y := e ij.1 ⊗ₜ[ℝ] f ij.2))).comp (hc ij)

theorem measurable_orthonormalTensorOfCoeffs_of_measurable
    {A : Type*} [MeasurableSpace A]
    [MeasurableSpace (E ⊗[ℝ] F)] [BorelSpace (E ⊗[ℝ] F)]
    [SecondCountableTopology (E ⊗[ℝ] F)]
    (e : OrthonormalBasis ι ℝ E) (f : OrthonormalBasis κ ℝ F) (c : ι × κ → A → ℝ)
    (hc : ∀ ij, Measurable (c ij)) :
    Measurable (fun a => orthonormalTensorOfCoeffs e f (fun ij => c ij a)) := by
  simp_rw [orthonormalTensorOfCoeffs_eq_sum]
  exact Finset.measurable_sum _ fun ij _ =>
    (continuous_id.smul (continuous_const (y := e ij.1 ⊗ₜ[ℝ] f ij.2))).measurable.comp (hc ij)

/-- A uniform scalar (L^p) bound controls the Hilbert tensor norm,
with a factor depending only on the two basis cardinalities. -/
theorem memLp_eLpNorm_orthonormalTensorOfCoeffs_le
    {A : Type*} [MeasurableSpace A] {μ : Measure A} {p B : ℝ≥0∞}
    (hp : 1 ≤ p)
    (e : OrthonormalBasis ι ℝ E) (f : OrthonormalBasis κ ℝ F) (c : ι × κ → A → ℝ)
    (hc : ∀ ij, MemLp (c ij) p μ) (hB : ∀ ij, eLpNorm (c ij) p μ ≤ B) :
    MemLp (fun a => orthonormalTensorOfCoeffs e f (fun ij => c ij a)) p μ ∧
      eLpNorm (fun a => orthonormalTensorOfCoeffs e f (fun ij => c ij a)) p μ ≤
        (Fintype.card ι * Fintype.card κ : ℕ) * B := by
  let g (ij : ι × κ) (a : A) := c ij a • (e ij.1 ⊗ₜ[ℝ] f ij.2)
  have hg (ij : ι × κ) : MemLp (g ij) p μ :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (e ij.1 ⊗ₜ[ℝ] f ij.2)).comp_memLp' (hc ij)
  have hn (ij : ι × κ) : eLpNorm (g ij) p μ = eLpNorm (c ij) p μ :=
    eLpNorm_congr_norm_ae (hg ij).aestronglyMeasurable (hc ij).aestronglyMeasurable
      (ae_of_all _ fun a => by
        dsimp only [g]
        rw [norm_smul, TensorProduct.norm_tmul, e.norm_eq_one, f.norm_eq_one, one_mul, mul_one])
  have heq : (fun a => orthonormalTensorOfCoeffs e f (fun ij => c ij a)) = ∑ ij, g ij := by
    funext a
    simp only [orthonormalTensorOfCoeffs_eq_sum, Finset.sum_apply, g]
  rw [heq]
  refine ⟨memLp_finsetSum' _ (fun ij _ => hg ij), (eLpNorm_sum_le hp).trans ?_⟩
  calc
    (∑ ij, eLpNorm (g ij) p μ) ≤ ∑ _ : ι × κ, B :=
      Finset.sum_le_sum fun ij _ => (hn ij).le.trans (hB ij)
    _ = (Fintype.card ι * Fintype.card κ : ℕ) * B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]

section TensorVersions

variable {Y A Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace (Y ⊗[ℝ] Y)] [BorelSpace (Y ⊗[ℝ] Y)]
  [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A] [CompactSpace A]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {w : Ω → ℝ → TestDual Y}

/-- Joint representatives of the two actual vector integrals give a joint
representative of the centered tensor product. Each tensor-basis test is its
same-noise centered scalar pair at every fixed deterministic parameter. -/
theorem IsCylindricalWiener.exists_measurable_tensorWick_family_of_continuous
    (hW : IsCylindricalWiener 𝓕 P w)
    (F G : A → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ i, Continuous (fun a => F a i)) (hG : ∀ i, Continuous (fun a => G a i)) :
    let e := stdOrthonormalBasis ℝ Y
    ∃ (X Z : A × Ω → Y) (Q : A × Ω → Y ⊗[ℝ] Y),
      Measurable X ∧ Measurable Z ∧ Measurable Q ∧
      (∀ a, (fun ω => X (a, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F a)) ∧
      (∀ a, (fun ω => Z (a, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (G a)) ∧
      (∀ a, Integrable (fun ω => X (a, ω) ⊗ₜ[ℝ] Z (a, ω)) P) ∧
      (∀ a ω, Q (a, ω) = X (a, ω) ⊗ₜ[ℝ] Z (a, ω) -
        ∫ ξ, X (a, ξ) ⊗ₜ[ℝ] Z (a, ξ) ∂P) ∧
      ∀ a ij, (fun ω => (e.tensorProduct e).repr (Q (a, ω)) ij) =ᵐ[P]
        hW.centeredPairLp (F a ij.1) (G a ij.2) := by
  intro e
  obtain ⟨X, hX, hXAe⟩ := hW.exists_measurable_cylindricalVectorIntegral_family_of_continuous F hF
  obtain ⟨Z, hZ, hZAe⟩ := hW.exists_measurable_cylindricalVectorIntegral_family_of_continuous G hG
  let C (a : A) :=
    orthonormalTensorOfCoeffs e e (fun ij => inner ℝ (F a ij.1) (G a ij.2))
  let Q (z : A × Ω) := X z ⊗ₜ[ℝ] Z z - C z.1
  have hC : Continuous C :=
    continuous_orthonormalTensorOfCoeffs_of_continuous e e _
      (fun ij => (hF ij.1).inner (hG ij.2))
  have hQ : Measurable Q :=
    ((TensorProduct.continuous_tmul (𝕜 := ℝ) (E := Y) (F := Y)).measurable.comp
      (hX.prodMk hZ)).sub
      (hC.measurable.comp measurable_fst)
  have hInt (a : A) : Integrable (fun ω => X (a, ω) ⊗ₜ[ℝ] Z (a, ω)) P := by
    have hx := MemLp.ae_eq (hXAe a).symm (hW.memLp_cylindricalVectorIntegral (F a))
    have hz := MemLp.ae_eq (hZAe a).symm (hW.memLp_cylindricalVectorIntegral (G a))
    apply memLp_one_iff_integrable.1
    exact hx.of_bilin (fun x y => x ⊗ₜ[ℝ] y) 1 hz TensorProduct.continuous_tmul
      (ae_of_all _ fun ω => by simp only [TensorProduct.nnnorm_tmul, one_mul, le_refl])
  have hxCoord (a : A) (i : Fin (Module.finrank ℝ Y)) :
      (fun ω => inner ℝ (e i) (X (a, ω))) =ᵐ[P] hW.cylindricalIntegration (F a i) := by
    filter_upwards [hXAe a] with ω h
    exact (congrArg (inner ℝ (e i)) h).trans
      (hW.inner_basis_cylindricalVectorIntegral (F a) i ω)
  have hzCoord (a : A) (i : Fin (Module.finrank ℝ Y)) :
      (fun ω => inner ℝ (e i) (Z (a, ω))) =ᵐ[P] hW.cylindricalIntegration (G a i) := by
    filter_upwards [hZAe a] with ω h
    exact (congrArg (inner ℝ (e i)) h).trans
      (hW.inner_basis_cylindricalVectorIntegral (G a) i ω)
  have hInnerC (a : A) (ij : Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y)) :
      inner ℝ ((e.tensorProduct e) ij) (C a) = inner ℝ (F a ij.1) (G a ij.2) := by
    rw [← OrthonormalBasis.repr_apply_apply]
    exact repr_orthonormalTensorOfCoeffs e e _ ij
  have hProdAe (a : A) (ij : Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y)) :
      (fun ω => inner ℝ ((e.tensorProduct e) ij) (X (a, ω) ⊗ₜ[ℝ] Z (a, ω))) =ᵐ[P]
        (fun ω => hW.cylindricalIntegration (F a ij.1) ω *
          hW.cylindricalIntegration (G a ij.2) ω) := by
    filter_upwards [hxCoord a ij.1, hzCoord a ij.2] with ω hx hz
    rw [OrthonormalBasis.tensorProduct_apply', TensorProduct.inner_tmul, hx, hz]
  have hMean (a : A) : C a = ∫ ξ, X (a, ξ) ⊗ₜ[ℝ] Z (a, ξ) ∂P := by
    apply (e.tensorProduct e).repr.injective
    apply PiLp.ext
    intro ij
    change (e.tensorProduct e).repr (C a) ij =
      (e.tensorProduct e).repr (∫ ξ, X (a, ξ) ⊗ₜ[ℝ] Z (a, ξ) ∂P) ij
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, hInnerC]
    change _ = (innerSL ℝ ((e.tensorProduct e) ij)) (∫ ξ, X (a, ξ) ⊗ₜ[ℝ] Z (a, ξ) ∂P)
    rw [← ContinuousLinearMap.integral_comp_comm _ (hInt a)]
    exact (hW.integral_mul_cylindricalIntegration (F a ij.1) (G a ij.2)).symm.trans
      (integral_congr_ae (hProdAe a ij).symm)
  refine ⟨X, Z, Q, hX, hZ, hQ, hXAe, hZAe, hInt, ?_, ?_⟩
  · intro a ω
    change X (a, ω) ⊗ₜ[ℝ] Z (a, ω) - C a = _
    rw [hMean]
  · intro a ij
    filter_upwards [hProdAe a ij, hW.ae_centeredPairLp (F a ij.1) (G a ij.2)] with ω hp hpair
    rw [OrthonormalBasis.repr_apply_apply]
    change inner ℝ ((e.tensorProduct e) ij) (X (a, ω) ⊗ₜ[ℝ] Z (a, ω) - C a) = _
    rw [inner_sub_right, hp, hInnerC, hpair]

end TensorVersions


section ActualCurvatureTensor

variable {n : ℕ} {𝔤 V Ω : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}

local notation "Y" => OneFormVal 𝔤

local instance : MeasurableSpace Y := borel _
local instance : BorelSpace Y := ⟨rfl⟩
noncomputable local instance : MeasurableSpace (Y ⊗[ℝ] Y) := borel _
local instance : BorelSpace (Y ⊗[ℝ] Y) := ⟨rfl⟩

/-- The actual differentiated curvature bands give a jointly measurable
centered tensor product with the sharp fixed-time moments. -/
theorem exists_derivativeDuhamelWick_tensor_eLpNorm_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual Y} {B : ℝ → Torus2 → Y},
      IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
      ∀ {p₀ : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
        {q : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y},
        IsCovHeatKernel S.bracket T B p₀ → IsCovHeatKernelCurv S S.bracket T B q →
      ∀ (hW : IsCylindricalWiener 𝓕 P w),
      let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
      let J := ∫ t in 0..T, ⨆ z : Torus2, ‖curvature S (B t) z 0 1‖
      let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
      let U := ∫ t in 0..T, Real.sqrt t * (⨆ z : Torus2, ‖covDivCurvature S (B t) z‖)
      ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {M N₁ N₂ : ℝ}, 0 < M → 0 < N₁ → 0 < N₂ →
        ∀ (x : Torus2) (k j : Fin 2),
        let I := Icc (0 : ℝ) T
        let ι := Fin (Module.finrank ℝ Y)
        let e := stdOrthonormalBasis ℝ Y
        let K₁ (t : I) (s : ℝ) (y : Torus2) :=
          derivativeDuhamelCurvatureKernel S B p₀ q k ρ χ ε M N₁ s y t x
        let K₂ (t : I) :=
          lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j) ρ χ ε N₂ t x
        ∃ (F G : I → ι → cylindricalIntervalClosure Y)
          (X Z : I × Ω → Y) (Q : I × Ω → Y ⊗[ℝ] Y),
          (∀ i, Continuous (fun t => F t i)) ∧ (∀ i, Continuous (fun t => G t i)) ∧
          (∀ t i, (F t i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
              (fun z => (K₁ t z.1 z.2).adjoint (e i))) ∧
          (∀ t i, (G t i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
              (fun z => (K₂ t z.1 z.2).adjoint (e i))) ∧
          Measurable X ∧ Measurable Z ∧ Measurable Q ∧
          (∀ t, (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F t)) ∧
          (∀ t, (fun ω => Z (t, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (G t)) ∧
          (∀ t, Integrable (fun ω => X (t, ω) ⊗ₜ[ℝ] Z (t, ω)) P) ∧
          (∀ t ω, Q (t, ω) = X (t, ω) ⊗ₜ[ℝ] Z (t, ω) -
            ∫ ξ, X (t, ξ) ⊗ₜ[ℝ] Z (t, ξ) ∂P) ∧
          (∀ t ij, (fun ω => (e.tensorProduct e).repr (Q (t, ω)) ij) =ᵐ[P]
            hW.centeredPairLp (F t ij.1) (G t ij.2)) ∧
          ∀ t {p : ℝ}, 1 ≤ p →
            MemLp (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ∧
            eLpNorm (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ≤
              (Module.finrank ℝ Y ^ 2 : ℕ) *
                ENNReal.ofReal (C * p * (Real.exp (3 * L * J) * (1 + L * W) * (1 + L * U)) *
                  (N₂ / max M N₁)) := by
  obtain ⟨C, hC, hBound⟩ := exists_lagLocalized_derivativeDuhamel_wick_eLpNorm_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V) (P := P) (𝓕 := 𝓕) (w := w)
  refine ⟨C, hC, ?_⟩
  intro S κ T A₀ B hI hκ hT p₀ q hp₀ hq hW L J W U
    ρ χ hρ hSmooth hχ hSupp ε M N₁ N₂ hM hN₁ hN₂ x k j I ι e K₁ K₂
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hA (i : ι) : ∃ a : I → cylindricalIntervalClosure Y, Continuous a ∧
      ∀ t, (a t : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
          (fun z => (K₁ t z.1 z.2).adjoint (e i)) := by
    obtain ⟨a, _, ha, _, hr, _⟩ := hI.exists_continuous_derivativeDuhamelWick_inputs
      hκ hT hp₀ hq hρ hSmooth hχ hSupp ε hM hN₁ hN₂ x k j (e i) 0
    exact ⟨a, ha, hr⟩
  have hB (i : ι) : ∃ b : I → cylindricalIntervalClosure Y, Continuous b ∧
      ∀ t, (b t : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
          (fun z => (K₂ t z.1 z.2).adjoint (e i)) := by
    obtain ⟨_, b, _, hb, _, hr⟩ := hI.exists_continuous_derivativeDuhamelWick_inputs
      hκ hT hp₀ hq hρ hSmooth hχ hSupp ε hM hN₁ hN₂ x k j 0 (e i)
    exact ⟨b, hb, hr⟩
  choose a ha haRow using hA
  choose b hb hbRow using hB
  let F (t : I) (i : ι) := a i t
  let G (t : I) (i : ι) := b i t
  obtain ⟨X, Z, Q, hX, hZ, hQ, hXAe, hZAe, hProdInt, hCenter, hCoords⟩ :=
    hW.exists_measurable_tensorWick_family_of_continuous F G ha hb
  refine ⟨F, G, X, Z, Q, ha, hb, fun t i => haRow i t, fun t i => hbRow i t,
    hX, hZ, hQ, hXAe, hZAe, hProdInt, hCenter, hCoords, ?_⟩
  intro t p hp
  let c (ij : ι × ι) (ω : Ω) := (e.tensorProduct e).repr (Q (t, ω)) ij
  let Qbound := ENNReal.ofReal (C * p * (Real.exp (3 * L * J) * (1 + L * W) * (1 + L * U)) *
    (N₂ / max M N₁))
  have hCoord (ij : ι × ι) : MemLp (c ij) (ENNReal.ofReal p) P ∧
      eLpNorm (c ij) (ENNReal.ofReal p) P ≤ Qbound := by
    obtain ⟨f, g, hf, hg, hm⟩ := hBound S hI hκ hT hp₀ hq hW
      hρ hSmooth hχ hSupp ε hM hN₁ hN₂ t t.2 x k j (e ij.1) (e ij.2)
    have hf' : f = F t ij.1 := Subtype.ext (Lp.ext (hf.trans (haRow ij.1 t).symm))
    have hg' : g = G t ij.2 := Subtype.ext (Lp.ext (hg.trans (hbRow ij.2 t).symm))
    rw [hf', hg'] at hm
    let pair := hW.centeredPairLp (F t ij.1) (G t ij.2)
    have hPair : (pair : Ω → ℝ) =ᵐ[P]
        (fun ω => hW.cylindricalIntegration (F t ij.1) ω *
          hW.cylindricalIntegration (G t ij.2) ω -
          ∫ ξ, hW.cylindricalIntegration (F t ij.1) ξ * hW.cylindricalIntegration
            (G t ij.2) ξ ∂P) := by
      rw [hW.integral_mul_cylindricalIntegration]
      exact hW.ae_centeredPairLp (F t ij.1) (G t ij.2)
    have hc := (hCoords t ij).trans hPair
    obtain ⟨hmLp, hmNorm⟩ := hm hp
    refine ⟨MemLp.ae_eq hc.symm hmLp, ?_⟩
    rw [eLpNorm_congr_ae hc]
    simpa only [Qbound, e.norm_eq_one, mul_one] using hmNorm
  have hp₀' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hSum := memLp_eLpNorm_orthonormalTensorOfCoeffs_le hp₀' e e c
    (fun ij => (hCoord ij).1) (fun ij => (hCoord ij).2)
  have hEq : (fun ω => orthonormalTensorOfCoeffs e e (fun ij => c ij ω)) = fun ω => Q (t, ω) := by
    funext ω
    change (e.tensorProduct e).repr.symm (WithLp.toLp 2
      (fun ij => (e.tensorProduct e).repr (Q (t, ω)) ij)) = Q (t, ω)
    exact (e.tensorProduct e).repr.symm_apply_apply (Q (t, ω))
  rw [hEq] at hSum
  simpa only [ι, Fintype.card_fin, pow_two, Qbound] using hSum

end ActualCurvatureTensor


section TensorIntervalAssembly

variable {A : Type*} [MeasurableSpace A] {P : Measure A} [SFinite P]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Assemble samplewise interval integrals from finitely many jointly measurable
coordinates. The scalar versions only have to agree almost surely at each
deterministic time in the interval. -/
theorem ae_intervalIntegrable_and_intervalIntegral_orthonormalTensorOfCoeffs
    (e : OrthonormalBasis ι ℝ E) (f : OrthonormalBasis κ ℝ F) {l r : ℝ} (hlr : l ≤ r)
    (c d : ι × κ → ℝ × A → ℝ)
    (hc : ∀ ij, Measurable (c ij)) (hd : ∀ ij, Measurable (d ij))
    (hcd : ∀ ij t, t ∈ Ioc l r → (fun ω => c ij (t, ω)) =ᵐ[P] fun ω => d ij (t, ω))
    (hInt : ∀ ij, ∀ᵐ ω ∂P, IntervalIntegrable (fun t => d ij (t, ω)) volume l r) :
    ∀ᵐ ω ∂P,
      IntervalIntegrable
        (fun t => orthonormalTensorOfCoeffs e f (fun ij => c ij (t, ω))) volume l r ∧
      (∫ t in l..r, orthonormalTensorOfCoeffs e f (fun ij => c ij (t, ω))) =
        orthonormalTensorOfCoeffs e f (fun ij => ∫ t in l..r, d ij (t, ω)) := by
  let η : Measure ℝ := volume.restrict (Ioc l r)
  have hCoord (ij : ι × κ) :
      ∀ᵐ ω ∂P, IntervalIntegrable (fun t => c ij (t, ω)) volume l r ∧
        (∫ t in l..r, c ij (t, ω)) = ∫ t in l..r, d ij (t, ω) := by
    have hSec : ∀ᵐ t ∂η, ∀ᵐ ω ∂P, c ij (t, ω) = d ij (t, ω) := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := l) (b := r))]
        with t ht
      exact hcd ij t ht
    have hSwapped : ∀ᵐ ω ∂P, ∀ᵐ t ∂η, c ij (t, ω) = d ij (t, ω) :=
      (Measure.ae_ae_comm (p := fun t ω => c ij (t, ω) = d ij (t, ω))
        (measurableSet_eq_fun (hc ij) (hd ij))).1 hSec
    filter_upwards [hSwapped, hInt ij] with ω h hω
    have heq : (fun t => c ij (t, ω)) =ᵐ[η] fun t => d ij (t, ω) := h
    exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).2
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).1 hω).congr heq.symm),
      by simpa only [intervalIntegral.integral_of_le hlr] using integral_congr_ae heq⟩
  filter_upwards [ae_all_iff.2 hCoord] with ω hω
  have hs (ij : ι × κ) : Integrable (fun t => c ij (t, ω) • (e ij.1 ⊗ₜ[ℝ] f ij.2)) η :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).1 (hω ij).1).smul_const _
  let : CompleteSpace (E ⊗[ℝ] F) := FiniteDimensional.complete ℝ _
  simp_rw [orthonormalTensorOfCoeffs_eq_sum]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).2
    (integrable_finsetSum Finset.univ (fun ij _ => hs ij)), ?_⟩
  rw [intervalIntegral.integral_of_le hlr, integral_finsetSum _ (fun ij _ => hs ij)]
  apply Finset.sum_congr rfl
  intro ij _
  rw [integral_smul_const, ← intervalIntegral.integral_of_le hlr, (hω ij).2]

/-- A common scalar coordinate estimate bounds the ordinary integral of the
tensor-valued representative, with a factor given by the basis cardinalities. -/
theorem intervalIntegral_orthonormalTensorOfCoeffs_eLpNorm_le
    (e : OrthonormalBasis ι ℝ E) (f : OrthonormalBasis κ ℝ F) {l r : ℝ} (hlr : l ≤ r)
    (c d : ι × κ → ℝ × A → ℝ)
    (hc : ∀ ij, Measurable (c ij)) (hd : ∀ ij, Measurable (d ij))
    (hcd : ∀ ij t, t ∈ Ioc l r → (fun ω => c ij (t, ω)) =ᵐ[P] fun ω => d ij (t, ω))
    (hInt : ∀ ij, ∀ᵐ ω ∂P, IntervalIntegrable (fun t => d ij (t, ω)) volume l r) :
    (∀ᵐ ω ∂P, IntervalIntegrable
      (fun t => orthonormalTensorOfCoeffs e f (fun ij => c ij (t, ω))) volume l r) ∧
    ∀ {p B : ℝ≥0∞}, 1 ≤ p →
      (∀ ij, MemLp (fun ω => ∫ t in l..r, d ij (t, ω)) p P) →
      (∀ ij, eLpNorm (fun ω => ∫ t in l..r, d ij (t, ω)) p P ≤ B) →
      MemLp (fun ω => ∫ t in l..r, orthonormalTensorOfCoeffs e f (fun ij => c ij (t, ω))) p P ∧
      eLpNorm (fun ω => ∫ t in l..r, orthonormalTensorOfCoeffs e f (fun ij => c ij (t, ω))) p P ≤
        (Fintype.card ι * Fintype.card κ : ℕ) * B := by
  have hFiber := ae_intervalIntegrable_and_intervalIntegral_orthonormalTensorOfCoeffs
    e f hlr c d hc hd hcd hInt
  refine ⟨hFiber.mono (fun _ h => h.1), ?_⟩
  intro p B hp hm hB
  have hEq : (fun ω => ∫ t in l..r, orthonormalTensorOfCoeffs e f (fun ij => c ij (t, ω))) =ᵐ[P]
      fun ω => orthonormalTensorOfCoeffs e f (fun ij => ∫ t in l..r, d ij (t, ω)) :=
    hFiber.mono (fun _ h => h.2)
  obtain ⟨hm', hB'⟩ := memLp_eLpNorm_orthonormalTensorOfCoeffs_le hp e f
    (fun ij ω => ∫ t in l..r, d ij (t, ω)) hm hB
  exact ⟨MemLp.ae_eq hEq.symm hm', (eLpNorm_congr_ae hEq).le.trans hB'⟩

end TensorIntervalAssembly


section ActualCurvatureTensorInterval

variable {n : ℕ} {𝔤 V Ω : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}

local notation "Y" => OneFormVal 𝔤

local instance : MeasurableSpace Y := borel _
local instance : BorelSpace Y := ⟨rfl⟩
noncomputable local instance : MeasurableSpace (Y ⊗[ℝ] Y) := borel _
local instance : BorelSpace (Y ⊗[ℝ] Y) := ⟨rfl⟩

/-- The jointly measurable actual curvature tensor Wick product satisfies the
fixed-time and ordinary time-integrated sharp bounds at each fixed spatial point. -/
theorem exists_derivativeDuhamelWick_tensor_intervalIntegral_eLpNorm_le_fullInterval :
    ∃ C Ct : ℝ, 0 < C ∧ 0 < Ct ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual Y} {B : ℝ → Torus2 → Y},
      ∀ (hI : IsInitialClassFlow S κ T A₀ B), κ < 1 → T ≤ 1 →
      ∀ {p₀ : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
        {q : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y},
        IsCovHeatKernel S.bracket T B p₀ → IsCovHeatKernelCurv S S.bracket T B q →
      ∀ (hW : IsCylindricalWiener 𝓕 P w),
      let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
      let J := ∫ t in 0..T, ⨆ z : Torus2, ‖curvature S (B t) z 0 1‖
      let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
      let U := ∫ t in 0..T, Real.sqrt t * (⨆ z : Torus2, ‖covDivCurvature S (B t) z‖)
      ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {M N₁ N₂ : ℝ}, 0 < M → 0 < N₁ → 0 < N₂ →
        ∀ (x : Torus2) (k j : Fin 2),
        let I := Icc (0 : ℝ) T
        let ι := Fin (Module.finrank ℝ Y)
        let e := stdOrthonormalBasis ℝ Y
        let K₁ (t : I) (s : ℝ) (y : Torus2) :=
          derivativeDuhamelCurvatureKernel S B p₀ q k ρ χ ε M N₁ s y t x
        let K₂ (t : I) :=
          lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j) ρ χ ε N₂ t x
        ∃ (F G : I → ι → cylindricalIntervalClosure Y)
          (X Z : I × Ω → Y) (Q : I × Ω → Y ⊗[ℝ] Y),
          (∀ i, Continuous (fun t => F t i)) ∧ (∀ i, Continuous (fun t => G t i)) ∧
          (∀ t i, (F t i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
              (fun z => (K₁ t z.1 z.2).adjoint (e i))) ∧
          (∀ t i, (G t i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
              (fun z => (K₂ t z.1 z.2).adjoint (e i))) ∧
          Measurable X ∧ Measurable Z ∧ Measurable Q ∧
          (∀ t, (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F t)) ∧
          (∀ t, (fun ω => Z (t, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (G t)) ∧
          (∀ t, Integrable (fun ω => X (t, ω) ⊗ₜ[ℝ] Z (t, ω)) P) ∧
          (∀ t ω, Q (t, ω) = X (t, ω) ⊗ₜ[ℝ] Z (t, ω) -
            ∫ ξ, X (t, ξ) ⊗ₜ[ℝ] Z (t, ξ) ∂P) ∧
          (∀ t ij, (fun ω => (e.tensorProduct e).repr (Q (t, ω)) ij) =ᵐ[P]
            hW.centeredPairLp (F t ij.1) (G t ij.2)) ∧
          (∀ t {p : ℝ}, 1 ≤ p →
            MemLp (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ∧
            eLpNorm (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ≤
              (Module.finrank ℝ Y ^ 2 : ℕ) *
                ENNReal.ofReal (C * p * (Real.exp (3 * L * J) * (1 + L * W) * (1 + L * U)) *
                  (N₂ / max M N₁))) ∧
          ∀ {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ T →
            let f (t : ℝ) (ω : Ω) := Q (projIcc (0 : ℝ) T hI.1.1.le t, ω)
            (∀ᵐ ω ∂P, IntervalIntegrable (fun t => f t ω) volume l r) ∧
              ∀ p : ℝ, 1 ≤ p →
                MemLp (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ∧
                eLpNorm (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ≤
                  (Module.finrank ℝ Y ^ 2 : ℕ) *
                    ENNReal.ofReal (Ct * p * (Real.exp (3 * L * J) * (1 + L * W) * (1 + L * U)) *
                      (Real.sqrt (r - l) * min (Real.sqrt (r - l)) (max (min M N₁) N₂)⁻¹) *
                      (N₂ / max M N₁)) := by
  obtain ⟨C, hC, hStatic⟩ := exists_derivativeDuhamelWick_tensor_eLpNorm_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V) (P := P) (𝓕 := 𝓕) (w := w)
  obtain ⟨Ct, hCt, hTime⟩ := exists_derivativeDuhamelWick_timeIntegral_eLpNorm_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V) (P := P) (𝓕 := 𝓕) (w := w)
  refine ⟨C, Ct, hC, hCt, ?_⟩
  intro S κ T A₀ B hI hκ hT p₀ q hp₀ hq hW L J W U
    ρ χ hρ hSmooth hχ hSupp ε M N₁ N₂ hM hN₁ hN₂ x k j I ι e K₁ K₂
  obtain ⟨F, G, X, Z, Q, hF, hG, hFRow, hGRow, hX, hZ, hQ,
    hXAe, hZAe, hProdInt, hCenter, hCoords, hPoint⟩ :=
    hStatic S hI hκ hT hp₀ hq hW hρ hSmooth hχ hSupp ε hM hN₁ hN₂ x k j
  refine ⟨F, G, X, Z, Q, hF, hG, hFRow, hGRow, hX, hZ, hQ,
    hXAe, hZAe, hProdInt, hCenter, hCoords, hPoint, ?_⟩
  intro l r hl hlr hr f
  let zmap (z : ℝ × Ω) : I × Ω := (projIcc (0 : ℝ) T hI.1.1.le z.1, z.2)
  have hzmap : Measurable zmap :=
    (continuous_projIcc.measurable.comp measurable_fst).prodMk measurable_snd
  let c (ij : ι × ι) (z : ℝ × Ω) := (e.tensorProduct e).repr (Q (zmap z)) ij
  let bound (p : ℝ) := ENNReal.ofReal (Ct * p *
    (Real.exp (3 * L * J) * (1 + L * W) * (1 + L * U)) *
    (Real.sqrt (r - l) * min (Real.sqrt (r - l)) (max (min M N₁) N₂)⁻¹) *
    (N₂ / max M N₁))
  have hc (ij : ι × ι) : Measurable (c ij) := by
    simp only [c, OrthonormalBasis.repr_apply_apply]
    exact ((innerSL ℝ ((e.tensorProduct e) ij)).continuous.measurable.comp hQ).comp hzmap
  have hScalar (ij : ι × ι) : ∃ D : ℝ × Ω → ℝ, Measurable D ∧
      (∀ t, (fun ω => c ij (t, ω)) =ᵐ[P] fun ω => D (t, ω)) ∧
      (∀ᵐ ω ∂P, IntervalIntegrable (fun t => D (t, ω)) volume l r) ∧
      ∀ p : ℝ, 1 ≤ p →
        MemLp (fun ω => ∫ t in l..r, D (t, ω)) (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => ∫ t in l..r, D (t, ω)) (ENNReal.ofReal p) P ≤ bound p := by
    obtain ⟨a, b, _, _, q', _, _, _, _, hq', haRow, hbRow, _, _, _, hAe, hMoment⟩ :=
      hTime S hI hκ hT hp₀ hq hW hρ hSmooth hχ hSupp ε hM hN₁ hN₂ x k j (e ij.1) (e ij.2)
    obtain ⟨hInt, hMom⟩ := hMoment hl hlr hr
    refine ⟨q' ∘ zmap, hq'.comp hzmap, ?_, hInt, ?_⟩
    · intro t
      let t' := projIcc (0 : ℝ) T hI.1.1.le t
      have haEq : a t' = F t' ij.1 := Subtype.ext (Lp.ext ((haRow t').trans (hFRow t' ij.1).symm))
      have hbEq : b t' = G t' ij.2 := Subtype.ext (Lp.ext ((hbRow t').trans (hGRow t' ij.2).symm))
      exact (hCoords t' ij).trans (by rw [← haEq, ← hbEq]; exact (hAe t').symm)
    · intro p hp
      simpa only [bound, Function.comp_apply, zmap, e.norm_eq_one, mul_one] using hMom p hp
  choose d hd hcd hInt hMom using hScalar
  have hReconstruct (t : ℝ) (ω : Ω) :
      orthonormalTensorOfCoeffs e e (fun ij => c ij (t, ω)) = f t ω := by
    change (e.tensorProduct e).repr.symm
      (WithLp.toLp 2 (fun ij => (e.tensorProduct e).repr (Q (zmap (t, ω))) ij)) = Q (zmap (t, ω))
    exact (e.tensorProduct e).repr.symm_apply_apply (Q (zmap (t, ω)))
  obtain ⟨hIntTensor, hMomTensor⟩ := intervalIntegral_orthonormalTensorOfCoeffs_eLpNorm_le
    e e hlr c d hc hd (fun ij t _ => hcd ij t) hInt
  refine ⟨by simpa only [hReconstruct] using hIntTensor, fun p hp => ?_⟩
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  simpa only [hReconstruct, ι, Fintype.card_fin, pow_two, bound] using
    hMomTensor hp' (fun ij => (hMom ij p hp).1) (fun ij => (hMom ij p hp).2)

end ActualCurvatureTensorInterval


end YangMillsGlobal
