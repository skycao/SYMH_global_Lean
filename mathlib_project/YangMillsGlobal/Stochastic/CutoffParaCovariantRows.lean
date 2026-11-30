/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module
public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import YangMillsGlobal.Heat.LocalizedRayTransport
public import YangMillsGlobal.Heat.MixedFirstKernelGradients
public import YangMillsGlobal.Heat.ParallelTransport
public import YangMillsGlobal.Heat.TransportInverse
public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
public import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.ParametrixLeadingGradient
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalKernelPowerEnvelope
import YangMillsGlobal.Stochastic.DerivativeDuhamelBandMoments
import YangMillsGlobal.Stochastic.RhoEpsDyadicCutoffConvolution
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Three-leg covariance rows for the paracontrolled mean

The first leg maps from the intermediate point to the terminal point, the second
from the noise source to the intermediate point, and the third directly from
the noise source to the terminal point.
-/

public section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Σ₀" => InnerProductSpace.canonicalCovariantTensor E

/-- Internal (#106). The covariance contracts the two source fibers of the three-leg row. -/
@[expose] noncomputable def paraCovarianceRow (A B C : E →L[ℝ] E) : E ⊗[ℝ] E :=
  TensorProduct.mapL (A.comp B) C Σ₀

/-- Internal (#106). Expansion of the contraction in any orthonormal basis of the noise fiber. -/
theorem paraCovarianceRow_eq_sum {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (A B C : E →L[ℝ] E) :
    paraCovarianceRow A B C = ∑ a, A (B (e a)) ⊗ₜ[ℝ] C (e a) := by
  rw [paraCovarianceRow, InnerProductSpace.canonicalCovariantTensor_eq_sum E e, map_sum]
  simp only [TensorProduct.mapL_tmul, ContinuousLinearMap.comp_apply]

/-- Internal (#106). Scalar lag cutoffs factor out of the three-leg covariance. -/
theorem paraCovarianceRow_smul (a b c : ℝ) (A B C : E →L[ℝ] E) :
    paraCovarianceRow (a • A) (b • B) (c • C) = (a * b * c) • paraCovarianceRow A B C := by
  let e := stdOrthonormalBasis ℝ E
  rw [paraCovarianceRow_eq_sum e, paraCovarianceRow_eq_sum e, Finset.smul_sum]
  simp only [smul_apply, map_smul, smul_smul, TensorProduct.smul_tmul_smul, mul_comm b a]

omit [FiniteDimensional ℝ E] in
/-- Internal (#106). A time-only coefficient commutes with a terminal spatial derivative. -/
theorem paraCovDTerminalKernel_smul (C K : Torus2 → E →L[ℝ] E) (j : Fin 2) (w : ℝ)
    (x : Torus2) : covDTerminalKernel C j (fun z => w • K z) x =
      w • covDTerminalKernel C j K x := by
  have hd := deriv_fun_const_smul_field (x := (0 : ℝ)) w
    (fun t : ℝ => K (x + Pi.single j (t : AddCircle (2 * Real.pi))))
  simp only [covDTerminalKernel, torusPartial, hd, ContinuousLinearMap.comp_smul, smul_add]

private theorem mapL_covariance_eq_self (R : E ≃ₗᵢ[ℝ] E) :
    TensorProduct.mapL R.toContinuousLinearEquiv.toContinuousLinearMap
      R.toContinuousLinearEquiv.toContinuousLinearMap Σ₀ = Σ₀ := by
  let e := stdOrthonormalBasis ℝ E
  calc
    _ = ∑ a, R (e a) ⊗ₜ[ℝ] R (e a) := by
      rw [InnerProductSpace.canonicalCovariantTensor_eq_sum E e, map_sum]
      simp only [TensorProduct.mapL_tmul, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe]
    _ = Σ₀ := by
      rw [InnerProductSpace.canonicalCovariantTensor_eq_sum E (e.map R)]
      simp only [OrthonormalBasis.map_apply]

private theorem norm_paraCovarianceRow_le (A B C : E →L[ℝ] E) :
    ‖paraCovarianceRow A B C‖ ≤ (‖A‖ * ‖B‖ * ‖C‖) * ‖Σ₀‖ := by
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right
      ((TensorProduct.norm_mapL_le _ _).trans
        (mul_le_mul_of_nonneg_right (A.opNorm_comp_le B) (norm_nonneg C))) (norm_nonneg _))

private theorem norm_paraCovarianceRow_sub_le (A B C A₀ B₀ C₀ : E →L[ℝ] E) :
    ‖paraCovarianceRow A B C - paraCovarianceRow A₀ B₀ C₀‖ ≤
      (‖A - A₀‖ * ‖B‖ * ‖C‖ + ‖A₀‖ * ‖B - B₀‖ * ‖C‖ +
        ‖A₀‖ * ‖B₀‖ * ‖C - C₀‖) * ‖Σ₀‖ := by
  let e := stdOrthonormalBasis ℝ E
  have he :
      paraCovarianceRow A B C - paraCovarianceRow A₀ B₀ C₀ =
        paraCovarianceRow (A - A₀) B C + paraCovarianceRow A₀ (B - B₀) C +
          paraCovarianceRow A₀ B₀ (C - C₀) := by
    simp only [paraCovarianceRow_eq_sum e, sub_apply, map_sub,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub, Finset.sum_sub_distrib]
    abel
  rw [he, add_mul, add_mul]
  exact (norm_add_le _ _).trans <| add_le_add
    ((norm_add_le _ _).trans <| add_le_add (norm_paraCovarianceRow_le _ _ _)
      (norm_paraCovarianceRow_le _ _ _)) (norm_paraCovarianceRow_le _ _ _)

/-- Internal (#106). Replace the three actual legs by scalar multiples of their transports,
then compare the composite transport with the direct transport. The final scalar difference
allows removal of the three spatial cutoffs. -/
theorem norm_paraCovarianceRow_sub_flat_le
    (A B C P Q : E →L[ℝ] E) (R : E ≃ₗᵢ[ℝ] E) (a b c f : ℝ) :
    let R₀ := R.toContinuousLinearEquiv.toContinuousLinearMap
    ‖paraCovarianceRow A B C - f • Σ₀‖ ≤
      (‖A - a • P‖ * ‖B‖ * ‖C‖ + ‖a • P‖ * ‖B - b • Q‖ * ‖C‖ +
        ‖a • P‖ * ‖b • Q‖ * ‖C - c • R₀‖ +
        |a * b * c| * ‖P.comp Q - R₀‖ + |a * b * c - f|) * ‖Σ₀‖ := by
  let R₀ := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hR₀ : ‖R₀‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simp [R₀])
  have hscale : paraCovarianceRow (a • P) (b • Q) (c • R₀) =
      (a * b * c) • paraCovarianceRow P Q R₀ := by
    unfold paraCovarianceRow
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      TensorProduct.mapL_smul_left, TensorProduct.mapL_smul_left, TensorProduct.mapL_smul_right]
    simp only [smul_apply, smul_smul, mul_assoc]
  have hgeom : paraCovarianceRow P Q R₀ - Σ₀ =
      TensorProduct.mapL (P.comp Q - R₀) R₀ Σ₀ := by
    calc
      _ = TensorProduct.mapL (P.comp Q) R₀ Σ₀ - TensorProduct.mapL R₀ R₀ Σ₀ := by
        rw [mapL_covariance_eq_self R, paraCovarianceRow]
      _ = _ := by
        rw [← sub_add_cancel (P.comp Q) R₀, TensorProduct.mapL_add_left]
        simp only [add_sub_cancel_right, add_apply]
  have hbound : ‖paraCovarianceRow P Q R₀ - Σ₀‖ ≤ ‖P.comp Q - R₀‖ * ‖Σ₀‖ := by
    rw [hgeom]
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((TensorProduct.norm_mapL_le _ _).trans ?_) (norm_nonneg _))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hR₀ (norm_nonneg (P.comp Q - R₀))
  dsimp only
  calc
    _ = ‖(paraCovarianceRow A B C - paraCovarianceRow (a • P) (b • Q) (c • R₀)) +
        ((a * b * c) • (paraCovarianceRow P Q R₀ - Σ₀) +
          (a * b * c - f) • Σ₀)‖ := by
      rw [hscale, smul_sub, sub_smul]
      abel_nf
    _ ≤ _ := by
      rw [add_mul, add_mul, add_assoc]
      refine (norm_add_le _ _).trans (add_le_add (norm_paraCovarianceRow_sub_le ..) ?_)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbound (abs_nonneg (a * b * c))
      · rw [norm_smul, Real.norm_eq_abs]

section RayTransport

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#106). Isometric equivalence of the fibers at the endpoints of a ray. -/
@[expose] noncomputable def paraRayTransport
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s t T : ℝ}
    (hB : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc s T ×ˢ univ)) (y x : Fin 2 → ℝ) (hst : s ≤ t) (htT : t ≤ T) : E ≃ₗᵢ[ℝ] E :=
  let hlag : t - s ∈ Icc 0 (T - s) := ⟨sub_nonneg.mpr hst, sub_le_sub_right htT s⟩
  let P := transportAlongRay act hSkew hB y (t - s) (x - y) 1
  let f : E →ₗᵢ[ℝ] E :=
    { P.toLinearMap with
      norm_map' := norm_transportAlongRay_apply act hSkew hB y (x - y) hlag ⟨zero_le_one, le_rfl⟩ }
  LinearIsometryEquiv.ofSurjective f
    ((LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp f.injective)

/-- Internal (#106). The isometric ray and the continuous linear ray agree as operators. -/
theorem paraRayTransport_toContinuousLinearMap
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s t T : ℝ}
    (hB : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc s T ×ˢ univ)) (y x : Fin 2 → ℝ) (hst : s ≤ t) (htT : t ≤ T) :
    (paraRayTransport act hSkew hB y x hst htT).toContinuousLinearEquiv.toContinuousLinearMap =
      transportAlongRay act hSkew hB y (t - s) (x - y) 1 := by
  ext
  rfl

/-- Internal (#106). Three-leg comparison on a lifted triangle. The logarithmic time
dependence and the last-edge displacement are controlled by the weighted curvature norm. -/
theorem exists_enorm_paraCovarianceRow_sub_flat_le_on_triangle
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Z u, act (S.bracket X Z) u = act X (act Z u) - act Z (act X u)) :
    ∃ K > (0 : ℝ), ∀ {s r t T α : ℝ} (hs : 0 < s) (hsr : s < r) (_hrt : r < t)
      (_htT : t ≤ T) (_hα : α ∈ Icc (0 : ℝ) 1)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
      (y z x : Fin 2 → ℝ),
      ‖x - y‖ ≤ (1 / 10 : ℝ) → ‖z - y‖ ≤ (1 / 10 : ℝ) → ‖x - z‖ ≤ (1 / 10 : ℝ) →
      ∀ (A₁ A₂ A₃ : E →L[ℝ] E) (a b c f : ℝ),
      let hsB := hB.1.continuousOn.mono
        (prod_mono (show Icc s T ⊆ Ioc 0 T from fun _ h => ⟨hs.trans_le h.1, h.2⟩)
          Subset.rfl)
      let hrB := hB.1.continuousOn.mono
        (prod_mono (show Icc r T ⊆ Ioc 0 T from fun _ h => ⟨(hs.trans hsr).trans_le h.1, h.2⟩)
          Subset.rfl)
      let P := transportAlongRay act hSkew hrB z (t - r) (x - z) 1
      let Q := transportAlongRay act hSkew hsB y (r - s) (z - y) 1
      let R := transportAlongRay act hSkew hsB y (t - s) (x - y) 1
      let d := max ‖x - y‖ ‖z - y‖
      let F := fun u w i j => u ^ (-(1 - α) / 2) • curvature S (B u) w i j
      ‖paraCovarianceRow A₁ A₂ A₃ - f • Σ₀‖ₑ ≤
        (ENNReal.ofReal (‖A₁ - a • P‖ * ‖A₂‖ * ‖A₃‖ + ‖a • P‖ * ‖A₂ - b • Q‖ * ‖A₃‖ +
          ‖a • P‖ * ‖b • Q‖ * ‖A₃ - c • R‖ + |a * b * c - f|) +
          ENNReal.ofReal (|a * b * c| * (K * s ^ (-α / 2) *
            (d * Real.log ((t - s) / (r - s)) +
              ‖x - z‖ * (1 + d / Real.sqrt (t - r))))) * curvNorm S B F 0 T 1) * ‖Σ₀‖ₑ := by
  obtain ⟨K, hK, hTriangle⟩ :=
    exists_norm_transportAlongRay_triangle_defect_le S act hSkew hLie
  refine ⟨K, hK, ?_⟩
  intro s r t T α hs hsr hrt htT hα B hB y z x hxy hzy hxz A₁ A₂ A₃ a b c f
    hsB hrB P Q R d F
  let R₀ := paraRayTransport act hSkew hsB y x (hsr.trans hrt).le htT
  have hR : R₀.toContinuousLinearEquiv.toContinuousLinearMap = R :=
    paraRayTransport_toContinuousLinearMap ..
  have h := norm_paraCovarianceRow_sub_flat_le A₁ A₂ A₃ P Q R₀ a b c f
  dsimp only at h
  rw [hR, add_right_comm _ (|a * b * c| * _)] at h
  have hTriangle' : ENNReal.ofReal ‖P.comp Q - R‖ ≤
      ENNReal.ofReal (K * s ^ (-α / 2) *
        (d * Real.log ((t - s) / (r - s)) +
          ‖x - z‖ * (1 + d / Real.sqrt (t - r)))) * curvNorm S B F 0 T 1 := by
    rw [norm_sub_rev]
    exact hTriangle hs hsr hrt htT hα hB y z x hxy hzy hxz
  simp only [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _)]
  refine mul_le_mul' (add_le_add le_rfl ?_) le_rfl
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hTriangle' (zero_le (a := ENNReal.ofReal |a * b * c|))

end RayTransport

section NoiseSpace

variable {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#106). For the actual block-diagonal kernels, the two contractions
are the embedded connection and Higgs covariance rows. -/
theorem paraCovarianceRow_yEndSum
    (A₁ A₂ A₃ : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (B₁ B₂ B₃ : V →L[ℝ] V) :
    paraCovarianceRow (yEndSum A₁ B₁) (yEndSum A₂ B₂) (yEndSum A₃ B₃) =
      TensorProduct.mapL (yInl (V := V)) yInl (paraCovarianceRow A₁ A₂ A₃) +
      TensorProduct.mapL (yInr (𝔤 := 𝔤)) yInr (paraCovarianceRow B₁ B₂ B₃) := by
  let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
  let f := stdOrthonormalBasis ℝ V
  have h₁ (A : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (B : V →L[ℝ] V) (u : OneFormVal 𝔤) :
      yEndSum A B (yInl u) = (yInl (V := V)) (A u) := by
    change WithLp.toLp 2 (A u, B 0) = WithLp.toLp 2 (A u, 0)
    rw [map_zero]
  have h₂ (A : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (B : V →L[ℝ] V) (v : V) :
      yEndSum A B (yInr v) = (yInr (𝔤 := 𝔤)) (B v) := by
    change WithLp.toLp 2 (A 0, B v) = WithLp.toLp 2 (0, B v)
    rw [map_zero]
  rw [paraCovarianceRow_eq_sum (e.prod f), Fintype.sum_sum_type,
    paraCovarianceRow_eq_sum e, paraCovarianceRow_eq_sum f, map_sum, map_sum]
  simp only [OrthonormalBasis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    TensorProduct.mapL_tmul]
  change (∑ j, yEndSum A₁ B₁ (yEndSum A₂ B₂ (yInl (e j))) ⊗ₜ[ℝ] yEndSum A₃ B₃ (yInl (e j))) +
      (∑ j, yEndSum A₁ B₁ (yEndSum A₂ B₂ (yInr (f j))) ⊗ₜ[ℝ] yEndSum A₃ B₃ (yInr (f j))) = _
  simp only [h₁, h₂]

end NoiseSpace

section TerminalGradient

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#106). Operator-norm form of the curvature-free terminal-gradient
parametrix, with the uncut ray in the leading term. The scalar amplitude includes
the chart cutoff. This applies to the Duhamel leg using the action on the noise fiber. -/
theorem exists_norm_paraTerminalGradient_sub_ray_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Z u, act (S.bracket X Z) u = act X (act Z u) - act Z (act X u))
    {c : ℝ} (hc : 0 < c) {φ : (Fin 2 → ℝ) → ℝ}
    (hφs : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ : tsupport φ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ z, ‖z‖ < c → φ z = 1) (hφ₁ : ∀ z, |φ z| ≤ 1) :
    ∃ K > (0 : ℝ), ∀ {s t T α L : ℝ} (hs : 0 < s) (_hst : s < t) (_ht : t ≤ T)
      (_hT : T ≤ 1) (_hα : α ∈ Icc (0 : ℝ) 1) (_hL : 1 ≤ L)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
      (_hNorm : (ENNReal.ofReal (T ^ ((1 - α) / 2)) *
        curvNorm S B (fun r x i j => r ^ (-(1 - α) / 2) • curvature S (B r) x i j) 0 T 1) ^ 2 ≤
          ENNReal.ofReal L)
      {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (_hp : IsCovHeatKernel act T B p)
      {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
      (_hψφ : ∀ᶠ z in 𝓝ˢ (tsupport φ), ψ z = 1)
      (j : Fin 2) (y : Fin 2 → ℝ) (x : Torus2),
      let hsB := hB.1.continuousOn.mono
        (prod_mono (show Icc s T ⊆ Ioc 0 T from fun _ h => ⟨hs.trans_le h.1, h.2⟩)
          Subset.rfl)
      let τ := t - s
      let δ := centredCellLift y x - y
      let R := transportAlongRay act hSkew hsB y τ δ 1
      let A := ∫ r in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
      let G := Real.sqrt (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2)
      let N := L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α + (A + G) * Real.sqrt τ
      let M := (curvNorm S B (fun r => curvature S (B r)) s t 0).toReal
      ‖covDTerminalKernel (kernelConnection act (B t) j) j (p s (torusProj y) t) x -
          (torusPartial j (torusHeatKernel τ) (x - torusProj y) * φ δ) • R‖ ≤
        K * (1 + M) * Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) *
          (N / (τ * Real.sqrt τ)) := by
  obtain ⟨C, hC, hBound⟩ :=
    exists_norm_covD_isCovHeatKernel_sub_leading_le_strongerCurvNorm
      (E := E) hc hφs hφ hNear hφ₁ S
  have hLie' (X Z : 𝔤) :
      act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Z) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Z) -
          (act.toContinuousBilinearMap Z).comp (act.toContinuousBilinearMap X) :=
    ContinuousLinearMap.ext (hLie X Z)
  refine ⟨C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3, by positivity, ?_⟩
  intro s t T α L hs hst ht hT hα hL B hB hNorm p hp ψ hψ ρ hρ hψρ hψφ j y x hsB
    τ δ R A G N M
  have hp₁ : ContDiff ℝ 1 (p s (torusProj y) t ∘ torusProj) :=
    (hp.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  let a := torusPartial j (torusHeatKernel τ) (x - torusProj y) * φ δ
  have hErr : ∀ u : E,
      ‖(covDTerminalKernel (kernelConnection act (B t) j) j (p s (torusProj y) t) x -
          a • R) u‖ ≤
        (C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 * (1 + M) *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) * (N / (τ * Real.sqrt τ))) * ‖u‖ := by
    intro u
    have he := hBound act hSkew hLie' hs hst ht hT hα hL hB hNorm hp y u hψ hρ hψρ hψφ j x
    dsimp only at he
    change ‖covD act (B t) j (fun z => p s (torusProj y) t z u) x -
      a • (ψ δ • R u)‖ ≤ _ at he
    have hφψ : a • (ψ δ • R u) = a • R u := by
      by_cases hδ : δ ∈ tsupport φ
      · rw [(hψφ.filter_mono (nhds_le_nhdsSet hδ)).self_of_nhds, one_smul]
      · have h₀ : φ δ = 0 := Function.notMem_support.mp (fun h => hδ (subset_tsupport _ h))
        simp only [a, h₀, mul_zero, zero_smul]
    rw [hφψ] at he
    rw [sub_apply, smul_apply, covDTerminalKernel_apply _ hp₁]
    change ‖covD act (B t) j (fun z => p s (torusProj y) t z u) x - a • R u‖ ≤ _
    have reorder (a b c d : ℝ) : a * b * c * d = a * c * d * b := by ring
    exact he.trans_eq (reorder _ _ _ _)
  have hA : 0 ≤ A :=
    intervalIntegral.integral_nonneg_of_forall hst.le fun _ =>
      Real.iSup_nonneg fun _ => norm_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hτ : 0 < τ := sub_pos.mpr hst
  have hTpos : 0 < T := hs.trans (hst.trans_le ht)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) hErr

end TerminalGradient

private theorem para_mul_exp_neg_half_le {Q c : ℝ} (hc : 0 < c) :
    Q * Real.exp (-c * Q / 2) ≤ 2 / c := by
  let w := Real.exp (-c * Q / 2)
  have h := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (c * Q / 2))
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-c * Q / 2))
  have hInv : Real.exp (c * Q / 2) * w = 1 := by
    dsimp only [w]
    rw [← Real.exp_add, show c * Q / 2 + -c * Q / 2 = 0 by ring, Real.exp_zero]
  change c * Q / 2 * w ≤ Real.exp (c * Q / 2) * w at h'
  rw [hInv] at h'
  apply (le_div_iff₀ hc).mpr
  nlinarith only [h']

/-- Internal (#106). After multiplication by the three flat Gaussians, the triangle
factor costs a square root of the total lag and an arbitrarily small lag ratio. -/
theorem paraTriangle_geometry_mul_gaussian_le {a b c η : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hη : 0 < η)
    (x y z : Fin 2 → ℝ) :
    let d := max ‖x - y‖ ‖z - y‖
    let Q := ‖x - y‖ ^ 2 / (a + b) + ‖z - y‖ ^ 2 / b + ‖x - z‖ ^ 2 / a
    (d * Real.log ((a + b) / b) + ‖x - z‖ * (1 + d / Real.sqrt a)) *
        Real.exp (-c * Q) ≤
      ((1 + 2 / c) * (1 + 1 / η) + 2 / c) * Real.sqrt (a + b) *
        ((a + b) / b) ^ η * Real.exp (-c * Q / 2) := by
  intro d Q
  let D := a + b
  let R := Real.sqrt Q
  let U := (D / b) ^ η
  let J := Real.log (D / b)
  let w := Real.exp (-c * Q / 2)
  have hD : 0 < D := add_pos ha hb
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have h₁ : 0 ≤ ‖x - y‖ ^ 2 / D := by positivity
  have h₂ : 0 ≤ ‖z - y‖ ^ 2 / b := by positivity
  have h₃ : 0 ≤ ‖x - z‖ ^ 2 / a := by positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR₂ : R ^ 2 = Q := Real.sq_sqrt hQ
  have hRatio : 1 ≤ D / b := (le_div_iff₀ hb).mpr (by dsimp only [D]; linarith)
  have hU : 1 ≤ U := Real.one_le_rpow hRatio hη.le
  have hJ : 0 ≤ J := Real.log_nonneg hRatio
  have hJbound : J ≤ U / η := Real.log_le_rpow_div (by positivity) hη
  have hJ₁ : J + 1 ≤ (1 + 1 / η) * U := by
    calc
      _ ≤ U / η + U := add_le_add hJbound hU
      _ = _ := by ring
  have hrad {l u : ℝ} (hl : 0 < l) (hu : 0 ≤ u) (h : u ^ 2 / l ≤ Q) :
      u ≤ Real.sqrt l * R := by
    apply (sq_le_sq₀ hu (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hl.le, hR₂, mul_comm]
    exact (div_le_iff₀ hl).mp h
  have hxy : ‖x - y‖ ≤ Real.sqrt D * R :=
    hrad hD (norm_nonneg _) (by dsimp only [Q, D] at h₁ ⊢; linarith only [h₂, h₃])
  have hzy : ‖z - y‖ ≤ Real.sqrt D * R :=
    (hrad hb (norm_nonneg _) (by dsimp only [Q, D] at h₁ ⊢; linarith only [h₁, h₃])).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by dsimp only [D]; linarith)) hR)
  have hd : d ≤ Real.sqrt D * R := max_le hxy hzy
  have hxz : ‖x - z‖ ≤ Real.sqrt a * R :=
    hrad ha (norm_nonneg _) (by dsimp only [Q, D] at h₁ ⊢; linarith only [h₁, h₂])
  have hLast : ‖x - z‖ * (1 + d / Real.sqrt a) ≤ Real.sqrt D * (R + R ^ 2) := by
    calc
      _ = ‖x - z‖ + ‖x - z‖ / Real.sqrt a * d := by ring
      _ ≤ Real.sqrt D * R + R * (Real.sqrt D * R) := by
        refine add_le_add (hxz.trans (mul_le_mul_of_nonneg_right ?_ hR)) ?_
        · exact Real.sqrt_le_sqrt (by dsimp only [D]; linarith)
        · exact mul_le_mul ((div_le_iff₀ (Real.sqrt_pos.2 ha)).mpr (by simpa only [mul_comm] using
            hxz)) hd (by dsimp only [d]; positivity) hR
      _ = _ := by ring
  have hw : 0 ≤ w := Real.exp_nonneg _
  have hw₁ : w ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hQ)
      (by norm_num))
  have hQw : Q * w ≤ 2 / c := para_mul_exp_neg_half_le hc
  have hRw : R * w ≤ 1 + 2 / c :=
    calc
      _ ≤ (1 + R ^ 2) * w :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (R - 1)]) hw
      _ ≤ _ := by rw [add_mul, one_mul, hR₂]; exact add_le_add hw₁ hQw
  have hE : Real.exp (-c * Q) = w * w := by
    dsimp only [w]
    rw [← Real.exp_add]
    congr 1
    ring
  change (d * J + ‖x - z‖ * (1 + d / Real.sqrt a)) * Real.exp (-c * Q) ≤
    _ * Real.sqrt D * U * w
  rw [hE, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hw
  calc
    _ ≤ (Real.sqrt D * R * J + Real.sqrt D * (R + R ^ 2)) * w :=
      mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hd hJ) hLast) hw
    _ = Real.sqrt D * ((R * w) * (J + 1) + Q * w) := by rw [← hR₂]; ring
    _ ≤ Real.sqrt D * ((1 + 2 / c) * ((1 + 1 / η) * U) + (2 / c) * U) := by
      refine mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hRw hJ₁ (by positivity) (by positivity)) ?_) (Real.sqrt_nonneg _)
      exact hQw.trans (le_mul_of_one_le_right (by positivity) hU)
    _ = _ := by ring

/-- Internal (#106). Removing the three spatial cutoffs loses at most one lag after
weakening the product Gaussian. A separated edge supplies that lag. -/
theorem paraSpatialCutoff_error_mul_gaussian_le {τ c r : ℝ}
    (hτ : 0 < τ) (hc : 0 < c) (hr : 0 < r)
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : ∀ x, φ x ∈ Icc 0 1)
    (hNear : ∀ x, ‖x‖ < r → φ x = 1)
    (v : Fin 3 → (Fin 2 → ℝ)) (lag : Fin 3 → ℝ)
    (hLag : ∀ j, lag j ∈ Ioc 0 τ) :
    let Q := ∑ j, ‖v j‖ ^ 2 / lag j
    |(∏ j, φ (v j)) - 1| * Real.exp (-c * Q) ≤
      (2 / (c * r ^ 2)) * τ * Real.exp (-c * Q / 2) := by
  intro Q
  let w := Real.exp (-c * Q / 2)
  by_cases h : ∀ j, ‖v j‖ < r
  · simp only [hNear _ (h _), Finset.prod_const_one, sub_self, abs_zero, zero_mul]
    positivity
  obtain ⟨j, hj⟩ := not_forall.mp h
  have hQ₀ (i : Fin 3) : 0 ≤ ‖v i‖ ^ 2 / lag i := div_nonneg (sq_nonneg _) (hLag i).1.le
  have hsep : r ^ 2 / τ ≤ Q := by
    calc
      _ ≤ ‖v j‖ ^ 2 / τ :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.le (le_of_not_gt hj) 2) hτ.le
      _ ≤ ‖v j‖ ^ 2 / lag j :=
        div_le_div_of_nonneg_left (sq_nonneg _) (hLag j).1 (hLag j).2
      _ ≤ Q := Finset.single_le_sum (fun i _ => hQ₀ i) (Finset.mem_univ j)
  have hP₀ : 0 ≤ ∏ i, φ (v i) := Finset.prod_nonneg fun i _ => (hφ _).1
  have hP₁ : ∏ i, φ (v i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => (hφ _).1) (fun i _ => (hφ _).2)
  have hP : |(∏ i, φ (v i)) - 1| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hP₁)]
    linarith
  have hw : 0 ≤ w := Real.exp_nonneg _
  have hwτ : w ≤ (2 / (c * r ^ 2)) * τ := by
    have h := (mul_le_mul_of_nonneg_right hsep hw).trans (para_mul_exp_neg_half_le hc)
    have h' := (div_le_iff₀ hτ).mp (by simpa only [div_mul_eq_mul_div] using h)
    calc
      w ≤ ((2 / c) * τ) / (r ^ 2) :=
        (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by simpa only [mul_comm w] using h')
      _ = _ := by ring
  have hE : Real.exp (-c * Q) = w * w := by
    dsimp only [w]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hE]
  exact (mul_le_of_le_one_left (mul_nonneg hw hw) hP).trans
    (mul_le_mul_of_nonneg_right hwτ hw)

/-- Internal (#106). The low scale pays for the inverse horizon power in a band
estimate. A rate loss of (N^b) is allowed if the time norm supplies (T^{b/2}). -/
theorem paraBand_highestScale_time_le {T N a b ℓ : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1 / 128) (hN : lowDyadicScale T ≤ N)
    (hab : b ≤ a) (hℓ : b / 2 ≤ ℓ) :
    T ^ ℓ * T ^ (-a / 2) * N ^ (-(a - b)) ≤ (128 : ℝ) ^ ((a - b) / 2) := by
  have hscale := rpow_neg_le_of_isGreatest_lowScale_le hT
    (isGreatest_lowDyadicScale hT hT₁) (sub_nonneg.mpr hab) hN
  calc
    _ ≤ T ^ ℓ * T ^ (-a / 2) * (128 * T) ^ ((a - b) / 2) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = (128 : ℝ) ^ ((a - b) / 2) * T ^ (ℓ - b / 2) := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (128 : ℝ)) hT.le]
      calc
        _ = (128 : ℝ) ^ ((a - b) / 2) *
            ((T ^ ℓ * T ^ (-a / 2)) * T ^ ((a - b) / 2)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hT, ← Real.rpow_add hT]
          congr 2
          ring
    _ ≤ _ := by
      apply mul_le_of_le_one_right (by positivity)
      exact Real.rpow_le_one hT.le (hT₁.trans (by norm_num)) (sub_nonneg.mpr hℓ)

/-- Internal (#106). The intermediate-time envelope after the two spatial integrals
have supplied one lag each. -/
@[expose] noncomputable def paraBandIntermediateWeight (χ : ℝ → ℝ) (K N s t r : ℝ) : ℝ :=
  dyadicCutoffN χ K (t - r) * dyadicCutoffN χ N (r - s) * (t - r) ^ (-(1 / 2 : ℝ))

/-- Internal (#106). The envelope is a.e. strongly measurable on the open lag interval. -/
theorem aestronglyMeasurable_paraBandIntermediateWeight {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (K N s t : ℝ) :
    AEStronglyMeasurable (paraBandIntermediateWeight χ K N s t) (volume.restrict (Ioo s t)) := by
  have ht : Continuous (fun r : ℝ => t - r) := continuous_const.sub continuous_id
  have hs : Continuous (fun r : ℝ => r - s) := continuous_id.sub continuous_const
  have hK := (continuous_dyadicCutoffN hχ K).comp ht
  have hN := (continuous_dyadicCutoffN hχ N).comp hs
  have hp : ContinuousOn (fun r => (t - r) ^ (-(1 / 2 : ℝ))) (Ioo s t) :=
    ht.continuousOn.rpow_const fun _ hr => Or.inl (sub_pos.mpr hr.2).ne'
  exact ((hK.mul hN).continuousOn.mul hp).aestronglyMeasurable measurableSet_Ioo

private theorem paraBandIntermediateWeight_bounds {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) {K N s t r : ℝ} (hK : 0 < K) (hr : r ∈ Ioo s t) :
    paraBandIntermediateWeight χ K N s t r ∈ Icc 0 (4 * K) ∧
      (r ∉ duhamelLagWindow K N s t → paraBandIntermediateWeight χ K N s t r = 0) := by
  let a := dyadicCutoffN χ K (t - r)
  let b := dyadicCutoffN χ N (r - s)
  have ha := dyadicCutoffN_mem_Icc hχ K (t - r)
  have hb := dyadicCutoffN_mem_Icc hχ N (r - s)
  have hlag := sub_pos.mpr hr.2
  change a * b * (t - r) ^ (-(1 / 2 : ℝ)) ∈ Icc 0 (4 * K) ∧
    (r ∉ duhamelLagWindow K N s t → a * b * (t - r) ^ (-(1 / 2 : ℝ)) = 0)
  by_cases ha₀ : a = 0
  · simp [ha₀, hK.le]
  by_cases hb₀ : b = 0
  · simp [hb₀, hK.le]
  have harg := hχ.2.2.1 (Function.mem_support.mpr ha₀)
  have harg' := hχ.2.2.1 (Function.mem_support.mpr hb₀)
  have hmem : r ∈ duhamelLagWindow K N s t := ⟨harg, harg'⟩
  have hLag : 1 / (16 * K ^ 2) ≤ t - r := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    have hl : (1 / 16 : ℝ) ≤ K ^ 2 * (t - r) := harg.1
    linarith only [hl]
  have hRoot : 1 / (4 * K) ≤ Real.sqrt (t - r) := by
    refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt hLag)
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, show (16 : ℝ) * K ^ 2 = (4 * K) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hpow : (t - r) ^ (-(1 / 2 : ℝ)) ≤ 4 * K := by
    rw [Real.rpow_neg hlag.le, ← Real.sqrt_eq_rpow]
    simpa only [one_div, inv_inv] using inv_anti₀ (by positivity) hRoot
  have hpow₀ := Real.rpow_nonneg hlag.le (-(1 / 2 : ℝ))
  have hab : a * b ≤ 1 := (mul_le_of_le_one_right ha.1 hb.2).trans ha.2
  exact ⟨⟨mul_nonneg (mul_nonneg ha.1 hb.1) hpow₀,
    (mul_le_of_le_one_left hpow₀ hab).trans hpow⟩,
    fun h => (h hmem).elim⟩

/-- Internal (#106). Pointwise integrability of the intermediate-time envelope. -/
theorem integrableOn_paraBandIntermediateWeight {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K : ℝ} (hK : 0 < K) (N s t : ℝ) :
    IntegrableOn (paraBandIntermediateWeight χ K N s t) (Ioo s t) := by
  exact (integrable_const (4 * K)).mono'
    (aestronglyMeasurable_paraBandIntermediateWeight hχ K N s t)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => by
      obtain ⟨h, _⟩ := paraBandIntermediateWeight_bounds hχ hK hr (N := N)
      exact (Real.norm_of_nonneg h.1).trans_le h.2)

/-- Internal (#106). The band intersection has the narrower time width, while
the derivative on the Duhamel leg costs one power of its band. -/
theorem integral_paraBandIntermediateWeight_le {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K N : ℝ} (hK : 0 < K) (hN : 0 < N) (s t : ℝ) :
    (∫ r in Ioo s t, paraBandIntermediateWeight χ K N s t r) ≤
      64 * K * (max K N ^ 2)⁻¹ := by
  let D := Ioo s t ∩ duhamelLagWindow K N s t
  have hD : MeasurableSet D := measurableSet_Ioo.inter (measurableSet_duhamelLagWindow K N s t)
  have hsub : D ⊆ Ioo s t := inter_subset_left
  have hμ : volume D ≤ ENNReal.ofReal (16 * (max K N ^ 2)⁻¹) :=
    (measure_mono inter_subset_right).trans (volume_duhamelLagWindow_le hK hN)
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμ.trans_lt ENNReal.ofReal_lt_top⟩
  have hInt := integrableOn_paraBandIntermediateWeight hχ hK N s t
  calc
    _ = ∫ r in D, paraBandIntermediateWeight χ K N s t r := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub fun r hr => ?_
      exact (paraBandIntermediateWeight_bounds hχ hK hr.1).2 (fun h => hr.2 ⟨hr.1, h⟩)
    _ ≤ ∫ _ in D, 4 * K :=
      setIntegral_mono_on (hInt.mono_set hsub) (integrable_const _) hD fun _ hr =>
        (paraBandIntermediateWeight_bounds hχ hK hr.1).1.2
    _ = (volume D).toReal * (4 * K) := by rw [setIntegral_const]; rfl
    _ ≤ (16 * (max K N ^ 2)⁻¹) * (4 * K) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    _ = _ := by ring

/-- Internal (#106). The remaining source-time weight after integrating the intermediate
time and spatial variables. -/
@[expose] noncomputable def paraBandSourceWeight (χ : ℝ → ℝ) (L α t s : ℝ) : ℝ :=
  dyadicCutoffN χ L (t - s) * s ^ (-α) * (t - s) ^ (-1 - α)

/-- Internal (#106). The source-time weight is a.e. strongly measurable. -/
theorem aestronglyMeasurable_paraBandSourceWeight {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (L α t : ℝ) :
    AEStronglyMeasurable (paraBandSourceWeight χ L α t) (volume.restrict (Ioo 0 t)) := by
  unfold paraBandSourceWeight
  exact (((continuous_dyadicCutoffN hχ L).measurable.comp
    (measurable_const.sub measurable_id)).mul (measurable_id.pow_const _)
      |>.mul ((measurable_const.sub measurable_id).pow_const _)).aestronglyMeasurable

private theorem paraBandSourceWeight_bounds {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {L α t s : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (hs : s ∈ Ioo 0 t) :
    paraBandSourceWeight χ L α t s ∈ Icc 0 ((16 * L ^ 2) ^ (1 + α) * s ^ (-α)) ∧
      (s < t - 16 / L ^ 2 → paraBandSourceWeight χ L α t s = 0) := by
  let w := dyadicCutoffN χ L (t - s)
  let a := 16 * L ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  change w * s ^ (-α) * (t - s) ^ (-1 - α) ∈ Icc 0 (a ^ (1 + α) * s ^ (-α)) ∧
    (s < t - 16 / L ^ 2 → w * s ^ (-α) * (t - s) ^ (-1 - α) = 0)
  by_cases h : w = 0
  · refine ⟨⟨by simp [h], ?_⟩, fun _ => by simp [h]⟩
    rw [h, zero_mul, zero_mul]
    exact mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hs.1.le _)
  have hlag : t - s ∈ Icc a⁻¹ (16 / L ^ 2) := by
    obtain ⟨hl, hu⟩ := hχ.2.2.1 (Function.mem_support.mpr h)
    change (1 / 16 : ℝ) ≤ L ^ 2 * (t - s) at hl
    change L ^ 2 * (t - s) ≤ 16 at hu
    refine ⟨?_, (le_div_iff₀ (sq_pos_of_pos hL)).mpr (by rwa [mul_comm])⟩
    rw [← one_div, div_le_iff₀ ha]
    dsimp only [a]
    linarith only [hl]
  have hP : (t - s) ^ (-1 - α) ≤ a ^ (1 + α) := by
    have he : -1 - α = -(1 + α) := by ring
    calc
      _ ≤ a⁻¹ ^ (-1 - α) :=
        Real.rpow_le_rpow_of_nonpos (inv_pos.mpr ha) hlag.1 (by linarith)
      _ = _ := by rw [he, Real.rpow_neg (inv_nonneg.mpr ha.le), Real.inv_rpow ha.le, inv_inv]
  have hW : w ∈ Icc 0 1 := dyadicCutoffN_mem_Icc hχ L (t - s)
  have he₀ : 0 ≤ (t - s) ^ (-1 - α) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
  have hs₀ : 0 ≤ s ^ (-α) := Real.rpow_nonneg hs.1.le _
  refine ⟨⟨mul_nonneg (mul_nonneg hW.1 hs₀) he₀, ?_⟩, fun hlt => ?_⟩
  · calc
      _ ≤ s ^ (-α) * (t - s) ^ (-1 - α) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hs₀ hW.2) he₀
      _ ≤ s ^ (-α) * a ^ (1 + α) := mul_le_mul_of_nonneg_left hP hs₀
      _ = _ := mul_comm _ _
  · exfalso
    linarith only [hlt, hlag.2]

/-- Internal (#106). The source-time weight is integrable for an exponent below one. -/
theorem integrableOn_paraBandSourceWeight {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {L α t : ℝ} (hL : 0 < L) (hα : α ∈ Ico 0 1) (ht : 0 ≤ t) :
    IntegrableOn (paraBandSourceWeight χ L α t) (Ioo 0 t) := by
  have hInt : IntervalIntegrable (fun s : ℝ => s ^ (-α)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [hα.2])
  have hI := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hInt).mono_set
    Ioo_subset_Ioc_self |>.const_mul ((16 * L ^ 2) ^ (1 + α))
  exact hI.mono' (aestronglyMeasurable_paraBandSourceWeight hχ L α t)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
      obtain ⟨h, _⟩ := paraBandSourceWeight_bounds hχ hL hα.1 hs
      exact (Real.norm_of_nonneg h.1).trans_le h.2)

/-- Internal (#106). The singular source weight is integrated over a window of length
at most (16/L²), giving the (L^{4α}) band bound in the three-leg estimate. -/
theorem integral_paraBandSourceWeight_le {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {L α t : ℝ} (hL : 0 < L) (hα : α ∈ Ico 0 1) (ht : 0 ≤ t) :
    (∫ s in Ioo 0 t, paraBandSourceWeight χ L α t s) ≤
      256 / (1 - α) * L ^ (4 * α) := by
  let a := max 0 (t - 16 / L ^ 2)
  let c := (16 * L ^ 2) ^ (1 + α)
  have ha₀ : 0 ≤ a := le_max_left _ _
  have hat : a ≤ t := max_le ht (sub_le_self _ (by positivity))
  have hsub : Ioo a t ⊆ Ioo 0 t := Ioo_subset_Ioo_left ha₀
  have hInt : IntervalIntegrable (fun s : ℝ => s ^ (-α)) volume a t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [hα.2])
  have hI : IntegrableOn (fun s => s ^ (-α)) (Ioo a t) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hInt).mono_set Ioo_subset_Ioc_self
  have he := integral_Ioc_rpow_neg_two_mul_le (γ := α / 2) ha₀ hat
    (by linarith [hα.1]) (by linarith [hα.2])
  rw [show -2 * (α / 2) = -α by ring, show 1 - 2 * (α / 2) = 1 - α by ring,
    integral_Ioc_eq_integral_Ioo] at he
  calc
    _ = ∫ s in Ioo a t, paraBandSourceWeight χ L α t s := by
      apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hsub
      filter_upwards [(volume : Measure ℝ).ae_ne a] with s hne hs
      apply (paraBandSourceWeight_bounds hχ hL hα.1 hs.1).2
      have hsa : s ≤ a := le_of_not_gt (fun h => hs.2 ⟨h, hs.1.2⟩)
      exact (lt_max_iff.mp (lt_of_le_of_ne hsa hne)).resolve_left (not_lt_of_ge hs.1.1.le)
    _ ≤ ∫ s in Ioo a t, c * s ^ (-α) :=
      setIntegral_mono_on ((integrableOn_paraBandSourceWeight hχ hL hα ht).mono_set hsub)
        (hI.const_mul _) measurableSet_Ioo fun s hs =>
          (paraBandSourceWeight_bounds hχ hL hα.1 (hsub hs)).1.2
    _ = c * (∫ s in Ioo a t, s ^ (-α)) := integral_const_mul _ _
    _ ≤ c * ((16 / L ^ 2) ^ (1 - α) / (1 - α)) := by
      have hwidth : t - a ≤ 16 / L ^ 2 := by dsimp [a]; linarith [le_max_right 0 (t - 16 / L ^ 2)]
      refine mul_le_mul_of_nonneg_left (he.trans ?_) (by dsimp [c]; positivity)
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.mpr hat) hwidth (sub_nonneg.mpr hα.2.le))
        (sub_nonneg.mpr hα.2.le)
    _ = _ := by
      dsimp only [c]
      rw [Real.mul_rpow (by norm_num : 0 ≤ (16 : ℝ)) (sq_nonneg L),
        Real.div_rpow (by norm_num : 0 ≤ (16 : ℝ)) (sq_nonneg L)]
      calc
        _ = ((16 : ℝ) ^ (1 + α) * (16 : ℝ) ^ (1 - α)) *
            ((L ^ 2) ^ (1 + α) / (L ^ 2) ^ (1 - α)) / (1 - α) := by ring
        _ = _ := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 16),
            ← Real.rpow_sub (sq_pos_of_pos hL), show 1 + α + (1 - α) = 2 by ring,
            Real.rpow_two, ← Real.rpow_natCast_mul hL.le]
          rw [show ((2 : ℕ) : ℝ) * (1 + α - (1 - α)) = 4 * α by push_cast; ring]
          norm_num
          ring

section TriangleIntegration

private theorem paraTriangleGaussian_continuous (x : Torus2) (c a b d : ℝ) :
    Continuous (fun w : Torus2 × Torus2 =>
      Real.exp (-(c * (dist x w.1 ^ 2 / a + dist w.1 w.2 ^ 2 / b + dist x w.2 ^ 2 / d)))) := by
  have hf₁ := (((continuous_const (y := x)).dist
    (continuous_fst : Continuous (Prod.fst : Torus2 × Torus2 → Torus2))).pow 2).div_const a
  have hf₂ := ((continuous_fst.dist continuous_snd : Continuous
    (fun w : Torus2 × Torus2 => dist w.1 w.2)).pow 2).div_const b
  have hf₃ := (((continuous_const (y := x)).dist
    (continuous_snd : Continuous (Prod.snd : Torus2 × Torus2 → Torus2))).pow 2).div_const d
  exact Real.continuous_exp.comp (continuous_const.mul ((hf₁.add hf₂).add hf₃)).neg

/-- Internal (#106). The triangle Gaussian is integrable on each spatial slice
and the spatial product, and is a.e. strongly measurable. -/
theorem integrable_and_aestronglyMeasurable_paraTriangleGaussian
    (x : Torus2) (c a b d : ℝ) :
    let G := fun w : Torus2 × Torus2 =>
      Real.exp (-(c * (dist x w.1 ^ 2 / a + dist w.1 w.2 ^ 2 / b + dist x w.2 ^ 2 / d)))
    (∀ z, Integrable (fun y => G (z, y))) ∧ Integrable G ∧ AEStronglyMeasurable G volume := by
  intro G
  have hG : Continuous G := paraTriangleGaussian_continuous x c a b d
  refine ⟨fun z => ?_, hG.integrable_of_hasCompactSupport (.of_compactSpace _),
    hG.aestronglyMeasurable⟩
  exact (hG.comp ((continuous_const (y := z)).prodMk continuous_id))
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Internal (#106). The two spatial integrations of the triangle Gaussian pay the
lags of the two edges through the intermediate point. The direct edge remains available. -/
theorem integral_paraTriangleGaussian_le {c a b d : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) (x : Torus2) :
    (∫ z : Torus2, ∫ y : Torus2,
      Real.exp (-(c * (dist x z ^ 2 / a + dist z y ^ 2 / b + dist x y ^ 2 / d)))) ≤
      (2 * Real.pi / c) ^ 2 * a * b := by
  let g (u v : Torus2) (e : ℝ) := Real.exp (-(c * dist u v ^ 2) / e)
  have hg (u : Torus2) (e : ℝ) : Continuous (fun v => g u v e) :=
    Real.continuous_exp.comp ((continuous_const.mul
      (((continuous_const (y := u)).dist continuous_id).pow 2)).neg.div_const e)
  have hi (u : Torus2) {e : ℝ} (he : 0 < e) :
      (∫ v, g u v e) ≤ (2 * Real.pi / c) * e := by
    have h := integral_exp_neg_dist_sq_le (show 0 < e / (16 * c) by positivity) u
    have h₀ : 16 * (e / (16 * c)) = e / c := by field_simp
    rw [h₀] at h
    simpa only [g, neg_mul, div_div_eq_mul_div, mul_comm (dist u _ ^ 2) c,
      show 32 * Real.pi * (e / (16 * c)) = (2 * Real.pi / c) * e by
        field_simp
        ring] using h
  obtain ⟨hSlice, hF, _⟩ := integrable_and_aestronglyMeasurable_paraTriangleGaussian x c a b d
  calc
    _ ≤ ∫ z, g x z a * ((2 * Real.pi / c) * b) := by
      apply integral_mono
      · exact hF.integral_prod_left
      · exact ((hg x a).mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
      · intro z
        change (∫ y : Torus2,
          Real.exp (-(c * (dist x z ^ 2 / a + dist z y ^ 2 / b + dist x y ^ 2 / d)))) ≤
            g x z a * ((2 * Real.pi / c) * b)
        calc
          _ ≤ ∫ y, g x z a * g z y b := by
            apply integral_mono
            · exact hSlice z
            · exact (continuous_const.mul (hg z b)).integrable_of_hasCompactSupport
                (.of_compactSpace _)
            · intro y
              have hsmall : g x y d ≤ 1 := Real.exp_le_one_iff.mpr
                (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hc.le (sq_nonneg _)))
                  hd.le)
              have hEq : Real.exp (-(c * (dist x z ^ 2 / a + dist z y ^ 2 / b +
                  dist x y ^ 2 / d))) = g x z a * g z y b * g x y d := by
                dsimp only [g]
                rw [← Real.exp_add, ← Real.exp_add]
                congr 1
                ring
              exact hEq.le.trans (mul_le_of_le_one_right
                (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hsmall)
          _ ≤ _ := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (hi z hb) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [integral_mul_const]
      exact (mul_le_mul_of_nonneg_right (hi x ha) (by positivity)).trans_eq (by ring)

/-- Internal (#106). A nonzero product of the three lag bands bounds the scale of the
direct leg by both scales along the path through the intermediate point. -/
theorem paraBand_directScale_le {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K N L s r t : ℝ} (hK : 0 < K) (hN : 0 < N)
    (hsr : s < r) (hrt : r < t)
    (hBand : dyadicCutoffN χ K (t - r) * dyadicCutoffN χ N (r - s) *
      dyadicCutoffN χ L (t - s) ≠ 0) :
    L ≤ 16 * K ∧ L ≤ 16 * N := by
  have ha := (hχ.2.2.1 (Function.mem_support.mpr
    (left_ne_zero_of_mul (left_ne_zero_of_mul hBand)))).1
  have hb := (hχ.2.2.1 (Function.mem_support.mpr
    (right_ne_zero_of_mul (left_ne_zero_of_mul hBand)))).1
  have hd := (hχ.2.2.1 (Function.mem_support.mpr (right_ne_zero_of_mul hBand))).2
  change (1 / 16 : ℝ) ≤ K ^ 2 * (t - r) at ha
  change (1 / 16 : ℝ) ≤ N ^ 2 * (r - s) at hb
  change L ^ 2 * (t - s) ≤ 16 at hd
  have h (M u : ℝ) (hM : 0 < M) (hu : u ≤ t - s) (hMu : 1 / 16 ≤ M ^ 2 * u) :
      L ≤ 16 * M := by
    refine le_of_sq_le_sq ?_ (show 0 ≤ 16 * M by positivity)
    have hleft : L ^ 2 ≤ 16 / (t - s) := (le_div_iff₀ (sub_pos.mpr (hsr.trans hrt))).2 hd
    refine hleft.trans ((div_le_iff₀ (sub_pos.mpr (hsr.trans hrt))).2 ?_)
    have hright := hMu.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg M))
    nlinarith only [hright]
  exact ⟨h K _ hK (by linarith) ha, h N _ hN (by linarith) hb⟩

/-- Internal (#106). The cutoff difference only sees a short lag on the middle leg.
Its dyadic window turns that support into a lower bound on the middle scale. -/
theorem paraBand_rhoDifference_scale {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {ε δ N a b : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hN : 0 < N) (ha : 0 ≤ a)
    (hActive : dyadicCutoffN χ N b *
      (rhoEps ρ ε b * rhoEps ρ ε (a + b) - rhoEps ρ δ b * rhoEps ρ δ (a + b)) ≠ 0) :
    (1 : ℝ) ≤ 6 * max ε δ * N := by
  let e := max ε δ
  have he : 0 < e := hε.trans_le (le_max_left _ _)
  have hlag : b < 2 * e ^ 2 := by
    by_contra! h
    have hεb : 2 * ε ^ 2 ≤ b :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le (le_max_left _ _) 2)
        zero_le_two).trans h
    have hδb : 2 * δ ^ 2 ≤ b :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (le_max_right _ _) 2)
        zero_le_two).trans h
    have hba : b ≤ a + b := le_add_of_nonneg_left ha
    apply hActive
    simp only [rhoEps_eq_one_of_two_sq_le_lag hρ hε hεb,
      rhoEps_eq_one_of_two_sq_le_lag hρ hε (hεb.trans hba),
      rhoEps_eq_one_of_two_sq_le_lag hρ hδ hδb,
      rhoEps_eq_one_of_two_sq_le_lag hρ hδ (hδb.trans hba), one_mul, sub_self, mul_zero]
  have hBand := (hχ.2.2.1 (Function.mem_support.mpr (left_ne_zero_of_mul hActive))).1
  change (1 / 16 : ℝ) ≤ N ^ 2 * b at hBand
  have hSq : (1 : ℝ) ^ 2 ≤ (6 * e * N) ^ 2 := by
    have h' := hBand.trans_lt (mul_lt_mul_of_pos_left hlag (sq_pos_of_pos hN))
    nlinarith only [h', sq_nonneg (e * N)]
  exact le_of_sq_le_sq hSq (by positivity)

/-- Internal (#106). The time envelope has the gain of the highest of the
three scales. The direct scale can exceed the other two by only a fixed factor
on the support of the three lag cutoffs. -/
theorem integrableOn_and_integral_paraBandTimeWeights_le {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) {K N L α t : ℝ} (hK : 0 < K) (hN : 0 < N)
    (hL : 0 < L) (hα : α ∈ Icc 0 (1 / 2)) (ht : 0 ≤ t) :
    let H := max K (max N L)
    let W := fun s => paraBandSourceWeight χ L α t s *
      ∫ r in Ioo s t, paraBandIntermediateWeight χ K N s t r
    IntegrableOn W (Ioo 0 t) ∧ (∫ s in Ioo 0 t, W s) ≤
      524288 * H ^ (-1 + 4 * α) := by
  intro H W
  let V (s : ℝ) := ∫ r in Ioo s t, paraBandIntermediateWeight χ K N s t r
  let Q := max K N
  let M := 64 * K * (Q ^ 2)⁻¹
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  have hV : StronglyMeasurable V := by
    let D : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo p.1 t}
    have hD : MeasurableSet D := (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
    have hT : Measurable (fun p : ℝ × ℝ =>
        paraBandIntermediateWeight χ K N p.1 t p.2) :=
      (((continuous_dyadicCutoffN hχ K).measurable.comp
        (measurable_const.sub measurable_snd)).mul
        ((continuous_dyadicCutoffN hχ N).measurable.comp
          (measurable_snd.sub measurable_fst))).mul
        ((measurable_const.sub measurable_snd).pow_const _)
    have hI := (hT.indicator hD).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))
    have he : (fun s => ∫ r : ℝ, D.indicator
        (fun p => paraBandIntermediateWeight χ K N p.1 t p.2) (s, r)) = V := by
      funext s
      change (∫ r, (Ioo s t).indicator (paraBandIntermediateWeight χ K N s t) r) = V s
      exact integral_indicator measurableSet_Ioo
    exact he ▸ hI
  have hVle (s : ℝ) : V s ≤ M := integral_paraBandIntermediateWeight_le hχ hK hN s t
  have hV₀ (s : ℝ) : 0 ≤ V s := setIntegral_nonneg measurableSet_Ioo fun r hr =>
    mul_nonneg (mul_nonneg (dyadicCutoffN_mem_Icc hχ K (t - r)).1
      (dyadicCutoffN_mem_Icc hχ N (r - s)).1) (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _)
  have hα' : α ∈ Ico 0 1 := ⟨hα.1, hα.2.trans_lt (by norm_num)⟩
  have hA := integrableOn_paraBandSourceWeight hχ hL hα' ht
  have hW : IntegrableOn W (Ioo 0 t) := by
    refine (hA.mul_const M).mono'
      ((aestronglyMeasurable_paraBandSourceWeight hχ L α t).mul hV.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    have hA₀ := (paraBandSourceWeight_bounds hχ hL hα.1 hs).1.1
    change ‖paraBandSourceWeight χ L α t s * V s‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg hA₀ (hV₀ s))]
    exact mul_le_mul_of_nonneg_left (hVle s) hA₀
  refine ⟨hW, ?_⟩
  by_cases hLQ : L ≤ 16 * Q
  · have hQ : 0 < Q := hK.trans_le (le_max_left _ _)
    have hQ₁ : Q ≤ 16 * Q := le_mul_of_one_le_left hQ.le (by norm_num)
    have hH : H ≤ 16 * Q := max_le ((le_max_left K N).trans hQ₁)
      (max_le ((le_max_right K N).trans hQ₁) hLQ)
    have hH₀ : 0 < H := hK.trans_le (le_max_left _ _)
    have hM : M ≤ 1024 / H := by
      calc
        M ≤ 64 * (Q * (Q ^ 2)⁻¹) := by
          dsimp only [M]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left K N) (inv_nonneg.mpr (sq_nonneg Q)))
            (by norm_num)
        _ = 64 / Q := by field_simp
        _ ≤ 1024 / H := (div_le_div_iff₀ hQ hH₀).2 (by linarith)
    have hU : 256 / (1 - α) ≤ 512 := (div_le_iff₀ (by linarith [hα.2])).2 (by
      linarith [hα.2])
    have hIH : (∫ s in Ioo 0 t, paraBandSourceWeight χ L α t s) ≤
        512 * H ^ (4 * α) := by
      refine (integral_paraBandSourceWeight_le hχ hL hα' ht).trans ?_
      exact mul_le_mul hU (Real.rpow_le_rpow hL.le (le_max_right N L |>.trans
        (le_max_right K (max N L))) (by linarith [hα.1])) (by positivity) (by norm_num)
    calc
      _ ≤ ∫ s in Ioo 0 t, paraBandSourceWeight χ L α t s * M :=
        setIntegral_mono_on hW (hA.mul_const M) measurableSet_Ioo fun s hs =>
          mul_le_mul_of_nonneg_left (hVle s) (paraBandSourceWeight_bounds hχ hL hα.1 hs).1.1
      _ = (∫ s in Ioo 0 t, paraBandSourceWeight χ L α t s) * M := integral_mul_const _ _
      _ ≤ (512 * H ^ (4 * α)) * (1024 / H) :=
        mul_le_mul hIH hM (by dsimp [M]; positivity) (by positivity)
      _ = _ := by
        rw [div_eq_mul_inv, show H⁻¹ = H ^ (-1 : ℝ) by rw [Real.rpow_neg_one]]
        calc
          _ = 524288 * (H ^ (-1 : ℝ) * H ^ (4 * α)) := by ring
          _ = _ := by rw [← Real.rpow_add hH₀]
  · have hzero : ∀ s ∈ Ioo 0 t, W s = 0 := by
      intro s _
      by_cases hS : dyadicCutoffN χ L (t - s) = 0
      · simp [W, paraBandSourceWeight, hS]
      · suffices V s = 0 by change _ * V s = 0; rw [this, mul_zero]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro r hr
        by_contra! hR
        have hP : dyadicCutoffN χ K (t - r) * dyadicCutoffN χ N (r - s) ≠ 0 :=
          left_ne_zero_of_mul hR
        have h := paraBand_directScale_le hχ hK hN hr.1 hr.2 (mul_ne_zero hP hS)
        exact hLQ (h.1.trans (mul_le_mul_of_nonneg_left (le_max_left K N) (by norm_num)))
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero]
    positivity

/-- Internal (#106). For the prescribed time exponent, refund the inverse
horizon power and keep a negative highest-scale power for dyadic summation. -/
theorem paraBand_cutoffRate_time_le {T H a κ : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1 / 128) (hH : 0 < H) (hlo : lowDyadicScale T ≤ H)
    (hκ : 0 < κ) (ha : κ / 8 + κ / 16 ≤ a) :
    T ^ (1 / (8 / κ)) * T ^ (-a / 2) * H ^ (-(a - κ / 8)) ≤
      (128 : ℝ) ^ ((a - (κ / 8 + κ / 16)) / 2) * H ^ (-(κ / 16)) := by
  have hℓ : (κ / 8 + κ / 16) / 2 ≤ 1 / (8 / κ) := by
    rw [one_div, inv_div]
    linarith
  have h := paraBand_highestScale_time_le (N := H) hT hT₁ hlo ha hℓ
  have he : -(a - κ / 8) = -(a - (κ / 8 + κ / 16)) + -(κ / 16) := by ring
  rw [he, Real.rpow_add hH, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hH.le _)

/-- Internal (#106). On the two path-band supports the small ratio power from the
transport defect can be absorbed by the highest scale in the intermediate estimate. -/
theorem paraBand_ratio_mul_scale_le {K N a b η : ℝ} (hK : 0 < K) (hN : 0 < N)
    (ha : 0 < a) (hb : 0 < b) (hη : η ∈ Icc 0 (1 / 2))
    (hKa : K ^ 2 * a ≤ 16) (hNb : 1 / 16 ≤ N ^ 2 * b) :
    K * ((a + b) / b) ^ η ≤ (257 : ℝ) ^ η * max K N := by
  let Q := max K N
  let q := Q / K
  have hq : 1 ≤ q := (le_div_iff₀ hK).mpr (by simp [Q])
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hA : a ≤ 16 / K ^ 2 := (le_div_iff₀ (sq_pos_of_pos hK)).2 (by rwa [mul_comm])
  have hB : b⁻¹ ≤ 16 * N ^ 2 := by
    rw [← one_div, div_le_iff₀ hb]
    nlinarith only [hNb]
  have hfrac : a / b ≤ 256 * (N / K) ^ 2 := by
    calc
      _ = a * b⁻¹ := div_eq_mul_inv _ _
      _ ≤ (16 / K ^ 2) * (16 * N ^ 2) :=
        mul_le_mul hA hB (inv_nonneg.mpr hb.le) (by positivity)
      _ = _ := by ring
  have hbase : (a + b) / b ≤ 257 * q ^ 2 := by
    have hNq : N / K ≤ q := div_le_div_of_nonneg_right (le_max_right K N) hK.le
    have hNq2 := pow_le_pow_left₀ (by positivity : 0 ≤ N / K) hNq 2
    have hq2 := pow_le_pow_left₀ zero_le_one hq 2
    rw [add_div, div_self hb.ne']
    nlinarith only [hfrac, hNq2, hq2]
  calc
    _ ≤ K * (257 * q ^ 2) ^ η :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hη.1) hK.le
    _ = K * ((257 : ℝ) ^ η * q ^ ((2 : ℕ) * η)) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg q), ← Real.rpow_natCast_mul hq₀]
    _ ≤ K * ((257 : ℝ) ^ η * q ^ (1 : ℝ)) := by
      gcongr
      push_cast
      linarith [hη.2]
    _ = _ := by rw [Real.rpow_one]; dsimp only [q, Q]; field_simp

end TriangleIntegration

section RealizedLinearRows

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V
local notation "Cell" => (Fin 2 → ℝ)
local notation "ν" => (volume : Measure (ℝ × Torus2))

variable {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

private theorem paraAdjoint_yEndSum (A : Conn →L[ℝ] Conn) (B : V →L[ℝ] V) (u : Y) :
    (yEndSum A B).adjoint u =
      connectionNoiseEmbedding (V := V) (A.adjoint u.fst) +
      higgsNoiseEmbedding (𝔤 := 𝔤) (B.adjoint u.snd) := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, inner_add_left]
  change inner ℝ u (WithLp.toLp 2 (A v.fst, B v.snd)) =
    inner ℝ (WithLp.toLp 2 (A.adjoint u.fst, (0 : V))) v +
      inner ℝ (WithLp.toLp 2 ((0 : Conn), B.adjoint u.snd)) v
  simp only [WithLp.prod_inner_apply, inner_zero_left, add_zero, zero_add,
    ContinuousLinearMap.adjoint_inner_left]
  rfl

private theorem para_join_test_rows
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hI : I.Admissible C₀ ϰ T₀) (t : ℝ)
    (A : ℝ → Torus2 → Conn →L[ℝ] Conn) (B : ℝ → Torus2 → V →L[ℝ] V)
    (a : cylindricalIntervalClosure Conn) (b : cylindricalIntervalClosure V)
    (f : Ω → Y) (u : Y)
    (ha : (a : Lp Conn 2 ν) =ᵐ[ν]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (A z.1 z.2).adjoint u.fst))
    (hb : (b : Lp V 2 ν) =ᵐ[ν]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (B z.1 z.2).adjoint u.snd))
    (hf : letI : IsProbabilityMeasure I.P := hI.1
      (fun ω => inner ℝ u (f ω)) =ᵐ[I.P] fun ω =>
        hI.2.1.noiseConn.cylindricalIntegration a ω +
          hI.2.1.noiseHiggs.cylindricalIntegration b ω) :
    letI : IsProbabilityMeasure I.P := hI.1
    ∃ c : cylindricalIntervalClosure Y, (c : Lp Y 2 ν) =ᵐ[ν]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator
          (fun z => (yEndSum (A z.1 z.2) (B z.1 z.2)).adjoint u) ∧
      (fun ω => inner ℝ u (f ω)) =ᵐ[I.P] hI.2.1.cylindricalIntegration c := by
  let : IsProbabilityMeasure I.P := hI.1
  let a' := cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) a
  let b' := cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) b
  refine ⟨a' + b', ?_, ?_⟩
  · change (a' : Lp Y 2 ν) + (b' : Lp Y 2 ν) =ᵐ[ν] _
    filter_upwards [Lp.coeFn_add (a' : Lp Y 2 ν) (b' : Lp Y 2 ν),
      coeFn_cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) a,
      coeFn_cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) b, ha, hb]
      with z hz hza hzb hA hB
    rw [hz, Pi.add_apply]
    change (a' : Lp Y 2 ν) z + (b' : Lp Y 2 ν) z = _
    rw [hza, hzb, hA, hB]
    by_cases h : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
    · simp only [indicator_of_mem h, paraAdjoint_yEndSum]
    · simp only [indicator_of_notMem h, map_zero, add_zero]
  · rw [map_add]
    refine hf.trans ?_
    have hc := Lp.coeFn_add (hI.2.1.cylindricalIntegration a')
      (hI.2.1.cylindricalIntegration b')
    rw [show hI.2.1.cylindricalIntegration a' = hI.2.1.noiseConn.cylindricalIntegration a from
      hI.2.1.cylindricalIntegration_connectionEmbedding a,
      show hI.2.1.cylindricalIntegration b' = hI.2.1.noiseHiggs.cylindricalIntegration b from
        hI.2.1.cylindricalIntegration_higgsEmbedding b] at hc ⊢
    exact hc.symm

/-- Internal (#106). The realized terminal jet tested in the full noise
fiber is the closed Wiener integral of the sum of its embedded projected rows. -/
theorem exists_ae_paraCutoffLinearJet_test (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j k : ℕ) (v : Fin k → ℝ × Cell)
    (z : ℝ × Cell) (hz : z.1 ∈ Ioc 0 I.T) (u : Y) :
    letI : IsProbabilityMeasure I.P := hI.1
    ∃ c : cylindricalIntervalClosure Y, (c : Lp Y 2 ν) =ᵐ[ν]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) z.1).indicator (fun w =>
          (yEndSum (cutoffBandKernelJet I.q χ I.ρ I.T m j v z w.1 w.2)
            (cutoffBandKernelJet I.p χ I.ρ I.T m j v z w.1 w.2)).adjoint u) ∧
      (fun ω => inner ℝ u (cutoffLinearJet I ϰ m j v ω z)) =ᵐ[I.P]
        hI.2.1.cylindricalIntegration c := by
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨F, G, hF, hG, h⟩ := exists_ae_cutoffLinearJet_rows I hχ hT₀ hκ₁ hI m j k v z hz
  let a := cylindricalVectorTest F (innerSL ℝ u.fst)
  let b := cylindricalVectorTest G (innerSL ℝ u.snd)
  refine para_join_test_rows I hI z.1 _ _ a b _ u
    (ae_cylindricalVectorTest_eq_adjoint _ _ _ F _ hF)
    (ae_cylindricalVectorTest_eq_adjoint _ _ _ G _ hG) ?_
  filter_upwards [h, hI.2.1.noiseConn.ae_apply_cylindricalVectorIntegral F (innerSL ℝ u.fst),
    hI.2.1.noiseHiggs.ae_apply_cylindricalVectorIntegral G (innerSL ℝ u.snd)] with ω hw ha hb
  rw [hw, inner_add_right]
  change inner ℝ u (WithLp.toLp 2 (hI.2.1.noiseConn.cylindricalVectorIntegral F ω, 0)) +
    inner ℝ u (WithLp.toLp 2 (0, hI.2.1.noiseHiggs.cylindricalVectorIntegral G ω)) = _
  simp only [WithLp.prod_inner_apply, inner_zero_right, add_zero, zero_add]
  exact congrArg₂ (· + ·) ha hb

private theorem para_firstSpatialJet_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T t : ℝ} {f : ℝ → Torus2 → F} (ht : t ∈ Ioc 0 T) (ξ : Cell) (i : Fin 2)
    (hf : DifferentiableWithinAt ℝ (fun z : ℝ × Cell => f z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ (univ : Set Cell)) (t, ξ)) :
    iteratedFDerivWithin ℝ 1 (fun z : ℝ × Cell => f z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ (univ : Set Cell)) (t, ξ) (fun _ => (0, Pi.single i 1)) =
      torusPartial i (f t) (torusProj ξ) := by
  have hmem : (t, ξ) ∈ Ioc 0 T ×ˢ (univ : Set Cell) := ⟨ht, mem_univ _⟩
  have hQ := ((uniqueDiffOn_Ioc (0 : ℝ) T).prod uniqueDiffOn_univ) (t, ξ) hmem
  have hmaps : ∀ᶠ y : Cell in 𝓝 ξ, (t, y) ∈ Ioc 0 T ×ˢ (univ : Set Cell) :=
    Eventually.of_forall fun _ => ⟨ht, mem_univ _⟩
  have h := hf.hasFDerivWithinAt.comp_hasFDerivAt ξ (hasFDerivAt_prodMk_right (𝕜 := ℝ) t ξ) hmaps
  change HasFDerivAt (f t ∘ torusProj) _ ξ at h
  rw [iteratedFDerivWithin_one_apply hQ, torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

/-- Internal (#106). The first spatial jet gives the ordinary torus partial
of the actual linear block, including at the terminal time face. -/
theorem ae_paraCutoffLinear_spatialJet_eq (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (m j : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (ξ : Cell) (i : Fin 2) :
    ∀ᵐ ω ∂I.P,
      cutoffLinearJet I ϰ m j (fun _ : Fin 1 => (0, Pi.single i 1)) ω (t, ξ) =
        torusPartial i ((I.D ϰ ω m).ansatz.linear j t) (torusProj ξ) := by
  obtain ⟨X, _, hX⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  filter_upwards [hX] with ω hω
  exact para_firstSpatialJet_eq ht ξ i
    (((hω m j).1.differentiableOn (by simp)) (t, ξ) ⟨ht, mem_univ _⟩)

/-- Internal (#106). Deterministic covariant terminal row formed from the two
ordinary kernel jets and the terminal connection operator. -/
@[expose] noncomputable def paraCutoffLinearCovDRow (I : Inputs S χ Ω)
    (m j : ℕ) (i : Fin 2) (z : ℝ × Cell) (s : ℝ) (y : Torus2) : Y →L[ℝ] Y :=
  let J := fun {k : ℕ} (v : Fin k → ℝ × Cell) =>
    yEndSum (cutoffBandKernelJet I.q χ I.ρ I.T m j v z s y)
      (cutoffBandKernelJet I.p χ I.ρ I.T m j v z s y)
  J (fun _ : Fin 1 => (0, Pi.single i 1)) +
    (kernelConnection (yAct S) (I.B z.1) i (torusProj z.2)).comp
      (J (Fin.elim0 : Fin 0 → ℝ × Cell))

/-- Internal (#106). A covariant derivative of an actual cutoff band
has the closed adjoint row for a test in the complete noise space. -/
theorem exists_ae_paraCutoffLinearCovD_test (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (m j : ℕ) (i : Fin 2) (z : ℝ × Cell) (hz : z.1 ∈ Ioc 0 I.T) (u : Y) :
    letI : IsProbabilityMeasure I.P := hI.1
    ∃ c : cylindricalIntervalClosure Y, (c : Lp Y 2 ν) =ᵐ[ν]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) z.1).indicator
          (fun w => (paraCutoffLinearCovDRow I m j i z w.1 w.2).adjoint u) ∧
      (fun ω => inner ℝ u (covD (yAct S) (I.B z.1) i ((I.D ϰ ω m).ansatz.linear j z.1)
          (torusProj z.2))) =ᵐ[I.P] hI.2.1.cylindricalIntegration c := by
  let : IsProbabilityMeasure I.P := hI.1
  let A := kernelConnection (yAct S) (I.B z.1) i (torusProj z.2)
  let w : Fin 1 → ℝ × Cell := fun _ => (0, Pi.single i 1)
  obtain ⟨a, ha, hva⟩ := exists_ae_paraCutoffLinearJet_test I hχ hT₀ hκ₁ hI m j 1 w z hz u
  obtain ⟨b, hb, hvb⟩ :=
    exists_ae_paraCutoffLinearJet_test I hχ hT₀ hκ₁ hI m j 0 Fin.elim0 z hz (A.adjoint u)
  refine ⟨a + b, ?_, ?_⟩
  · change (a : Lp Y 2 ν) + (b : Lp Y 2 ν) =ᵐ[ν] _
    filter_upwards [Lp.coeFn_add (a : Lp Y 2 ν) (b : Lp Y 2 ν), ha, hb] with p hs hpa hpb
    rw [hs, Pi.add_apply, hpa, hpb]
    by_cases hp : p ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) z.1
    · simp only [indicator_of_mem hp, paraCutoffLinearCovDRow, map_add, add_apply,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, A, w]
    · simp only [indicator_of_notMem hp, add_zero]
  · rw [map_add]
    filter_upwards [Lp.coeFn_add (hI.2.1.cylindricalIntegration a)
      (hI.2.1.cylindricalIntegration b), hva, hvb,
      ae_paraCutoffLinear_spatialJet_eq I hχ hT₀ hκ hκ₁ hI m j hz z.2 i] with ω hsum hja hjb hj
    rw [hsum, Pi.add_apply, ← hja, ← hjb, hj]
    simp only [cutoffLinearJet, iteratedFDerivWithin_zero_apply] at hjb ⊢
    rw [covD, inner_add_right, ContinuousLinearMap.adjoint_inner_left]
    rfl

/-- Internal (#106). Tested covariance and pointwise integrability for two realized
covariant derivatives of the cutoff linear field. -/
theorem integrable_and_integral_mul_paraCutoffLinearCovD
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j k : ℕ) (i l : Fin 2)
    (z : ℝ × Cell) (hz : z.1 ∈ Ioc 0 I.T) (u v : Y) :
    let H := fun ω => inner ℝ u (covD (yAct S) (I.B z.1) i
      ((I.D ϰ ω m).ansatz.linear j z.1) (torusProj z.2)) *
      inner ℝ v (covD (yAct S) (I.B z.1) l
        ((I.D ϰ ω m).ansatz.linear k z.1) (torusProj z.2))
    Integrable H I.P ∧ (∫ ω, H ω ∂I.P) =
      ∫ p in Prod.fst ⁻¹' Ioc (0 : ℝ) z.1,
        inner ℝ ((paraCutoffLinearCovDRow I m j i z p.1 p.2).adjoint u)
          ((paraCutoffLinearCovDRow I m k l z p.1 p.2).adjoint v) := by
  let : IsProbabilityMeasure I.P := hI.1
  intro H
  obtain ⟨a, ha, hva⟩ := exists_ae_paraCutoffLinearCovD_test I hχ hT₀ hκ hκ₁ hI m j i z hz u
  obtain ⟨b, hb, hvb⟩ := exists_ae_paraCutoffLinearCovD_test I hχ hT₀ hκ hκ₁ hI m k l z hz v
  have hprod := hva.mul hvb
  change H =ᵐ[I.P] (fun ω =>
    hI.2.1.cylindricalIntegration a ω * hI.2.1.cylindricalIntegration b ω) at hprod
  refine ⟨((Lp.memLp (hI.2.1.cylindricalIntegration a)).integrable_mul
    (Lp.memLp (hI.2.1.cylindricalIntegration b))).congr hprod.symm, ?_⟩
  rw [integral_congr_ae hprod, hI.2.1.integral_mul_cylindricalIntegration]
  change inner ℝ (a : Lp Y 2 ν) (b : Lp Y 2 ν) = _
  rw [L2.inner_def, ← integral_indicator (measurableSet_Ioc.preimage measurable_fst)]
  apply integral_congr_ae
  filter_upwards [ha, hb] with p hpa hpb
  rw [hpa, hpb]
  by_cases hp : p ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) z.1
  · simp only [indicator_of_mem hp]
  · simp only [indicator_of_notMem hp, inner_zero_left]

private theorem para_bandValueJet_eq
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (hχ : χ ∈ dyadicCutoffClass)
    (ρ : ℝ → ℝ) (T : ℝ) (m j : ℕ) (z : ℝ × Cell) (s : ℝ) (y : Torus2) :
    cutoffBandKernelJet K χ ρ T m j (Fin.elim0 : Fin 0 → ℝ × Cell) z s y =
      lagLocalizedCovariantHeatKernel K ρ χ (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j)
        z.1 (torusProj z.2) s y := by
  rw [cutoffBandKernelJet, iteratedFDerivWithin_zero_apply]
  by_cases h : s < z.1
  · simp only [zeroExtendedLagKernel, ite_eq_left h, dyadicCutoffN,
      lagLocalizedCovariantHeatKernel]
  · rw [zeroExtendedLagKernel, ite_eq_right h]
    symm
    apply lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hχ.2.2.1
    intro hu
    exact (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
      (hu.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (le_of_not_gt h))))

private theorem para_bandSpatialJet_eq {A : ℝ → (Torus2 → E) → Torus2 → E}
    {T t s : ℝ} {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hK : IsFundamentalSolOn A T K)
    (hχ : χ ∈ dyadicCutoffClass) {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (m j : ℕ) (i : Fin 2) (ξ : Cell) (ht : t ∈ Ioc 0 T) (hs : s ∈ Ioc 0 t) (y : Torus2) :
    cutoffBandKernelJet K χ ρ T m j (fun _ : Fin 1 => (0, Pi.single i 1)) (t, ξ) s y =
      torusPartial i (fun x => lagLocalizedCovariantHeatKernel K ρ χ (((2 : ℝ) ^ m)⁻¹)
        ((2 : ℝ) ^ j) t x s y) (torusProj ξ) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let ε := ((2 : ℝ) ^ m)⁻¹
  let w (u : ℝ) := rhoEps ρ ε u * dyadicCutoffN χ ((2 : ℝ) ^ j) u
  have hw : ContDiff ℝ (⊤ : ℕ∞) w :=
    (hρ.1.comp (contDiff_const.mul contDiff_id)).mul (hχ.1.comp (contDiff_const.mul contDiff_id))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hw₀ (u : ℝ) (hu : u ∈ Icc 0 (ε ^ 2)) : w u = 0 := by
    simp only [w, rhoEps_eq_zero_of_mem_Icc_lag hρ hε hu, zero_mul]
  let K₀ (u : ℝ) (x : Torus2) := zeroExtendedLagKernel K w u x s (torusProj η)
  have hK₀ : LiftSmooth T K₀ := by
    refine (contDiffOn_zeroExtendedLagKernel hK hw (sq_pos_of_pos hε) hw₀).comp
      ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffOn ?_
    exact fun p hp => ⟨⟨hs.1, ⟨hp.1.2, hp.2⟩⟩, mem_univ _⟩
  have hEq (x : Torus2) : K₀ t x =
      lagLocalizedCovariantHeatKernel K ρ χ ε ((2 : ℝ) ^ j) t x s (torusProj η) := by
    simpa only [cutoffBandKernelJet, iteratedFDerivWithin_zero_apply, Prod.fst, Prod.snd,
      torusProj_centredCellLift, K₀, w, ε] using
      para_bandValueJet_eq K hχ ρ T m j (t, centredCellLift 0 x) s (torusProj η)
  change iteratedFDerivWithin ℝ 1
    (fun z : ℝ × Cell => K₀ z.1 (torusProj z.2)) _ _ _ = _
  rw [para_firstSpatialJet_eq ht ξ i
    ((hK₀.differentiableOn (by simp)) (t, ξ) ⟨ht, mem_univ _⟩), funext hEq]

/-- Internal (#106). The realized covariant row has the adjoint of the
actual lag-localized terminal derivative, evaluated in the two noise components. -/
theorem paraCutoffLinearCovDRow_eq_componentKernels (I : Inputs S χ Ω)
    {C₀ ϰ T₀ : ℝ} (hI : I.Admissible C₀ ϰ T₀) (hχ : χ ∈ dyadicCutoffClass)
    (m j : ℕ) (i : Fin 2) (z : ℝ × Cell) (hz : z.1 ∈ Ioc 0 I.T)
    (s : ℝ) (hs : s ∈ Ioc 0 z.1) (y : Torus2) :
    let C := fun (act : 𝔤 →ₗ[ℝ] Conn →ₗ[ℝ] Conn)
        (K : ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn) =>
      covDTerminalKernel (kernelConnection act (I.B z.1) i) i
        (fun x => lagLocalizedCovariantHeatKernel K I.ρ χ (((2 : ℝ) ^ m)⁻¹)
          ((2 : ℝ) ^ j) z.1 x s y) (torusProj z.2)
    let H := covDTerminalKernel (kernelConnection (higgsAct S) (I.B z.1) i) i
      (fun x => lagLocalizedCovariantHeatKernel I.p I.ρ χ (((2 : ℝ) ^ m)⁻¹)
        ((2 : ℝ) ^ j) z.1 x s y) (torusProj z.2)
    paraCutoffLinearCovDRow I m j i z s y = yEndSum (C (oneFormAct S.bracket) I.q) H := by
  obtain ⟨t, ξ⟩ := z
  intro C H
  unfold paraCutoffLinearCovDRow
  dsimp only
  rw [para_bandSpatialJet_eq hI.2.2.2.2.2.2.1 hχ hI.2.2.2.1 m j i ξ hz hs,
    para_bandSpatialJet_eq hI.2.2.2.2.2.2.2.2 hχ hI.2.2.2.1 m j i ξ hz hs,
    para_bandValueJet_eq I.q hχ, para_bandValueJet_eq I.p hχ]
  apply ContinuousLinearMap.ext
  intro u
  rfl

/-- Internal (#106). Both projected derivatives carry the same lag coefficient. -/
theorem paraCutoffLinearCovDRow_eq_smul (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (hχ : χ ∈ dyadicCutoffClass)
    (m j : ℕ) (i : Fin 2) (z : ℝ × Cell) (hz : z.1 ∈ Ioc 0 I.T)
    (s : ℝ) (hs : s ∈ Ioc 0 z.1) (y : Torus2) :
    let x := torusProj z.2
    let τ := z.1 - s
    let a := rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) τ * dyadicCutoffN χ ((2 : ℝ) ^ j) τ
    paraCutoffLinearCovDRow I m j i z s y = a • yEndSum
      (covDTerminalKernel (kernelConnection (oneFormAct S.bracket) (I.B z.1) i)
        i (I.q s y z.1) x)
      (covDTerminalKernel (kernelConnection (higgsAct S) (I.B z.1) i) i (I.p s y z.1) x) := by
  intro x τ a
  rw [paraCutoffLinearCovDRow_eq_componentKernels I hI hχ m j i z hz s hs y]
  simp only [lagLocalizedCovariantHeatKernel_eq_rhoEps_smul_dyadicKernel,
    dyadicKernel, smul_smul, paraCovDTerminalKernel_smul]
  apply ContinuousLinearMap.ext
  intro u
  rfl

/-- Internal (#106). The actual capped band at a fixed positive terminal
point has the test of the undifferentiated lag-localized kernel. -/
theorem exists_ae_paraCutoffLinearValue_test (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) (u : Y) :
    letI : IsProbabilityMeasure I.P := hI.1
    ∃ c : cylindricalIntervalClosure Y, (c : Lp Y 2 ν) =ᵐ[ν]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun w =>
          (lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ (((2 : ℝ) ^ m)⁻¹)
            ((2 : ℝ) ^ j) t x w.1 w.2).adjoint u) ∧
      (fun ω => inner ℝ u ((I.D ϰ ω m).ansatz.linear j t x)) =ᵐ[I.P]
        hI.2.1.cylindricalIntegration c := by
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  obtain ⟨a, ha, h⟩ :=
    exists_ae_paraCutoffLinearJet_test I hχ hT₀ hκ₁ hI m j 0 Fin.elim0 (t, ξ) ht u
  refine ⟨a, ?_, ?_⟩
  · have hJoin (s : ℝ) (y : Torus2) :
        let ε := ((2 : ℝ) ^ m)⁻¹
        let N := (2 : ℝ) ^ j
        yEndSum (lagLocalizedCovariantHeatKernel I.q I.ρ χ ε N t (torusProj ξ) s y)
          (lagLocalizedCovariantHeatKernel I.p I.ρ χ ε N t (torusProj ξ) s y) =
        lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ ε N t (torusProj ξ) s y := by
      intro ε N
      apply ContinuousLinearMap.ext
      intro u
      rfl
    simpa only [para_bandValueJet_eq I.q hχ, para_bandValueJet_eq I.p hχ, hJoin] using ha
  · simpa only [cutoffLinearJet, iteratedFDerivWithin_zero_apply] using h

/-- Internal (#106). Tested covariance of the actual value band at an
intermediate point and the differentiated band at the terminal point. -/
theorem integrable_and_integral_mul_paraCutoffValue_covD
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j k : ℕ) (l : Fin 2) (z : ℝ × Cell)
    (hz : z.1 ∈ Ioc 0 I.T) {s : ℝ} (hs : s ∈ Ioc 0 z.1) (y : Torus2) (u v : Y) :
    let J := lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
      (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) s y
    let H := fun ω => inner ℝ u ((I.D ϰ ω m).ansatz.linear j s y) *
      inner ℝ v (covD (yAct S) (I.B z.1) l
        ((I.D ϰ ω m).ansatz.linear k z.1) (torusProj z.2))
    Integrable H I.P ∧ (∫ ω, H ω ∂I.P) =
      ∫ p in Prod.fst ⁻¹' Ioc (0 : ℝ) s,
        inner ℝ ((J p.1 p.2).adjoint u)
          ((paraCutoffLinearCovDRow I m k l z p.1 p.2).adjoint v) := by
  let : IsProbabilityMeasure I.P := hI.1
  intro J H
  obtain ⟨a, ha, hva⟩ := exists_ae_paraCutoffLinearValue_test I hχ hT₀ hκ₁ hI m j
    ⟨hs.1, hs.2.trans hz.2⟩ y u
  obtain ⟨b, hb, hvb⟩ := exists_ae_paraCutoffLinearCovD_test I hχ hT₀ hκ hκ₁ hI m k l z hz v
  have hprod := hva.mul hvb
  change H =ᵐ[I.P] (fun ω =>
    hI.2.1.cylindricalIntegration a ω * hI.2.1.cylindricalIntegration b ω) at hprod
  refine ⟨((Lp.memLp (hI.2.1.cylindricalIntegration a)).integrable_mul
    (Lp.memLp (hI.2.1.cylindricalIntegration b))).congr hprod.symm, ?_⟩
  rw [integral_congr_ae hprod, hI.2.1.integral_mul_cylindricalIntegration]
  change inner ℝ (a : Lp Y 2 ν) (b : Lp Y 2 ν) = _
  rw [L2.inner_def, ← integral_indicator (measurableSet_Ioc.preimage measurable_fst)]
  apply integral_congr_ae
  filter_upwards [ha, hb] with p hpa hpb
  rw [hpa, hpb]
  by_cases hp : p ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) s
  · have hp' : p ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) z.1 := ⟨hp.1, hp.2.trans hs.2⟩
    simp only [indicator_of_mem hp, indicator_of_mem hp', J]
  · simp only [indicator_of_notMem hp, inner_zero_left]

/-- Internal (#106). The covariant linear band is square-integrable at
each positive terminal point. -/
theorem memLp_paraCutoffLinearCovD (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (m j : ℕ) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    MemLp (fun ω => covD (yAct S) (I.B t) i ((I.D ϰ ω m).ansatz.linear j t) x) 2 I.P := by
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let e := stdOrthonormalBasis ℝ Y
  let H (ω : Ω) := covD (yAct S) (I.B t) i ((I.D ϰ ω m).ansatz.linear j t) (torusProj ξ)
  have hCoord (u : Y) : MemLp (fun ω => inner ℝ u (H ω)) 2 I.P := by
    obtain ⟨a, _, ha⟩ := exists_ae_paraCutoffLinearCovD_test I hχ hT₀ hκ hκ₁ hI m j i
      (t, ξ) ht u
    exact (Lp.memLp (hI.2.1.cylindricalIntegration a)).ae_eq ha.symm
  have hterm (a : Fin (Module.finrank ℝ Y)) :
      MemLp (fun ω => inner ℝ (e a) (H ω) • e a) 2 I.P := by
    let A := (ContinuousLinearMap.id ℝ ℝ).smulRight (e a)
    exact A.comp_memLp' (hCoord (e a))
  exact (memLp_finsetSum Finset.univ (fun a _ => hterm a)).ae_eq
    (ae_of_all _ fun ω => e.sum_repr' (H ω))

/-- Internal (#106). Pointwise integrability of the actual covariant linear derivative. -/
theorem integrable_paraCutoffLinearCovD (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (m j : ℕ) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    Integrable (fun ω => covD (yAct S) (I.B t) i ((I.D ϰ ω m).ansatz.linear j t) x) I.P := by
  let : IsProbabilityMeasure I.P := hI.1
  exact (memLp_paraCutoffLinearCovD I hχ hT₀ hκ hκ₁ hI m j i ht x).integrable (by norm_num)

private theorem para_measurable_centredLift : Measurable (centredCellLift 0) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h : Measurable (fun θ : AddCircle (2 * Real.pi) =>
      (AddCircle.equivIco (2 * Real.pi) (0 - Real.pi) θ : ℝ)) :=
    measurable_subtype_coe.comp
      (AddCircle.measurableEquivIco (2 * Real.pi) (0 - Real.pi)).measurable
  simpa only [Function.comp_def, centredCellLift, Pi.zero_apply] using
    h.comp (measurable_pi_apply i)

/-- Internal (#106). The actual terminal covariant derivative has a jointly
strongly measurable version agreeing at every terminal point on one event. -/
theorem exists_joint_paraCutoffLinearCovD (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (m j : ℕ) (i : Fin 2) :
    let D := Ioc (0 : ℝ) I.T × Torus2
    ∃ X : Ω × D → Y, StronglyMeasurable X ∧
      ∀ᵐ ω ∂I.P, ∀ z : D, X (ω, z) =
        covD (yAct S) (I.B z.1) i ((I.D ϰ ω m).ansatz.linear j z.1) z.2 := by
  intro D
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let A := fun {k : ℕ} (v : Fin k → ℝ × Cell) => cutoffLinearJet I ϰ m j v
  let v : Fin 1 → ℝ × Cell := fun _ => (0, Pi.single i 1)
  let Q := Ioc (0 : ℝ) I.T ×ˢ (univ : Set Cell)
  obtain ⟨F, hF, he⟩ := exists_joint_cutoffLinearJet I hχ hT₀ hκ₁ hI m j 1 v
  obtain ⟨G, hG, hg⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  let ξ (z : D) : Q := ⟨(z.1, centredCellLift 0 z.2), ⟨z.1.property, mem_univ _⟩⟩
  have hξ : Measurable ξ :=
    ((measurable_subtype_coe.comp measurable_fst).prodMk
      (para_measurable_centredLift.comp measurable_snd)).subtype_mk
  let J (z : D) := kernelConnection (yAct S) (I.B z.1) i z.2
  have hB := continuous_torusLift_slab (f := I.B) hI.2.2.2.2.1.1.2.1.1.continuousOn
  have hJ : Continuous J :=
    (yAct S).toContinuousBilinearMap.continuous.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp hB)
  let g (z : Ω × D) := G m j (z.1, z.2.1, z.2.2)
  have htMeas : Measurable (fun z : Ω × D => (z.2.1 : ℝ)) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  have hg' : Measurable g := (hG m j).measurable.comp
    (measurable_fst.prodMk (htMeas.prodMk (measurable_snd.comp measurable_snd)))
  let X (z : Ω × D) := F (z.1, ξ z.2) + J z.2 (g z)
  have hEval : Continuous (fun p : (Y →L[ℝ] Y) × Y => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hX : Measurable X := ((hF.measurable.comp
    (measurable_fst.prodMk (hξ.comp measurable_snd))).add
    (hEval.measurable.comp ((hJ.measurable.comp measurable_snd).prodMk hg')))
  refine ⟨X, hX.stronglyMeasurable, ?_⟩
  filter_upwards [hg, he] with ω hω hrow
  intro z
  change F (ω, ξ z) + J z (G m j (ω, z.1, z.2)) = _
  rw [hrow (ξ z), (hω m j).2 _ ⟨z.1.property.1.le, z.1.property.2⟩]
  change A v ω (z.1, centredCellLift 0 z.2) + J z _ = _
  rw [show A v ω (z.1, centredCellLift 0 z.2) =
      torusPartial i ((I.D ϰ ω m).ansatz.linear j z.1) z.2 by
    dsimp only [A, v, cutoffLinearJet, Prod.fst, Prod.snd]
    rw [para_firstSpatialJet_eq z.1.property _ _
      (((hω m j).1.differentiableOn (by simp)) _ (ξ z).property),
      torusProj_centredCellLift]]
  rfl

end RealizedLinearRows

end YangMillsGlobal.Proofs.CutoffEnhancement

end
