/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
public import YangMillsGlobal.Stochastic.CylindricalIntegration
public import YangMillsGlobal.Stochastic.CutoffQuadraticMean
import YangMillsGlobal.Stochastic.CutoffLinearModSolNormTwo
import YangMillsGlobal.Stochastic.CylindricalTimeLocalization
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Copy-variable integrals for the first two cubic contractions -/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

section TestedContractions

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal. The two scalar copy contractions of three tested linear fields
are integrable and are represented by the surviving Wiener rows. -/
theorem cutoffDerivative_testedFirstContractions
    (I : Inputs S χ Ω) [IsProbabilityMeasure I.P]
    (hW : IsCylindricalWiener I.filtration I.P I.W)
    {X Z U : Ω → ℝ} {f g h : cylindricalIntervalClosure Y}
    (hX : X =ᵐ[I.P] hW.cylindricalIntegration f)
    (hZ : Z =ᵐ[I.P] hW.cylindricalIntegration g)
    (hU : U =ᵐ[I.P] hW.cylindricalIntegration h) :
    (∀ ω, Integrable (fun η => X η * Z η * U ω) I.P ∧
      Integrable (fun η => X η * Z ω * U η) I.P) ∧
    (fun ω => ∫ η, X η * Z η * U ω ∂I.P) =ᵐ[I.P]
      hW.cylindricalIntegration (inner ℝ f g • h) ∧
    (fun ω => ∫ η, X η * Z ω * U η ∂I.P) =ᵐ[I.P]
      hW.cylindricalIntegration (inner ℝ f h • g) := by
  have h12 := cutoffQuadratic_testedPair I hW hX hZ
  have h13 := cutoffQuadratic_testedPair I hW hX hU
  have hreorder (ω η : Ω) : X η * Z ω * U η = X η * U η * Z ω := by ring
  refine ⟨fun ω => ⟨h12.1.mul_const _, ?_⟩, ?_, ?_⟩
  · simpa only [hreorder] using h13.1.mul_const (Z ω)
  · rw [map_smul]
    filter_upwards [hU, Lp.coeFn_smul (inner ℝ f g) (hW.cylindricalIntegration h)]
      with ω hω hs
    rw [integral_mul_const, h12.2.1, hs, Pi.smul_apply, smul_eq_mul, ← hω]
  · rw [map_smul]
    filter_upwards [hZ, Lp.coeFn_smul (inner ℝ f h) (hW.cylindricalIntegration g)]
      with ω hω hs
    simp_rw [hreorder]
    rw [integral_mul_const, h13.2.1, hs, Pi.smul_apply, smul_eq_mul, ← hω]

/-- Internal. Integrating a jointly measurable scalar first-chaos field
commutes with the closed cylindrical integral. -/
theorem cutoffDerivative_integral_cylindricalRow
    (I : Inputs S χ Ω) [IsProbabilityMeasure I.P]
    (hW : IsCylindricalWiener I.filtration I.P I.W)
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
    {G : A × Ω → ℝ} {F : A → cylindricalIntervalClosure Y}
    (hG : Measurable G) (hF : Integrable F μ)
    (hRep : ∀ᵐ a ∂μ, (fun ω => G (a, ω)) =ᵐ[I.P] hW.cylindricalIntegration (F a)) :
    Integrable G (μ.prod I.P) ∧
    (fun ω => ∫ a, G (a, ω) ∂μ) =ᵐ[I.P] hW.cylindricalIntegration (∫ a, F a ∂μ) := by
  let : CompleteSpace (cylindricalIntervalClosure Y) :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure.completeSpace_coe
  let L := hW.cylindricalIntegration.toContinuousLinearMap
  obtain ⟨hi, he⟩ :=
    integrable_and_ae_integral_eq_integral_Lp_two_of_joint (L.integrable_comp hF) hG hRep
  rw [L.integral_comp_comm hF] at he
  exact ⟨hi, he⟩

end TestedContractions

section CopyDuhamel

variable {A Ω E : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure A} {P : Measure Ω} [IsFiniteMeasure μ] [SFinite P]

/-- Internal. An integrable source for a copy integral can be verified by
integrating in the copy variable first, using a uniform sectional L¹ bound. -/
theorem integrable_cutoffDerivativeCopyIntegral {G : A × Ω → E}
    (hG : StronglyMeasurable G) (C : ℝ)
    (hsec : ∀ a, Integrable (fun η => G (a, η)) P)
    (hbound : ∀ a, (∫ η, ‖G (a, η)‖ ∂P) ≤ C) :
    Integrable G (μ.prod P) ∧ Integrable (fun η => ∫ a, G (a, η) ∂μ) P ∧
    (∫ η, ∫ a, G (a, η) ∂μ ∂P) = ∫ a, ∫ η, G (a, η) ∂P ∂μ := by
  have hi : Integrable G (μ.prod P) := by
    refine (integrable_prod_iff hG.aestronglyMeasurable).2
      ⟨ae_of_all _ hsec, (integrable_const C).mono'
        hG.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    refine ae_of_all _ fun a => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun η => norm_nonneg (G (a, η)))]
    exact hbound a
  exact ⟨hi, hi.integral_prod_right,
    (integral_integral_swap (f := fun a η => G (a, η)) hi).symm⟩

end CopyDuhamel

section Holder

variable {A Ω E F G : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {μ : Measure A} {P : Measure Ω} [IsFiniteMeasure μ] [SFinite P]

/-- Internal. Uniform sectional second moments give product integrability of a
copy integrand bounded by the product of the two sections. -/
theorem integrable_copyIntegral_of_L2
    {V : A × Ω → E} {X : A × Ω → F} {Z : A × Ω → G}
    (hV : StronglyMeasurable V) (hX : StronglyMeasurable X) (hZ : StronglyMeasurable Z)
    {D : ℝ} (hD : 0 ≤ D) {R B : ℝ≥0∞} (hR : R < ⊤) (hB : B < ⊤)
    (hR' : ∀ a, eLpNorm (fun η => X (a, η)) 2 P ≤ R)
    (hB' : ∀ a, eLpNorm (fun η => Z (a, η)) 2 P ≤ B)
    (hBound : ∀ a η, ‖V (a, η)‖ ≤ D * ‖X (a, η)‖ * ‖Z (a, η)‖) :
    Integrable V (μ.prod P) := by
  let : HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  let C := ENNReal.ofReal D * R * B
  have hC : C < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR) hB
  have hb (a : A) : eLpNorm (fun η => V (a, η)) 1 P ≤ C := by
    have hcont : Continuous (fun p : F × G => D * ‖p.1‖ * ‖p.2‖) :=
      (continuous_fst.norm.const_mul D).mul continuous_snd.norm
    have hx : AEStronglyMeasurable (fun η => X (a, η)) P :=
      (hX.comp_measurable (measurable_prodMk_left (x := a))).aestronglyMeasurable
    have hz : AEStronglyMeasurable (fun η => Z (a, η)) P :=
      (hZ.comp_measurable (measurable_prodMk_left (x := a))).aestronglyMeasurable
    let d : ℝ≥0 := ⟨D, hD⟩
    have hcoeff : (d : ℝ≥0∞) ≤ ENNReal.ofReal D := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact le_rfl
    refine (eLpNorm_mono_ae_real
      (hV.comp_measurable (measurable_prodMk_left (x := a))).aestronglyMeasurable
      (ae_of_all _ fun η => hBound a η)).trans
      ((eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1)
        (fun (x : F) (z : G) => D * ‖x‖ * ‖z‖) d hcont hx hz
        (ae_of_all _ fun η => ?_)).trans
          (mul_le_mul' (mul_le_mul' hcoeff (hR' a)) (hB' a)))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rfl
  have hi (a : A) : Integrable (fun η => V (a, η)) P :=
    memLp_one_iff_integrable.mp ((hb a).trans_lt hC)
  refine (integrable_cutoffDerivativeCopyIntegral hV C.toReal hi fun a => ?_).1
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
  rw [ENNReal.ofReal_toReal hC.ne,
    ofReal_integral_norm_eq_lintegral_enorm (hi a),
    ← eLpNorm_one_eq_lintegral_enorm (hi a).aestronglyMeasurable]
  exact hb a

end Holder

section ActualFields

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y

/-- Internal. Resonant pairs of Duhamel and terminal derivative bands. -/
abbrev Resonance (T θ : ℝ) :=
  {v : ℕ × ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧
    lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
    ¬ (2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ) ∧
    ¬ (2 : ℝ) ^ v.2 ≤ ((2 : ℝ) ^ v.1) ^ (1 - θ)}

/-- Internal. The finite set of resonant pairs contributing at cutoff `m`. -/
@[expose] noncomputable def resonances (T θ : ℝ) (m : ℕ) : Finset (Resonance T θ) :=
  ((Finset.range (2 * (m + 1) + 1)) ×ˢ (Finset.range (m + 2))).preimage Subtype.val
    Subtype.val_injective.injOn

private theorem right_gt_of_not_mem_resonances {T θ : ℝ} {m : ℕ} (hθ : θ ≤ 1 / 2)
    (v : Resonance T θ) (hv : v ∉ resonances T θ m) : m + 1 < v.1.2 := by
  classical
  by_contra! h
  have h' := lt_of_not_ge v.property.2.2.2
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast] at h'
  have hh := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h'
  have ha : (0 : ℝ) ≤ v.1.1 := Nat.cast_nonneg _
  have hb : (v.1.2 : ℝ) ≤ m + 1 := by exact_mod_cast h
  have hcap : (v.1.1 : ℝ) ≤ 2 * (m + 1) := by nlinarith
  have hc : v.1.1 ≤ 2 * (m + 1) := by exact_mod_cast hcap
  exact hv (by
    simp [resonances, Nat.lt_succ_of_le hc, show v.1.2 < m + 2 by omega])

private theorem cutoffBand_covD_eq_zero_of_cap
    (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (ω : Ω) {m j : ℕ} (hj : m + 1 < j) (l : Fin 2) (t : ℝ) (x : Torus2) :
    covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear j t) x = 0 := by
  have hzero : (I.D ϰ ω m).ansatz.linear j t = 0 := by
    funext y
    rw [cutoffLinear_eq_raw I hχ hρ]
    simp only [cutoffLinearConn, cutoffLinearHiggs,
      cutoffLinearBlock_eq_zero_above_cap _ _ hχ hρ (show m + 2 ≤ j by omega) t y,
      map_zero, add_zero, Pi.zero_apply]
  simp [hzero, covD, torusPartial]

/-- Internal. The original derivative triple is the sum over its finite cutoff support. -/
theorem derivativeTriple_eq_cutoffSum
    (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    {ϰ : ℝ} (hθ : thetaOf ϰ ≤ 1 / 2) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2)
    (m : ℕ) (a b c : Ω) (t : ℝ) (x : Torus2) :
    derivativeTriple I ϰ Q k l m a b c t x =
      ∑ v ∈ resonances I.T (thetaOf ϰ) m,
        dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ v.1.1)
          (fun s y => Q (I.L a m s y) (covD (yAct S) (I.B s) k (I.L b m s) y)) t x ⊗ₜ[ℝ]
        covD (yAct S) (I.B t) l ((I.D ϰ c m).ansatz.linear v.1.2 t) x := by
  unfold derivativeTriple
  apply tsum_eq_sum
  intro v hv
  rw [cutoffBand_covD_eq_zero_of_cap I hχ hρ ϰ c
    (right_gt_of_not_mem_resonances hθ v hv) l t x, TensorProduct.tmul_zero]

/-- Internal. The Duhamel blocks of the deterministic quadratic mean paired
with the surviving derivative bands. -/
@[expose] noncomputable def cutoffDerivativeMeanTriple (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  let d (j : ℕ) := (2 : ℝ) ^ j
  let θ := thetaOf ϰ
  let R := {v : ℕ × ℕ // lowDyadicScale I.T ≤ d v.1 ∧ lowDyadicScale I.T ≤ d v.2 ∧
    ¬ d v.1 ≤ (d v.2) ^ (1 - θ) ∧ ¬ d v.2 ≤ (d v.1) ^ (1 - θ)}
  ∑' v : R, dyadicDuhamel (yKernel I.q I.p) χ (d v.1.1)
    (cutoffQuadraticForcingMean I Q k m) t x ⊗ₜ[ℝ]
      covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear v.1.2 t) x

/-- Internal. The propagated mean paired with the derivative has finite cutoff support. -/
theorem cutoffDerivativeMeanTriple_eq_cutoffSum
    (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    {ϰ : ℝ} (hθ : thetaOf ϰ ≤ 1 / 2) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2)
    (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) :
    cutoffDerivativeMeanTriple I ϰ Q k l ω m t x =
      ∑ v ∈ resonances I.T (thetaOf ϰ) m,
        dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ v.1.1)
          (cutoffQuadraticForcingMean I Q k m) t x ⊗ₜ[ℝ]
        covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear v.1.2 t) x := by
  unfold cutoffDerivativeMeanTriple
  apply tsum_eq_sum
  intro v hv
  rw [cutoffBand_covD_eq_zero_of_cap I hχ hρ ϰ ω
    (right_gt_of_not_mem_resonances hθ v hv) l t x, TensorProduct.tmul_zero]

/-- Internal. Small roughness parameters are admissible for the contraction rows. -/
theorem eventually_small_contraction_parameters :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      0 < kappaOf ϰ ∧ kappaOf ϰ < 1 ∧ thetaOf ϰ ≤ 1 / 2 := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 2))] with ϰ h₀ h₁
  have hp : 0 < ϰ := h₀
  have hsmall : ϰ < 1 / 2 := h₁
  have hϰ₁ : ϰ < 1 := hsmall.trans (by norm_num)
  refine ⟨pow_pos hp _, pow_lt_one₀ hp.le hϰ₁ (by decide), ?_⟩
  exact ((pow_le_pow_of_le_one hp.le hϰ₁.le (by decide : 1 ≤ (16 : ℕ))).trans_eq
    (pow_one _)).trans hsmall.le

private abbrev Cylinder (T : ℝ) := Icc (0 : ℝ) T × Torus2

private theorem cutoffCopy_linear_versions
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) (k l : Fin 2)
    (hmom : ∀ w ∈ ([[], [some k], [some l]] : List (List (Option (Fin 2)))),
      ∀ j : ℕ, ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ z : Cylinder I.T,
        eLpNorm (fun ω => spaceTimeDerivativeWord (yAct S) I.B I.T
          ((I.D ϰ ω m).ansatz.linear j) w z.1 z.2) 2 I.P ≤ A) :
    ∃ (X Z : Ω × Cylinder I.T → Y) (U : ℕ → Ω × Cylinder I.T → Y) (A : ℝ≥0∞),
      A < ⊤ ∧ StronglyMeasurable X ∧ StronglyMeasurable Z ∧
      (∀ j, StronglyMeasurable (U j)) ∧
      (∀ ω, Continuous (fun z => X (ω, z)) ∧ Continuous (fun z => Z (ω, z))) ∧
      (∀ z : Cylinder I.T, eLpNorm (fun ω => X (ω, z)) 2 I.P ≤ A ∧
        eLpNorm (fun ω => Z (ω, z)) 2 I.P ≤ A) ∧
      (∀ j z, eLpNorm (fun ω => U j (ω, z)) 2 I.P < ⊤) ∧
      ∀ᵐ ω ∂I.P, ∀ (z : Cylinder I.T), 0 < (z.1 : ℝ) →
        X (ω, z) = I.L ω m z.1 z.2 ∧
        Z (ω, z) = covD (yAct S) (I.B z.1) k (I.L ω m z.1) z.2 ∧
        ∀ j, U j (ω, z) = covD (yAct S) (I.B z.1) l ((I.D ϰ ω m).ansatz.linear j z.1) z.2 := by
  classical
  let s := cappedScales I.T (m + 1)
  let w (i : Fin 3) : List (Option (Fin 2)) := ![[], [some k], [some l]] i
  have hw (i : Fin 3) : w i ∈ ([[], [some k], [some l]] : List (List (Option (Fin 2)))) := by
    fin_cases i <;> simp [w]
  choose F hF hFc hEq using fun (i : Fin 3) j =>
    exists_joint_cutoffLinearWord I hχ hT₀ hκ hκ₁ hI m j (w i)
  choose B hB hBd using fun (i : Fin 3) j => hmom (w i) (hw i) j
  let V (i : Fin 3) (p : Ω × Cylinder I.T) := ∑ j ∈ s, F i j p
  have hV (i : Fin 3) : StronglyMeasurable (V i) := by
    convert Finset.stronglyMeasurable_sum s (fun j _ => hF i j) using 1
    funext p
    rw [Finset.sum_apply]
  have hVc (i : Fin 3) (ω : Ω) : Continuous (fun z => V i (ω, z)) :=
    continuous_finsetSum s fun j _ => hFc i j ω
  have hNorm (i : Fin 3) (j : ℕ) (z : Cylinder I.T) :
      eLpNorm (fun ω => F i j (ω, z)) 2 I.P ≤ B i j := by
    refine (eLpNorm_congr_ae ((hEq i j).mono fun ω hω => hω z)).le.trans (hBd i j z)
  have hSum (i : Fin 3) (z : Cylinder I.T) :
      eLpNorm (fun ω => V i (ω, z)) 2 I.P ≤ ∑ j ∈ s, B i j := by
    have he : (fun ω => V i (ω, z)) = ∑ j ∈ s, fun ω => F i j (ω, z) := by
      funext ω
      rw [Finset.sum_apply]
    rw [he]
    exact (eLpNorm_sum_le (μ := I.P) (p := 2) (by norm_num)).trans
      (Finset.sum_le_sum fun j _ => hNorm i j z)
  let A := (∑ j ∈ s, B 0 j) + ∑ j ∈ s, B 1 j
  have hA : A < ⊤ := ENNReal.add_lt_top.2
    ⟨ENNReal.sum_lt_top.2 fun j _ => hB 0 j, ENNReal.sum_lt_top.2 fun j _ => hB 1 j⟩
  refine ⟨V 0, V 1, F 2, A, hA, hV 0, hV 1, hF 2,
    fun ω => ⟨hVc 0 ω, hVc 1 ω⟩, fun z => ⟨(hSum 0 z).trans le_self_add,
      (hSum 1 z).trans le_add_self⟩, fun j z => (hNorm 2 j z).trans_lt (hB 2 j), ?_⟩
  obtain ⟨_, _, hReal⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  filter_upwards [hReal, ae_all_iff.2 fun i => ae_all_iff.2 (hEq i)] with ω hω hFω z hz
  have hL : I.L ω m = ∑ j ∈ s, (I.D ϰ ω m).ansatz.linear j := by
    funext r y
    unfold Inputs.L cutoffLinearSum linSum
    simp only [Finset.sum_apply, s]
    exact Finset.sum_congr rfl fun j _ =>
      (cutoffLinear_eq_raw I hχ hI.2.2.2.1 ϰ ω m j r y).symm
  have hD : covD (yAct S) (I.B z.1) k (I.L ω m z.1) z.2 =
      ∑ j ∈ s, covD (yAct S) (I.B z.1) k ((I.D ϰ ω m).ansatz.linear j z.1) z.2 := by
    rw [hL]
    simpa only [spaceTimeDerivativeWord, Finset.sum_apply] using congrFun
      (spaceTimeDerivativeWord_finset_sum s
        (fun j _ => isParabolicC10On_of_contDiffOn (yAct S) hI.2.2.2.2.1.1.2.1.1
          (hω m j).1) (w := [some k]) (by simp [parabolicOrder]) (z.1 : ℝ) ⟨hz, z.1.2.2⟩) z.2
  refine ⟨?_, ?_, fun j => hFω 2 j z⟩
  · rw [hL, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hFω 0 j z
  · rw [hD]
    exact Finset.sum_congr rfl fun j _ => hFω 1 j z

/-- Internal. The whole cutoff linear field vanishes up to its initial cutoff time. -/
theorem cutoffCopy_early_zero (I : Inputs S χ Ω) (hρ : I.ρ ∈ mollifierClass)
    (ω : Ω) (m : ℕ) {s : ℝ} (hs : s ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2) : I.L ω m s = 0 := by
  funext y
  unfold Inputs.L cutoffLinearSum linSum
  exact Finset.sum_eq_zero fun j _ => by
    simp only [cutoffLinearConn, cutoffLinearHiggs,
      cutoffLinearBlock_eq_zero_of_early _ _ hρ m j hs y, map_zero, add_zero]

/-- Internal. An input vanishing up to the cutoff scale localizes a Duhamel block to
a compact subset of the strictly positive source interval. -/
theorem cutoffCopy_compactDuhamel
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hI : I.Admissible C₀ ϰ T₀)
    (hχ : χ ∈ dyadicCutoffClass) (m j : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    let δ := (((2 : ℝ) ^ m)⁻¹) ^ 2
    let N := (2 : ℝ) ^ j
    let D := Icc δ (t - (1 / 16) / N ^ 2) ×ˢ (univ : Set Torus2)
    let J (z : ℝ × Torus2) := dyadicKernel (yKernel I.q I.p) χ N t x z.1 z.2
    D ⊆ Ioo 0 t ×ˢ (univ : Set Torus2) ∧ ContinuousOn J D ∧
      ∀ (f : ℝ → Torus2 → Y), (∀ s ≤ δ, ∀ y, f s y = 0) →
        dyadicDuhamel (yKernel I.q I.p) χ N f t x = ∫ z in D, J z (f z.1 z.2) := by
  intro δ N D J
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hN : 0 < N ^ 2 := by dsimp [N]; positivity
  have hcut : 0 < (1 / 16 : ℝ) / N ^ 2 := by positivity
  have hSub : D ⊆ Ioo 0 t ×ˢ (univ : Set Torus2) := fun z hz =>
    ⟨⟨hδ.trans_le hz.1.1, hz.1.2.trans_lt (sub_lt_self _ hcut)⟩, hz.2⟩
  have hK : IsPositiveGapSmooth (yKernel I.q I.p) I.T :=
    isPositiveGapSmooth_yKernel hI.2.2.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2.1
  have hc : ContinuousOn (fun z : ℝ × Torus2 => yKernel I.q I.p z.1 z.2 t x)
      (Ioo 0 t ×ˢ (univ : Set Torus2)) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    apply continuousOn_torus_slab_of_lift
      (f := fun z : ℝ × Torus2 => yKernel I.q I.p z.1 z.2 t (torusProj ξ))
    let L (z : ℝ × (Fin 2 → ℝ)) := (z.1, z.2, t, ξ)
    have hL : Continuous L := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    have hmap : MapsTo L (Ioo 0 t ×ˢ (univ : Set (Fin 2 → ℝ)))
        {p : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) | 0 < p.1 ∧
          p.1 < p.2.2.1 ∧ p.2.2.1 ≤ I.T} := fun _ hz => ⟨hz.1.1, hz.1.2, ht.2⟩
    let K₀ (p : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) :=
      yKernel I.q I.p p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)
    have hc₀ : ContinuousOn K₀ {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ I.T} :=
      hK.continuousOn
    change ContinuousOn (K₀ ∘ L) (Ioo 0 t ×ˢ univ)
    exact hc₀.comp hL.continuousOn hmap
  refine ⟨hSub, ?_, ?_⟩
  · exact ((hχ.1.continuous.comp ((continuous_const.sub continuous_fst).const_mul _)).continuousOn
      |>.smul hc).mono hSub
  · intro f hf
    unfold dyadicDuhamel
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioo.prod MeasurableSet.univ) hSub
    intro z hz
    by_cases he : z.1 < δ
    · rw [hf z.1 he.le z.2, map_zero]
    · have hhi : t - (1 / 16 : ℝ) / N ^ 2 < z.1 := by
        by_contra! h'
        exact hz.2 ⟨⟨le_of_not_gt he, h'⟩, mem_univ _⟩
      have hlag : N ^ 2 * (t - z.1) < 1 / 16 := by
        rw [mul_comm]
        exact (lt_div_iff₀ hN).1 (by linarith)
      have hzχ : χ (N ^ 2 * (t - z.1)) = 0 := by
        by_contra h
        exact (not_le_of_gt hlag) (hχ.2.2.1 h).1
      simp [dyadicKernel, dyadicCutoffN, hzχ, N]

private theorem integrable_copyBands
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (hχ : χ ∈ dyadicCutoffClass)
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m j b : ℕ)
    {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2)
    {X Z U : Ω × Cylinder I.T → Y} (hX : StronglyMeasurable X)
    (hZ : StronglyMeasurable Z) (hU : StronglyMeasurable U)
    (hCont : ∀ ω, Continuous (fun z => X (ω, z)) ∧ Continuous (fun z => Z (ω, z)))
    {A : ℝ≥0∞} (hA : A < ⊤)
    (hMom : ∀ z : Cylinder I.T, eLpNorm (fun ω => X (ω, z)) 2 I.P ≤ A ∧
      eLpNorm (fun ω => Z (ω, z)) 2 I.P ≤ A)
    (hMomU : ∀ z, eLpNorm (fun ω => U (ω, z)) 2 I.P < ⊤)
    (hEq : ∀ᵐ ω ∂I.P, ∀ z : Cylinder I.T, 0 < (z.1 : ℝ) →
      X (ω, z) = I.L ω m z.1 z.2 ∧
      Z (ω, z) = covD (yAct S) (I.B z.1) k (I.L ω m z.1) z.2 ∧
      U (ω, z) = covD (yAct S) (I.B z.1) l ((I.D ϰ ω m).ansatz.linear b z.1) z.2) :
    let F (a b : Ω) := dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j)
      (fun s y => Q (I.L a m s y) (covD (yAct S) (I.B s) k (I.L b m s) y)) t x
    let U₀ (ω : Ω) := covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear b t) x
    (∀ ω, Integrable (fun η => F η η ⊗ₜ[ℝ] U₀ ω) I.P ∧
      (∫ η, F η η ⊗ₜ[ℝ] U₀ ω ∂I.P) =
        dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j)
          (cutoffQuadraticForcingMean I Q k m) t x ⊗ₜ[ℝ] U₀ ω) ∧
    ∀ᵐ ω ∂I.P, Integrable (fun η => F η ω ⊗ₜ[ℝ] U₀ η) I.P := by
  intro F U₀
  let : IsProbabilityMeasure I.P := hI.1
  let δ := (((2 : ℝ) ^ m)⁻¹) ^ 2
  let N := (2 : ℝ) ^ j
  let D := Icc δ (t - (1 / 16) / N ^ 2) ×ˢ (univ : Set Torus2)
  let J (z : ℝ × Torus2) := dyadicKernel (yKernel I.q I.p) χ N t x z.1 z.2
  obtain ⟨hSub, hJ, hF⟩ := cutoffCopy_compactDuhamel I hI hχ m j ht x
  have hD : MeasurableSet D := measurableSet_Icc.prod MeasurableSet.univ
  have hDc : IsCompact D := isCompact_Icc.prod isCompact_univ
  let : CompactSpace D := isCompact_iff_compactSpace.mp hDc
  let μ : Measure D := volume.comap Subtype.val
  let : IsFiniteMeasure μ := ⟨by
    change (volume : Measure (ℝ × Torus2)).comap Subtype.val (univ : Set D) < ⊤
    rw [Measure.comap_apply _ Subtype.val_injective
      (MeasurableEmbedding.subtype_coe hD).measurableSet_image' _ MeasurableSet.univ,
      image_univ, Subtype.range_coe]
    exact hDc.measure_lt_top⟩
  let i (z : D) : Cylinder I.T :=
    (⟨z.1.1, (hSub z.2).1.1.le, (hSub z.2).1.2.le.trans ht.2⟩, z.1.2)
  have hi : Continuous i :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  let v : Cylinder I.T := (⟨t, ht.1.le, ht.2⟩, x)
  let L := Q.toContinuousBilinearMap
  obtain ⟨Cq, hCq, hQ⟩ := L.isBoundedBilinearMap.bound
  have hJc : Continuous (fun z : D => J z.1) := continuousOn_iff_continuous_domRestrict.1 hJ
  obtain ⟨C, hC⟩ := hDc.exists_bound_of_continuousOn hJ
  let H (a b : Ω) (z : D) := J z.1 (L (X (a, i z)) (Z (b, i z)))
  have hH (a b : Ω) : Continuous (H a b) := by
    exact hJc.clm_apply (L.continuous₂.comp
      (((hCont a).1.comp hi).prodMk ((hCont b).2.comp hi)))
  have hNorm (a b : Ω) (z : D) :
      ‖H a b z‖ ≤ (max C 0 * Cq) * ‖X (a, i z)‖ * ‖Z (b, i z)‖ := by
    calc
      _ ≤ ‖J z.1‖ * ‖L (X (a, i z)) (Z (b, i z))‖ := (J z.1).le_opNorm _
      _ ≤ max C 0 * (Cq * ‖X (a, i z)‖ * ‖Z (b, i z)‖) := by
        gcongr
        · exact (hC _ z.2).trans (le_max_left _ _)
        · exact hQ _ _
      _ = _ := by ring
  let G₁ (p : D × Ω) := H p.2 p.2 p.1
  let a (p : D × Ω) := X (p.2, i p.1)
  let z (p : D × Ω) := Z (p.2, i p.1)
  have hjm : StronglyMeasurable (fun p : D × Ω => J p.1.1) :=
    hJc.stronglyMeasurable.comp_measurable measurable_fst
  have ha : StronglyMeasurable a := hX.comp_measurable
    (measurable_snd.prodMk (hi.measurable.comp measurable_fst))
  have hz : StronglyMeasurable z := hZ.comp_measurable
    (measurable_snd.prodMk (hi.measurable.comp measurable_fst))
  have hApply : Continuous
      (fun q : (Y →L[ℝ] Y) × Y => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hme₁ : StronglyMeasurable G₁ := hApply.comp_stronglyMeasurable
    (hjm.prodMk (L.continuous₂.comp_stronglyMeasurable (ha.prodMk hz)))
  have hInt₁ : Integrable G₁ (μ.prod I.P) :=
    integrable_copyIntegral_of_L2 hme₁ ha hz (D := max C 0 * Cq)
      (by positivity) hA hA (fun q => (hMom (i q)).1) (fun q => (hMom (i q)).2)
      (fun q η => hNorm η η q)
  have hTensor (a b : Ω) (v₀ : Y) :
      (∫ q, H a b q ⊗ₜ[ℝ] v₀ ∂μ) = (∫ q, H a b q ∂μ) ⊗ₜ[ℝ] v₀ := by
    let M := ((TensorProduct.mk ℝ Y Y).flip v₀).toContinuousLinearMap
    exact M.integral_comp_comm
      ((hH a b).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hRewrite (a b : Ω)
      (ha : ∀ q : D, X (a, i q) = I.L a m q.1.1 q.1.2)
      (hb : ∀ q : D, Z (b, i q) = covD (yAct S) (I.B q.1.1) k (I.L b m q.1.1) q.1.2) :
      (∫ q, H a b q ∂μ) = F a b := by
    dsimp only [F]
    rw [hF _ (fun s hs y => by
      rw [cutoffCopy_early_zero I hI.2.2.2.1 a m hs]
      simp), ← integral_subtype_comap hD]
    exact integral_congr_ae (ae_of_all _ fun q => by
      change J q.1 (L (X (a, i q)) (Z (b, i q))) = _
      rw [ha q, hb q]
      rfl)
  have hEq₁ : (fun η => ∫ q, G₁ (q, η) ∂μ) =ᵐ[I.P] fun η => F η η := by
    filter_upwards [hEq] with η hη
    exact hRewrite η η (fun q => (hη (i q) (hSub q.2).1.1).1)
      (fun q => (hη (i q) (hSub q.2).1.1).2.1)
  have hIntF : Integrable (fun η => F η η) I.P := hInt₁.integral_prod_right.congr hEq₁
  constructor
  · intro ω
    let T₁ := ((TensorProduct.mk ℝ Y Y).flip (U₀ ω)).toContinuousLinearMap
    refine ⟨T₁.integrable_comp hIntF, ?_⟩
    change (∫ η, T₁ (F η η) ∂I.P) = T₁ _
    rw [T₁.integral_comp_comm hIntF, ← integral_congr_ae hEq₁,
      ← integral_integral_swap (f := fun q η => G₁ (q, η)) hInt₁]
    congr 1
    rw [hF _ (fun s hs y => by
      simp [cutoffQuadraticForcingMean, cutoffCopy_early_zero I hI.2.2.2.1 _ m hs]),
      ← integral_subtype_comap hD]
    apply integral_congr_ae
    refine ae_of_all _ fun q => ?_
    have hq := (hSub q.2).1
    let f (η : Ω) := Q (I.L η m q.1.1 q.1.2)
      (covD (yAct S) (I.B q.1.1) k (I.L η m q.1.1) q.1.2)
    have hf : Integrable f I.P := integrable_cutoffQuadraticForcing I hχ hT₀ hκ hκ₁ hI
      Q k m ⟨hq.1, hq.2.le.trans ht.2⟩ q.1.2
    change (∫ η, G₁ (q, η) ∂I.P) = J q.1 (∫ η, f η ∂I.P)
    rw [← (J q.1).integral_comp_comm hf]
    apply integral_congr_ae
    filter_upwards [hEq] with η hη
    change J q.1 (L (X (η, i q)) (Z (η, i q))) = J q.1 (f η)
    rw [(hη (i q) hq.1).1, (hη (i q) hq.1).2.1]
    rfl
  · filter_upwards [hEq] with ω hω
    let G₂ (p : D × Ω) := H p.2 ω p.1 ⊗ₜ[ℝ] U (p.2, v)
    let u (p : D × Ω) := U (p.2, v)
    have hu : StronglyMeasurable u := hU.comp_measurable (measurable_snd.prodMk measurable_const)
    have hzω : StronglyMeasurable (fun p : D × Ω => Z (ω, i p.1)) :=
      ((hCont ω).2.comp hi).stronglyMeasurable.comp_measurable measurable_fst
    have hme₂ : StronglyMeasurable G₂ := TensorProduct.continuous_tmul.comp_stronglyMeasurable
      ((hApply.comp_stronglyMeasurable
        (hjm.prodMk (L.continuous₂.comp_stronglyMeasurable (ha.prodMk hzω)))).prodMk hu)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn ((hCont ω).2.continuousOn)
    have hInt₂ : Integrable (fun η => ∫ q, G₂ (q, η) ∂μ) I.P :=
      (integrable_copyIntegral_of_L2 hme₂ ha hu (D := max C 0 * Cq * max B 0)
        (by positivity) hA (hMomU v) (fun q => (hMom (i q)).1) (fun _ => le_rfl)
        (fun q η => by
          rw [TensorProduct.norm_tmul]
          calc
            _ ≤ ((max C 0 * Cq) * ‖X (η, i q)‖ * max B 0) * ‖U (η, v)‖ := by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              exact (hNorm η ω q).trans
                (mul_le_mul_of_nonneg_left ((hB _ (mem_univ _)).trans (le_max_left _ _))
                  (by positivity))
            _ = _ := by dsimp [a, u]; ring)).integral_prod_right
    refine hInt₂.congr ?_
    filter_upwards [hEq] with η hη
    change (∫ q, H η ω q ⊗ₜ[ℝ] U (η, v) ∂μ) = _
    rw [hTensor, hRewrite η ω (fun q => (hη (i q) (hSub q.2).1.1).1)
      (fun q => (hω (i q) (hSub q.2).1.1).2.1), (hη v ht.1).2.2]

private theorem cutoffDerivativeContractions12and13_copy (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ _ =>
      ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m : ℕ)
        (t : ℝ) (_ht : t ∈ Ioc 0 I.T) (x : Torus2),
        (∀ ω, Integrable (fun η => derivativeTriple I ϰ Q k l m η η ω t x) I.P ∧
          contraction12 I ϰ Q k l ω m t x = cutoffDerivativeMeanTriple I ϰ Q k l ω m t x) ∧
        ∀ᵐ ω ∂I.P, Integrable (fun η => derivativeTriple I ϰ Q k l m η ω η t x) I.P) := by
  classical
  unfold UniformBound
  filter_upwards [cutoffLinearWord_moments S hχ] with C₀ hWord
  filter_upwards [hWord, eventually_small_contraction_parameters] with ϰ hWord hϰ
  obtain ⟨T₀, hT₀, C, hC, hMoment⟩ := hWord
  obtain ⟨hκ, hκ₁, hθ⟩ := hϰ
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI Q k l m t ht x
  have hWords (w : List (Option (Fin 2)))
      (hw : w ∈ ([[], [some k], [some l]] : List (List (Option (Fin 2))))) (j : ℕ) :
      ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ z : Cylinder I.T,
        eLpNorm (fun ω => spaceTimeDerivativeWord (yAct S) I.B I.T
          ((I.D ϰ ω m).ansatz.linear j) w z.1 z.2) 2 I.P ≤ B := by
    have hw' : parabolicOrder w ≤ 13 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> norm_num [parabolicOrder]
    refine ⟨ENNReal.ofReal (C * I.T ^ (-deltaLossOf ϰ) *
      ((2 : ℝ) ^ j) ^ parabolicOrder w * Real.sqrt 2), ENNReal.ofReal_lt_top, fun z => ?_⟩
    simpa using (hMoment I hI m j w hw').1 z.2 z.1 z.1.2 2 le_rfl
  obtain ⟨X, Z, U, A, hA, hX, hZ, hU, hCont, hMom, hMomU, hEq⟩ :=
    cutoffCopy_linear_versions I hχ hT₀.2 hκ hκ₁ hI m k l hWords
  have hBands (v : Resonance I.T (thetaOf ϰ)) :=
    integrable_copyBands I hI hχ hT₀.2 hκ hκ₁ Q k l m v.1.1 v.1.2 ht x hX hZ (hU v.1.2) hCont
      hA hMom (hMomU v.1.2)
      (hEq.mono fun ω hω z hz => ⟨(hω z hz).1, (hω z hz).2.1, (hω z hz).2.2 v.1.2⟩)
  constructor
  · intro ω
    simp_rw [derivativeTriple_eq_cutoffSum I hχ hI.2.2.2.1 hθ]
    refine ⟨integrable_finsetSum _ fun v _ => ((hBands v).1 ω).1, ?_⟩
    rw [contraction12, cutoffDerivativeMeanTriple_eq_cutoffSum I hχ hI.2.2.2.1 hθ]
    simp_rw [derivativeTriple_eq_cutoffSum I hχ hI.2.2.2.1 hθ]
    rw [integral_finsetSum _ (fun v _ => ((hBands v).1 ω).1)]
    exact Finset.sum_congr rfl fun v _ => ((hBands v).1 ω).2
  · filter_upwards [ae_all_iff.2 (fun v => (hBands v).2)] with ω hω
    simp_rw [derivativeTriple_eq_cutoffSum I hχ hI.2.2.2.1 hθ]
    exact integrable_finsetSum _ fun v _ => hω v

/-- Internal. The two copied-sample integrals are almost surely Bochner integrals. -/
theorem cutoffDerivativeContractions12and13_integrable (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ _ =>
      ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m : ℕ)
        (t : ℝ) (_ht : t ∈ Ioc 0 I.T) (x : Torus2),
        ∀ᵐ ω ∂I.P,
          Integrable (fun η => derivativeTriple I ϰ Q k l m η η ω t x) I.P ∧
          Integrable (fun η => derivativeTriple I ϰ Q k l m η ω η t x) I.P ∧
          contraction12 I ϰ Q k l ω m t x = cutoffDerivativeMeanTriple I ϰ Q k l ω m t x) := by
  unfold UniformBound
  filter_upwards [cutoffDerivativeContractions12and13_copy S hχ] with C₀ h
  filter_upwards [h] with ϰ h
  obtain ⟨T₀, hT₀, C, hC, h⟩ := h
  refine ⟨T₀, hT₀, C, hC, fun I hI Q k l m t ht x => ?_⟩
  obtain ⟨h₁, h₂⟩ := h I hI Q k l m t ht x
  exact h₂.mono fun ω hω => ⟨(h₁ ω).1, hω, (h₁ ω).2⟩

/-- Internal. Pulling the first two copied leaves through Duhamel holds on the
whole positive terminal slab for every surviving sample. -/
theorem cutoffContraction12_eq_meanTriple (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ _ =>
      ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m : ℕ) (ω : _)
        (t : ℝ), t ∈ Ioc 0 I.T → ∀ x : Torus2,
          contraction12 I ϰ Q k l ω m t x = cutoffDerivativeMeanTriple I ϰ Q k l ω m t x) := by
  unfold UniformBound
  filter_upwards [cutoffDerivativeContractions12and13_copy S hχ] with C₀ h
  filter_upwards [h] with ϰ h
  obtain ⟨T₀, hT₀, C, hC, h⟩ := h
  exact ⟨T₀, hT₀, C, hC, fun I hI Q k l m ω t ht x => ((h I hI Q k l m t ht x).1 ω).2⟩

/-- Internal. Every scalar test of (12) is a closed first-chaos integral
at each fixed cutoff and positive cylinder point. -/
theorem cutoffDerivativeContraction12_firstChaos (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∀ {Ω : Type*} [MeasurableSpace Ω]
        (I : Inputs S χ Ω) (hI : I.Admissible C₀ ϰ T₀),
        letI : IsProbabilityMeasure I.P := hI.1
        ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m : ℕ) (t : ℝ)
          (_ht : t ∈ Ioc 0 I.T) (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ),
          ∃ F : cylindricalIntervalClosure Y,
            (fun ω => ℓ (contraction12 I ϰ Q k l ω m t x)) =ᵐ[I.P]
              hI.2.1.cylindricalIntegration F := by
  classical
  filter_upwards [cutoffDerivativeContractions12and13_integrable S hχ] with C₀ hCopy
  filter_upwards [hCopy, eventually_small_contraction_parameters] with ϰ hCopy hϰ
  obtain ⟨T₀, hT₀, _, _, hCopy⟩ := hCopy
  obtain ⟨hκ, hκ₁, hθ⟩ := hϰ
  refine ⟨T₀, hT₀, ?_⟩
  intro Ω _ I hI Q k l m t ht x ℓ
  let : IsProbabilityMeasure I.P := hI.1
  let W := hI.2.1
  let p (j : ℕ) := dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j)
    (cutoffQuadraticForcingMean I Q k m) t x
  let A (j : ℕ) : Y →L[ℝ] ℝ := ℓ.comp ((TensorProduct.mk ℝ Y Y (p j)).toContinuousLinearMap)
  choose F _ hRow using fun j : ℕ => exists_ae_cutoffLinearWord_rows I hχ hT₀.2
    hκ hκ₁ hI m j [some l] ht x
  let b (v : Resonance I.T (thetaOf ϰ)) := cylindricalVectorTest (F v.1.2) (A v.1.1)
  let s := resonances I.T (thetaOf ϰ) m
  have hTest (v : Resonance I.T (thetaOf ϰ)) :
      (fun ω => A v.1.1 (covD (yAct S) (I.B t) l
        ((I.D ϰ ω m).ansatz.linear v.1.2 t) x)) =ᵐ[I.P] W.cylindricalIntegration (b v) := by
    exact ((hRow v.1.2).fun_comp (A v.1.1)).trans
      (W.ae_apply_cylindricalVectorIntegral (F v.1.2) (A v.1.1))
  refine ⟨∑ v ∈ s, b v, ?_⟩
  rw [map_sum]
  filter_upwards [hCopy I hI Q k l m t ht x, ae_all_iff.2 hTest,
    Lp.coeFn_fun_finsetSum s (fun v => W.cylindricalIntegration (b v))]
    with ω hω hTestω hSum
  rw [hω.2.2, cutoffDerivativeMeanTriple_eq_cutoffSum I hχ hI.2.2.2.1 hθ, map_sum, hSum]
  exact Finset.sum_congr rfl fun v _ => hTestω v

end ActualFields

end YangMillsGlobal.Proofs.CutoffEnhancement
