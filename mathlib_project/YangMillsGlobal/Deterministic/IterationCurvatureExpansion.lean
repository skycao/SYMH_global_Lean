/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.IterationBackground
public import YangMillsGlobal.Frozen.Section5.ConnectionEnergyNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.HiggsCurrentForceNorm
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Setting.CovDivCurvature

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.MeanInequalities
import YangMillsGlobal.Deterministic.DecreaseEnergy
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundAdjointCovariance
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureEnergy
import YangMillsGlobal.YMFlow.RoughBackgroundHeatLpBounds
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The signed curvature expansion in the deterministic iteration -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def spatialL2 {E : Type*} [Norm E] (f : Torus2 → E) : ℝ :=
  Real.sqrt (∫ x, ‖f x‖ ^ 2)

private theorem eLpNorm_two_of_memLp {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, one_div, Real.rpow_two]

private theorem spatialL2_eq {E : Type*} [NormedAddCommGroup E] {f : Torus2 → E}
    (hf : Continuous f) : eLpNorm f 2 volume = ENNReal.ofReal (spatialL2 f) :=
  eLpNorm_two_of_memLp (hf.memLp_of_hasCompactSupport (.of_compactSpace _))

private theorem spatialL2_sq {E : Type*} [Norm E] (f : Torus2 → E) :
    spatialL2 f ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private theorem spatialL2_le {E : Type*} [NormedAddCommGroup E] {f : Torus2 → E} {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ x, ‖f x‖ ≤ A) :
    spatialL2 f ≤ Real.sqrt (volume (univ : Set Torus2)).toReal * A := by
  calc
    _ ≤ Real.sqrt (∫ _ : Torus2, A ^ 2) := Real.sqrt_le_sqrt
      (integral_mono_of_nonneg (f := fun x => ‖f x‖ ^ 2)
        (ae_of_all _ fun _ => sq_nonneg _) (integrable_const (A ^ 2))
        (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg (f x)) (h x) 2))
    _ = _ := by rw [integral_const, smul_eq_mul, measureReal_def, Real.sqrt_mul
      ENNReal.toReal_nonneg, Real.sqrt_sq hA]

private theorem integral_norm_le_spatialL2 {E : Type*} [NormedAddCommGroup E]
    {f : Torus2 → E} (hf : Continuous f) :
    (∫ x, ‖f x‖) ≤ Real.sqrt (volume (univ : Set Torus2)).toReal * spatialL2 f := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all volume fun _ : Torus2 => zero_le_one)
    (ae_of_all volume fun x => norm_nonneg (f x))
    (by simpa using (memLp_const (1 : ℝ) : MemLp (fun _ : Torus2 => (1 : ℝ)) 2 volume))
    (by simpa using hf.norm.memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞)) (.of_compactSpace _))
  simpa only [spatialL2, one_mul, Real.rpow_two, one_pow, integral_const, measureReal_def,
    smul_eq_mul, mul_one, Real.sqrt_eq_rpow] using h

private theorem positiveSlab_covD {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => covD act (B z.1) j (u z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  have ha := half_lt_self hz.1.1
  have hsub : Icc (z.1 / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ hs => ⟨(half_pos hz.1.1).trans_le hs.1, hs.2⟩) Subset.rfl
  refine ⟨Ioi (z.1 / 2) ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨ha, mem_univ _⟩, ?_⟩
  exact (contDiffOn_covD_torusLift act (ha.trans_le hz.1.2) (m := (⊤ : ℕ∞)) (u := u)
    (hB.mono hsub) (by simpa using hu.mono hsub) j).mono
    (fun _ hs => ⟨⟨hs.2.1.le, hs.1.1.2⟩, hs.1.2⟩)

private theorem continuityNorm_jet_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T a : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hnorm : deterministicContinuityNorm act B T a u < ⊤) {t : ℝ} (ht : t ∈ Ioc 0 T)
    (j : Fin 3) (x : Torus2) :
    deterministicForceJetSize act (B t) (u t) x j ≤
      (deterministicContinuityNorm act B T a u).toReal *
        t ^ (-(((j : ℕ) : ℝ) + a) / 2) := by
  let p := fun (j : Fin 3) (s : ℝ) (x : Torus2) =>
    ENNReal.ofReal (s ^ ((((j : ℕ) : ℝ) + a) / 2) *
      deterministicForceJetSize act (B s) (u s) x j)
  have hpoint : p j t x ≤ deterministicContinuityNorm act B T a u :=
    (le_iSup_of_le j (le_iSup_of_le t (le_iSup_of_le ht (le_iSup (p j t) x)))).trans
      (deterministicContinuityNorm_compare_pointwise_jets act hT hB hu).1
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hnorm.ne).mp hpoint
  rw [neg_div, Real.rpow_neg ht.1.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)).mpr (by simpa [p, mul_comm] using hreal)

private theorem mixedL2_lt_top_of_power {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T a d : ℝ} {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (ha : -1 < a * p.toReal) (hd : 0 ≤ d)
    {f : ℝ → Torus2 → E} (hf : Continuous (fun z : Ioc 0 T × Torus2 => f z.1 z.2))
    (hbound : ∀ s ∈ Ioc 0 T, ∀ x, ‖f s x‖ ≤ d * s ^ a) :
    eLpNorm (fun s => eLpNorm (f s) 2 volume) p (volume.restrict (Ioc 0 T)) < ⊤ := by
  let v := Real.sqrt (volume (univ : Set Torus2)).toReal
  let g (s : ℝ) := v * d * s ^ a
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have hae {P : ℝ → Prop} (h : ∀ s ∈ Ioc 0 T, P s) : ∀ᵐ s ∂μ, P s :=
    ae_restrict_of_forall_mem measurableSet_Ioc h
  have hg : ContinuousOn g (Ioc 0 T) := continuousOn_const.mul
    (continuousOn_id.rpow_const fun _ hs => Or.inl hs.1.ne')
  have hgn (s : ℝ) (hs : s ∈ Ioc 0 T) : 0 ≤ g s :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hd) (Real.rpow_nonneg hs.1.le _)
  have hG : eLpNorm g p μ < ⊤ := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ hp
      (hg.aestronglyMeasurable measurableSet_Ioc)).mpr
    have hInt : IntegrableOn (fun s => (v * d) ^ p.toReal * s ^ (a * p.toReal)) (Ioc 0 T) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) ha).const_mul _).1
    exact (lintegral_congr_ae (hae fun s hs => by
      rw [← ofReal_norm, Real.norm_of_nonneg (hgn s hs),
        ENNReal.ofReal_rpow_of_nonneg (hgn s hs) ENNReal.toReal_nonneg]
      change ENNReal.ofReal ((v * d * s ^ a) ^ p.toReal) = _
      rw [Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg _) hd) (Real.rpow_nonneg hs.1.le _),
        Real.rpow_mul hs.1.le])).trans_lt
      ((hasFiniteIntegral_iff_ofReal (hae fun s hs => mul_nonneg
        (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) hd) _)
        (Real.rpow_nonneg hs.1.le _))).mp hInt.2)
  have hfc : ContinuousOn (fun s => eLpNorm (f s) 2 volume) (Ioc 0 T) := by
    let F : C(Ioc 0 T × Torus2, E) := ⟨_, hf⟩
    let P := ContinuousMap.toLp (E := E) 2 (volume : Measure Torus2) ℝ
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_enorm.comp (P.continuous.comp F.curry.continuous)).congr fun s => ?_
    change ‖P (F.curry s)‖ₑ = eLpNorm (f s) 2 volume
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 2) volume (F.curry s))
  refine (eLpNorm_mono_enorm_ae (hfc.aestronglyMeasurable measurableSet_Ioc)
    (hae fun s hs => ?_)).trans_lt hG
  have hfs : Continuous (f s) := hf.comp
    ((continuous_const (y := (⟨s, hs⟩ : Ioc 0 T))).prodMk continuous_id)
  rw [enorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg (hgn s hs), spatialL2_eq hfs]
  exact ENNReal.ofReal_le_ofReal ((spatialL2_le (mul_nonneg hd (Real.rpow_nonneg hs.1.le _))
    (hbound s hs)).trans_eq (by dsimp [g, v]; ring))

private theorem currentForceNorm_lt_top (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    (hκ : κ < 1 / 2) (hT : T ∈ Ioc 0 1)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V} {H₀ : TestDual V}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hSol : IsDeterministicSystemSol S T B C H H₀)
    (hCfin : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤)
    (hHfin : deterministicContinuityNorm (higgsAct S) B T κ H < ⊤) :
    higgsCurrentForceNorm S T B C H < ⊤ := by
  let J (s : ℝ) := deterministicHiggsCurrent S ((B + C) s) (H s)
  let m := (deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C).toReal
  let p := (deterministicContinuityNorm (higgsAct S) B T κ H).toReal
  let d := 2 * symhBilConst S * (1 + symhRhoConst S * m) * p ^ 2
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hb := symhBilConst_nonneg S
  have hρ := symhRhoConst_nonneg S
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hC := hSol.2.1.1
  have hH := hSol.2.2.1.1
  have hJ : Continuous (fun z : Ioc 0 T × Torus2 => J z.1 z.2) := by
    apply continuous_torusLift_slab
    apply ContDiffOn.continuousOn (𝕜 := ℝ) (n := (⊤ : ℕ∞))
    apply contDiffOn_piLp'
    intro i
    let β := ((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap
    exact (β.contDiff.comp_contDiffOn hH).clm_apply
      (positiveSlab_covD (higgsAct S) (B := B + C) (hB.1.add hC) hH i)
  have hbound (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) :
      ‖J s x‖ ≤ d * s ^ (-(1 / 2 + κ)) := by
    have hM : ‖C s x‖ ≤ m := by
      simpa [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord, m] using
        continuityNorm_jet_bound (oneFormAct S.bracket) hT.1 hB.1 hC hCfin hs 0 x
    have hP : ‖H s x‖ ≤ p * s ^ (-κ / 2) := by
      simpa [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord, p] using
        continuityNorm_jet_bound (higgsAct S) hT.1 hB.1 hH hHfin hs 0 x
    have hD (i : Fin 2) : ‖covD (higgsAct S) (B s) i (H s) x‖ ≤
        p * s ^ (-(1 + κ) / 2) := by
      have h := continuityNorm_jet_bound (higgsAct S) hT.1 hB.1 hH hHfin hs 1 x
      fin_cases i <;> simp [deterministicForceJetSize, covariantDerivativeWords,
        covariantDerivativeWord, p] at h ⊢ <;> linarith [norm_nonneg
          (covD (higgsAct S) (B s) 0 (H s) x), norm_nonneg (covD (higgsAct S) (B s) 1 (H s) x)]
    have hs₁ := hs.2.trans hT.2
    have hpow : s ^ (-κ / 2) ≤ s ^ (-(1 + κ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hs.1 hs₁ (by linarith)
    have hGrad (i : Fin 2) : ‖covD (higgsAct S) (B s + C s) i (H s) x‖ ≤
        (1 + symhRhoConst S * m) * (p * s ^ (-(1 + κ) / 2)) := by
      have hTerm : ‖higgsAct S (C s x i) (H s x)‖ ≤
          symhRhoConst S * m * (p * s ^ (-(1 + κ) / 2)) := by
        refine (norm_symhRhoStar_le S _ _).trans ?_
        gcongr
        · exact (PiLp.norm_apply_le _ _).trans hM
        · exact hP.trans (mul_le_mul_of_nonneg_left hpow hp)
      rw [covD_add_connection]
      exact (norm_add_le _ _).trans ((add_le_add (hD i) hTerm).trans_eq (by ring))
    have hi (i : Fin 2) : ‖J s x i‖ ≤
        symhBilConst S * (p * s ^ (-κ / 2)) *
          ((1 + symhRhoConst S * m) * (p * s ^ (-(1 + κ) / 2))) := by
      refine (norm_symhBil_tmul_le S _ _).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left hP (symhBilConst_nonneg S))
        (hGrad i) (norm_nonneg _)
        (mul_nonneg hb (mul_nonneg hp (Real.rpow_nonneg hs.1.le _)))
    calc
      _ ≤ ‖J s x 0‖ + ‖J s x 1‖ := norm_oneFormVal_le _
      _ ≤ _ := (add_le_add (hi 0) (hi 1)).trans_eq (by
        dsimp only [d]
        rw [show -(1 / 2 + κ) = -κ / 2 + -(1 + κ) / 2 by ring, Real.rpow_add hs.1]
        ring)
  have h₁ := mixedL2_lt_top_of_power (p := 1) one_ne_zero ENNReal.one_ne_top
    (by simp; linarith) hd hJ hbound
  have h₂ := mixedL2_lt_top_of_power (p := 2) (a := -κ)
    (f := fun s x => Real.sqrt s • J s x) (by norm_num) ENNReal.ofNat_ne_top
    (by norm_num; linarith) hd
    ((Real.continuous_sqrt.comp (continuous_subtype_val.comp continuous_fst)).smul hJ)
    (fun s hs x => by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
      refine (mul_le_mul_of_nonneg_left (hbound s hs x) (Real.rpow_nonneg hs.1.le _)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add hs.1, show 1 / 2 + -(1 / 2 + κ) = -κ by ring])
  simpa [higgsCurrentForceNorm, weightedDerivativeMixedNorm, weightedWordMixedNorm,
    covariantDerivativeWords, covariantDerivativeWord, J, Real.sqrt_eq_rpow]
    using ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩

private theorem connectionEnergy_slice (S : YMHSetting n 𝔤 V)
    {t A : ℝ} (ht : 0 < t) (hA : 0 ≤ A)
    {B C : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 t) B)
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2))
      (Ioc 0 t ×ˢ univ))
    (hE : connectionEnergyNorm S t B C ≤ ENNReal.ofReal A) :
    spatialL2 (C t) ≤ A ∧
      ∀ j : Fin 2, spatialL2 (covD (oneFormAct S.bracket) (B t) j (C t)) ≤
        A * t ^ (-(1 / 2 : ℝ)) := by
  let act := oneFormAct S.bracket
  have hterm (j : Fin 2) := (le_iSup
    (fun j : Fin 2 => weightedDerivativeMixedNorm act B t ⊤ 2
      (fun s => s ^ (((j : ℕ) : ℝ) / 2)) C j) j).trans hE
  have htt : t ∈ Ioc 0 t := ⟨ht, le_rfl⟩
  have hq : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  constructor
  · have hc := continuous_torusLift_slab hC.continuousOn
    have he : weightedWordMixedNorm act B t ⊤ 2 (fun _ => 1) C [] ≤ ENNReal.ofReal A := by
      simpa [weightedDerivativeMixedNorm, covariantDerivativeWords] using hterm 0
    have hs := (roughHeatLp_weightedWordMixedNorm_le_iff act B ht hq
      [] (fun _ => 1) C (by simpa [covariantDerivativeWord] using hc)).mp he t htt
    simp only [covariantDerivativeWord, one_smul] at hs
    rw [spatialL2_eq (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hC htt).continuous)] at hs
    exact (ENNReal.ofReal_le_ofReal_iff hA).mp hs
  · intro j
    let D (s : ℝ) := covD act (B s) j (C s)
    have hD := continuous_torusLift_slab (f := D) (positiveSlab_covD act hB.1 hC j).continuousOn
    have hdc : Continuous (fun z : Ioc 0 t × Torus2 => z.1.val ^ (1 / 2 : ℝ) • D z.1 z.2) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp
        (continuous_subtype_val.comp continuous_fst) |>.smul hD
    have he : weightedWordMixedNorm act B t ⊤ 2 (fun s => s ^ (1 / 2 : ℝ)) C [j] ≤
        ENNReal.ofReal A := by
      have hsum := hterm 1
      simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.flatMap_cons,
        List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
        List.sum_cons, List.sum_nil, add_zero, Fin.val_one, Nat.cast_one] at hsum
      fin_cases j
      · exact le_add_right le_rfl |>.trans hsum
      · exact le_add_left le_rfl |>.trans hsum
    have hs := (roughHeatLp_weightedWordMixedNorm_le_iff act B ht hq
      [j] _ C (by simpa [covariantDerivativeWord, D] using hdc)).mp he t htt
    change eLpNorm (t ^ (1 / 2 : ℝ) • D t) 2 volume ≤ _ at hs
    have hDs : Continuous (D t) := hD.comp
      ((continuous_const (y := (⟨t, htt⟩ : Ioc 0 t))).prodMk continuous_id)
    rw [eLpNorm_const_smul, spatialL2_eq hDs, ← ofReal_norm,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)] at hs
    rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr
      (by simpa only [mul_comm] using (ENNReal.ofReal_le_ofReal_iff hA).mp hs)

private theorem smoothCurvature_derivativeNorm_le (S : YMHSetting n 𝔤 V) {t : ℝ}
    (ht : 0 < t) {Bs : ℝ → Torus2 → OneFormVal 𝔤} (hBs : IsYMFlowOn S (Icc 0 t) Bs) :
    let F := fun s x => curvature S (Bs s) x 0 1
    let D := ∫ s in 0..t, ∫ x, ‖covDivCurvature S (Bs s) x‖ ^ 2
    weightedDerivativeMixedNorm S.bracket Bs t 2 2 (fun _ => 1) F 1 ≤
      ENNReal.ofReal (2 * Real.sqrt D) := by
  intro F D
  let G (s : ℝ) := covDivCurvature S (Bs s)
  let E (s : ℝ) := spatialL2 (G s)
  have hGc : Continuous (fun z : Icc 0 t × Torus2 => ‖G z.1 z.2‖ ^ 2) :=
    (hBs.continuous_energy_densities S ht).2
  have hJ : ContinuousOn (fun s => ∫ x, ‖G s x‖ ^ 2) (Icc 0 t) :=
    continuousOn_torus_integral hGc
  have hE : ContinuousOn E (Icc 0 t) := Real.continuous_sqrt.comp_continuousOn hJ
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  have hEmem : MemLp E 2 μ := by
    refine (memLp_two_iff_integrable_sq
      ((hE.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr ?_
    change IntegrableOn (fun s => E s ^ 2) (Ioc 0 t) volume
    simpa only [E, spatialL2_sq] using (hJ.intervalIntegrable_of_Icc ht.le).1
  have hEn (s : ℝ) : 0 ≤ E s := Real.sqrt_nonneg _
  have hEN : eLpNorm E 2 μ = ENNReal.ofReal (Real.sqrt D) := by
    rw [eLpNorm_two_of_memLp hEmem]
    dsimp only [D]
    rw [intervalIntegral.integral_of_le ht.le]
    simp only [μ, fun s => Real.norm_of_nonneg (hEn s), E, spatialL2_sq, G]
  have hword (i : Fin 2) :
      weightedWordMixedNorm S.bracket Bs t 2 2 (fun _ => 1) F [i] ≤
        ENNReal.ofReal (Real.sqrt D) := by
    let W (s : ℝ) := covD S.bracket (Bs s) i (F s)
    have hF := contDiffOn_curvature_torusLift S ht (m := (⊤ : ℕ∞)) (B := Bs)
      (by simpa using hBs.1) 0 1
    have hW := contDiffOn_covD_torusLift S.bracket ht (m := (⊤ : ℕ∞)) (u := F)
      hBs.1 (by simpa using hF) i
    have hWc := continuous_torusLift_slab (f := W) hW.continuousOn
    have hcont : ContinuousOn (spatialL2 ∘ W) (Icc 0 t) :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_torus_integral (hWc.norm.pow 2))
    have hpoint (s : ℝ) (hs : s ∈ Ioc 0 t) :
        eLpNorm (W s) 2 volume ≤ ENNReal.ofReal (E s) := by
      have hWs : Continuous (W s) := hWc.comp
        ((continuous_const (y := (⟨s, Ioc_subset_Icc_self hs⟩ : Icc 0 t))).prodMk continuous_id)
      rw [spatialL2_eq hWs]
      apply ENNReal.ofReal_le_ofReal
      apply Real.sqrt_le_sqrt
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ?_ (ae_of_all _ fun x => ?_)
      · have hc := hGc.comp ((continuous_const
          (y := (⟨s, Ioc_subset_Icc_self hs⟩ : Icc 0 t))).prodMk continuous_id)
        exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
      · change ‖W s x‖ ^ 2 ≤ ‖G s x‖ ^ 2
        rw [norm_covDivCurvature_sq]
        fin_cases i
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · exact le_add_of_nonneg_left (sq_nonneg _)
    have hcontinuous : ContinuousOn (fun s => eLpNorm (W s) 2 volume) (Ioc 0 t) := by
      refine (ENNReal.continuous_ofReal.comp_continuousOn
        (hcont.mono Ioc_subset_Icc_self)).congr fun s hs => ?_
      exact spatialL2_eq (hWc.comp ((continuous_const
        (y := (⟨s, Ioc_subset_Icc_self hs⟩ : Icc 0 t))).prodMk continuous_id))
    simp only [weightedWordMixedNorm, one_smul, covariantDerivativeWord]
    rw [← hEN]
    refine eLpNorm_mono_enorm_ae (hcontinuous.aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
    rw [enorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg (hEn s)]
    exact hpoint s hs
  simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [two_mul, ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact add_le_add (hword 0) (hword 1)

private theorem mid1_curvatureFactor (S : YMHSetting n 𝔤 V)
    {C₀ T t a : ℝ} (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a) (ht : t ∈ Ioc 0 T)
    {Bs : ℝ → Torus2 → OneFormVal 𝔤}
    (hLoss : gronwallPertLoss S C₀ T Bs 100 ≤ ENNReal.ofReal (T ^ (-a))) :
    1 + (curvNorm S Bs (fun s => curvature S (Bs s)) 0 t 0).toReal ≤ t ^ (-a) := by
  let F := fun s => curvature S (Bs s)
  let Z := curvNorm S Bs F 0 t 2
  have hPower : 1 + Z ≤ gronwallPertLoss S C₀ t Bs 100 := calc
    _ ≤ (1 + Z) ^ 100 := by
      simpa only [pow_one] using
        (pow_le_pow_right₀ (show 1 ≤ 1 + Z from le_self_add) (by decide : 1 ≤ 100))
    _ ≤ _ := by
      change (1 + Z) ^ 100 ≤ gronwallFactor C₀ F 0 t * (1 + Z) ^ 100
      exact le_mul_of_one_le_left zero_le (one_le_gronwallFactor hC₀ _ _ _)
  have htime := Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (neg_nonpos.mpr ha)
  have hZ := hPower.trans ((gronwallPertLoss_mono_horizon S hC₀ Bs 100 ht.2).trans
    (hLoss.trans (ENNReal.ofReal_le_ofReal htime)))
  have h0 := (add_le_add_right (curvNorm_mono_k S Bs F 0 t (by decide : 0 ≤ 2)) 1).trans hZ
  have hf := (lt_of_le_of_lt (le_add_self.trans h0) ENNReal.ofReal_lt_top).ne
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top h0
  rwa [ENNReal.toReal_add ENNReal.one_ne_top hf, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ht.1.le _)] at h

private theorem mid1_curl_pair (S : YMHSetting n 𝔤 V) {T t : ℝ}
    (ht : t ∈ Ioc 0 T) {Bs B U C : ℝ → Torus2 → OneFormVal 𝔤}
    (hBs : IsYMFlowOn S (Icc 0 t) Bs)
    (hB : ContDiff ℝ ∞ (B t ∘ torusProj)) (hU : ContDiff ℝ ∞ (U t ∘ torusProj))
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    {g : ℝ → Torus2 → S.G}
    (hg : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hact : IsSmoothGaugeActionConn S (g t)⁻¹ (B t) (Bs t + U t))
    {U₀ U₁ : ℝ} (hU₀ : 0 ≤ U₀) (hU₁ : 0 ≤ U₁)
    (hsize : ∀ x, ‖U t x‖ ≤ U₀)
    (hjet : ∀ j x, ‖covD (oneFormAct S.bracket) (Bs t) j (U t) x‖ ≤ U₁) :
    let D := ∫ s in 0..t, ∫ x, ‖covDivCurvature S (Bs s) x‖ ^ 2
    let F (x : Torus2) := curvature S (Bs t) x 0 1
    let β := ‖S.bracket.toContinuousBilinearMap‖
    let v := Real.sqrt (volume (univ : Set Torus2)).toReal
    (∫ x, inner ℝ (curvature S (B t) x 0 1) (covariantCurl S (B t) (C t) x)) ≤
      spatialL2 (C t) * ((1 + 2 * β *
        (curvNorm S Bs (fun s => curvature S (Bs s)) 0 t 0).toReal) *
        Real.sqrt D / Real.sqrt t + 2 * β * U₀ * spatialL2 F) +
      (2 * U₁ + β * U₀ ^ 2) * v *
        (spatialL2 (covD (oneFormAct S.bracket) (B t) 0 (C t)) +
          spatialL2 (covD (oneFormAct S.bracket) (B t) 1 (C t))) := by
  intro D F β v
  let k := (g t)⁻¹
  let D' (x : Torus2) := adjointOneFormOperator S (k x) (C t x)
  let Q (x : Torus2) := covariantCurl S (Bs t) (U t) x + S.bracket (U t x 0) (U t x 1)
  let P := covariantCurl S (Bs t + U t) D'
  have hCs := contDiff_torusLift_slice hC ht
  have hSs := contDiff_torusLift_slice hBs.1 (right_mem_Icc.mpr ht.1.le)
  have hInv : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      gaugeMatrix S (g z.1)⁻¹ (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
    let tr : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
      (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
    have heq : (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1)⁻¹ (torusProj z.2)) =
        fun z => tr (gaugeMatrix S (g z.1) (torusProj z.2)) :=
      funext fun z => S.gaugeMatrix_inv_eq_transpose _ _
    rw [heq]
    exact tr.contDiff.comp_contDiffOn hg
  have hD' : ContDiff ℝ ∞ (D' ∘ torusProj) :=
    contDiff_torusLift_slice
      (f := fun s x => adjointOneFormOperator S ((g s)⁻¹ x) (C s x))
      (contDiffOn_adjointOneForm_lift S (g := fun s => (g s)⁻¹) hInv hC) ht
  have hmatrix : Bs t + U t = S.matrixGaugeActionConn k (B t) := by
    funext x
    exact PiLp.ext fun i => S.ι_injective ((hact.2 x i).trans
      ((S.isSmoothGaugeActionConn_matrixGaugeActionConn k hact.1 (B t)).2 x i).symm)
  have hcurl (x : Torus2) :
      P x = S.matrixAdjointOperator (k x) (covariantCurl S (B t) (C t) x) := by
    dsimp only [P]
    rw [hmatrix]
    exact covariantCurl_matrixGaugeActionConn S k hact.1 (B t) (hCs.differentiable (by simp)) x
  have hcomponent {A : Torus2 → OneFormVal 𝔤} (h : ContDiff ℝ ∞ (A ∘ torusProj))
      (i : Fin 2) : ContDiff ℝ 1 ((fun x => A x i) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp (h.of_le (by simp))
  have hcurv (x : Torus2) :
      F x + Q x = S.matrixAdjointOperator (k x) (curvature S (B t) x 0 1) := by
    have h := curvature_zero_one_add_covariantCurl S
      (fun i => (hcomponent hSs i).differentiable one_ne_zero)
      (fun i => (hcomponent hU i).differentiable one_ne_zero) x
    have hCov := S.curvature_matrixGaugeActionConn k hact.1 (B t) (hB.differentiable (by simp))
    rw [hmatrix, hCov] at h
    simpa only [F, Q, add_assoc] using h.symm
  have hc (A u : Torus2 → OneFormVal 𝔤) (hA : ContDiff ℝ ∞ (A ∘ torusProj))
      (hu : ContDiff ℝ ∞ (u ∘ torusProj)) : Continuous (covariantCurl S A u) :=
    (continuous_covD_bracket S (hA.of_le (by simp)) (hcomponent hu 1) 0).sub
      (continuous_covD_bracket S (hA.of_le (by simp)) (hcomponent hu 0) 1)
  have hPc : Continuous P := hc _ _ (hSs.add hU) hD'
  have hUc (i : Fin 2) : Continuous (fun x => U t x i) :=
    continuous_of_continuous_comp_torusProj (hcomponent hU i).continuous
  have hQc : Continuous Q := (hc _ _ hSs hU).add
    ((S.bracket.toContinuousBilinearMap.continuous.comp (hUc 0)).clm_apply (hUc 1))
  have hFc : Continuous F := continuous_of_continuous_comp_torusProj
    (contDiff_curvature S (m := 1) (hSs.of_le (by simp)) 0 1).continuous
  have hI {f : Torus2 → ℝ} (hf : Continuous f) : Integrable f :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsplit :
      (∫ x, inner ℝ (curvature S (B t) x 0 1) (covariantCurl S (B t) (C t) x)) =
        (∫ x, inner ℝ (F x) (P x)) + ∫ x, inner ℝ (Q x) (P x) := by
    rw [← integral_add (hI (hFc.inner hPc)) (hI (hQc.inner hPc))]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    change _ = inner ℝ (F x) (P x) + inner ℝ (Q x) (P x)
    rw [← inner_add_left, hcurv, hcurl, inner_matrixAdjointOperator]
  have hsm := abs_integral_inner_curvature_covariantCurl_add_le_L2 S ht.1 hBs
    (hU.of_le (by simp)) (hD'.of_le (by simp)) hU₀ hsize
  have hnorm (x : Torus2) : ‖D' x‖ = ‖C t x‖ := adjointOneFormOperator_norm_eq S _ _
  have hfirst :
      (∫ x, inner ℝ (F x) (P x)) ≤
        spatialL2 (C t) * ((1 + 2 * β *
          (curvNorm S Bs (fun s => curvature S (Bs s)) 0 t 0).toReal) *
          Real.sqrt D / Real.sqrt t + 2 * β * U₀ * spatialL2 F) := by
    refine (le_abs_self _).trans ?_
    simpa only [P, F, β, spatialL2, hnorm, D,
      ← norm_covDivCurvature_eq_norm_covariantGradient_curvature01] using hsm
  let G (j : Fin 2) := covD (oneFormAct S.bracket) (B t) j (C t)
  have hGc (j : Fin 2) : Continuous (G j) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_covD_comp_torusProj _ (hB.of_le (by simp)) (hCs.of_le (by simp)) j
        (m := 1)).continuous
  have hjetComp (j i : Fin 2) (x : Torus2) :
      ‖covD S.bracket (Bs t) j (fun y => U t y i) x‖ ≤ U₁ := by
    rw [← show covariantDerivativeWord (oneFormAct S.bracket) (Bs t) (U t) [j] x i =
      covD S.bracket (Bs t) j (fun y => U t y i) x from
      covariantDerivativeWord_oneFormAct_apply S.bracket hSs hU [j] x i]
    exact (PiLp.norm_apply_le _ i).trans (hjet j x)
  have hQ (x : Torus2) : ‖Q x‖ ≤ 2 * U₁ + β * U₀ ^ 2 := by
    have hbr : ‖S.bracket (U t x 0) (U t x 1)‖ ≤ β * U₀ ^ 2 := by
      refine (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans ?_
      rw [pow_two, ← mul_assoc]
      gcongr <;> exact (PiLp.norm_apply_le _ _).trans (hsize x)
    refine (norm_add_le _ _).trans (add_le_add ?_ hbr)
    unfold covariantCurl
    exact (norm_sub_le _ _).trans (by linarith only [hjetComp 0 1 x, hjetComp 1 0 x])
  have hP (x : Torus2) : ‖P x‖ ≤ ‖G 0 x‖ + ‖G 1 x‖ := by
    rw [hcurl, S.norm_matrixAdjointOperator_apply]
    unfold covariantCurl
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [← show G 0 x 1 = covD S.bracket (B t) 0 (fun y => C t y 1) x from
        covariantDerivativeWord_oneFormAct_apply S.bracket hB hCs [0] x 1]
      exact PiLp.norm_apply_le (G 0 x) 1
    · rw [← show G 1 x 0 = covD S.bracket (B t) 1 (fun y => C t y 0) x from
        covariantDerivativeWord_oneFormAct_apply S.bracket hB hCs [1] x 0]
      exact PiLp.norm_apply_le (G 1 x) 0
  have hsecond : (∫ x, inner ℝ (Q x) (P x)) ≤ (2 * U₁ + β * U₀ ^ 2) * v *
      (spatialL2 (G 0) + spatialL2 (G 1)) := calc
    _ ≤ ∫ x, (2 * U₁ + β * U₀ ^ 2) * (‖G 0 x‖ + ‖G 1 x‖) := by
      apply integral_mono (hI (hQc.inner hPc))
        (hI (((hGc 0).norm.add (hGc 1).norm).const_mul _))
      intro x
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul (hQ x) (hP x) (norm_nonneg _) (by positivity))
    _ = (2 * U₁ + β * U₀ ^ 2) * ((∫ x, ‖G 0 x‖) + ∫ x, ‖G 1 x‖) := by
      rw [integral_const_mul, integral_add (hI (hGc 0).norm) (hI (hGc 1).norm)]
    _ ≤ _ := by
      rw [mul_assoc, mul_add v]
      exact mul_le_mul_of_nonneg_left (add_le_add (integral_norm_le_spatialL2 (hGc 0))
        (integral_norm_le_spatialL2 (hGc 1))) (by positivity)
  rw [hsplit]
  exact add_le_add hfirst hsecond

/-- Internal (#103, TeX L7336–7411). The terminal curvature increment retains
the signed rough correction from the common admissible background witness. -/
theorem iteration_curvature_expansion_internal (S : YMHSetting n 𝔤 V)
    {C₀ γ₀ γ₁ a ϰ KB Krough K₂ : ℝ} (hC₀ : 0 ≤ C₀)
    (hp : IterationParameterBounds γ₀ γ₁ a ϰ) (hKB : 0 < KB)
    (hKrough : 0 < Krough) (hK₂ : 0 < K₂) :
    let κ := kappaOf ϰ
    let r := rOf ϰ
    ∃ K > (0 : ℝ), ∀ {T : ℝ}, T ∈ Ioc 0 (1 / 128) →
      ∀ {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
        {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G},
      IsSmoothYMFlowFrom S (Bs 0) Bs → u₀ ∈ negHolderSpace (-κ) →
      gronwallPertLoss S C₀ T Bs 100 ≤ ENNReal.ofReal (T ^ (-a)) →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
      (RoughAdmissibleWitness S κ C₀ T (T ^ (-2 * a)) Krough Bs u₀ B U L g g₀ ∧
        RoughSameGaugeHeatBounds S κ C₀ T (T ^ (-2 * a)) Krough Bs B g g₀) →
      IterationBackgroundBounds S κ C₀ a T KB Bs B U L →
      ∀ {C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V} {H₀ : TestDual V},
      IsDeterministicSystemSol S T B C H H₀ →
      deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ →
      deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ →
      (∀ t ∈ Ioc 0 T, connectionEnergyNorm S t B C ≤
        ENNReal.ofReal (K₂ * t ^ (-(11 / 10 : ℝ) * a)) * higgsCurrentForceNorm S t B C H) →
      (∀ t ∈ Ioc 0 T, ∀ w : List (Fin 2), w.length ≤ 2 → ∀ x : Torus2,
        ‖covariantDerivativeWord (oneFormAct S.bracket) (B t) (C t) w x‖ ≤
          K₂ * t ^ (-(1 / 2 : ℝ) + (γ₀ - 2) / 50 - 2 * a - 2 / r -
            (w.length : ℝ) / 2)) →
      ∀ t ∈ Ioc 0 T,
        let F (x : Torus2) := curvature S (Bs t) x 0 1
        let D := ∫ s in 0..t, ∫ x, ‖covDivCurvature S (Bs s) x‖ ^ 2
        let J (s : ℝ) := deterministicHiggsCurrent S ((B + C) s) (H s)
        let N₁ := weightedDerivativeMixedNorm (oneFormAct S.bracket) B t 1 2 (fun _ => 1) J 0
        let N₂ := weightedDerivativeMixedNorm (oneFormAct S.bracket) B t 2 2
          (fun s => s ^ (1 / 2 : ℝ)) J 0
        let curl := covariantCurl S (Bs t) (L t)
        (∫ x, ‖curvature S ((B + C) t) x 0 1‖ ^ 2) - (∫ x, ‖F x‖ ^ 2) ≤
          D / 10 + K * t ^ (-1 + κ) + K * t ^ (-1 - 10 * a) * (N₁.toReal ^ 2 + N₂.toReal ^ 2) +
          ((∫ x, ‖curl x‖ ^ 2) + 2 * (∫ x, inner ℝ (F x) (curl x)) +
            2 * (∫ x, inner ℝ (F x) (S.bracket (L t x 0) (L t x 1)))) := by
  intro κ r
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let v := Real.sqrt (volume (univ : Set Torus2)).toReal
  let c₁ := 3 * Krough + Krough * v * KB
  let c₂ := K₂ * (1 + 2 * β) + 2 * β * KB * (v * KB) * K₂
  let c₃ := 2 * K₂ * v * (2 * KB + β * KB ^ 2)
  let c₄ := β * KB * K₂ ^ 2
  let c₅ := 16 * K₂ ^ 2 + 2 * β ^ 2 * K₂ ^ 4
  let A := c₁ + c₂ + c₃ + c₄ + c₅
  have hβ : 0 ≤ β := norm_nonneg S.bracket.toContinuousBilinearMap
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; positivity
  have hc₃ : 0 ≤ c₃ := by dsimp only [c₃]; positivity
  have hc₄ : 0 ≤ c₄ := by dsimp only [c₄]; positivity
  have hc₅ : 0 ≤ c₅ := by dsimp only [c₅]; positivity
  have ha := hp.a_pos.le
  have hκ := hp.kappa_pos.le
  have hκa := hp.kappa_le_a
  have hYoung := hp.curvature_young
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨K₀, hK₀, hyoung⟩ := mid1_young_core ha hκ hκa hYoung hA
  refine ⟨2 * K₀ + 1, by positivity, ?_⟩
  intro T hT Bs B U L u₀ g g₀ hSmooth _ hLoss _ hWitness hBg C H H₀ hSol hCfin hHfin
    hEnergy hCjet t ht F D current N₁ N₂ curl
  obtain ⟨_, _, _, hg, _, _, hU, hGauge, hL, _, _, hRough⟩ := hWitness.1
  have hT₁ : T ∈ Ioc 0 1 := ⟨hT.1, hT.2.trans (by norm_num)⟩
  have htpos := ht.1
  have ht₁ := ht.2.trans hT₁.2
  have hBs : IsYMFlowOn S (Icc 0 t) Bs := hSmooth.1.mono
    fun _ hs => hs.1
  obtain ⟨_, hB₀⟩ := hBg.background
  have hB := hB₀.1.2.1
  have hC := hSol.2.1.1
  have hBs' := contDiff_torusLift_slice hBs.1 (right_mem_Icc.mpr ht.1.le)
  have hB' := contDiff_torusLift_slice hB.1 ht
  have hC' := contDiff_torusLift_slice hC ht
  have hU' := contDiff_torusLift_slice hU ht
  have hL' := contDiff_torusLift_slice hL.1.1 ht
  let p (b : ℝ) := t ^ b
  have pn (b : ℝ) : 0 ≤ p b := Real.rpow_nonneg ht.1.le _
  have ph {b c : ℝ} (h : b ≤ c) : p c ≤ p b :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ h
  have pm (b c : ℝ) : p b * p c = p (b + c) := (Real.rpow_add ht.1 _ _).symm
  have ps (b : ℝ) : p b ^ 2 = p (2 * b) := by rw [pow_two, pm, two_mul]
  let X := Real.sqrt D
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hD : 0 ≤ D := intervalIntegral.integral_nonneg ht.1.le fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _
  have hXs : X ^ 2 = D := Real.sq_sqrt hD
  -- The continuity norms give finite current norms even at the initial endpoint.
  have hfinT := currentForceNorm_lt_top S hp.kappa_lt_half hT₁ hB hSol hCfin hHfin
  have hfin : N₁ < ⊤ ∧ N₂ < ⊤ := by
    apply ENNReal.add_lt_top.mp
    change higgsCurrentForceNorm S t B C H < ⊤
    refine lt_of_le_of_lt ?_ hfinT
    apply add_le_add <;>
      simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, weightedWordMixedNorm] <;>
      exact eLpNorm_mono_measure _ (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)
  let J := N₁.toReal + N₂.toReal
  have hJ : 0 ≤ J := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hforce : higgsCurrentForceNorm S t B C H = ENNReal.ofReal J := by
    change N₁ + N₂ = ENNReal.ofReal J
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfin.1.ne, ENNReal.ofReal_toReal hfin.2.ne]
  let E := K₂ * p (-(11 / 10 : ℝ) * a) * J
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hK₂.le (pn _)) hJ
  have hEnorm := hEnergy t ht
  rw [hforce, ← ENNReal.ofReal_mul (mul_nonneg hK₂.le (pn _))] at hEnorm
  have hprefix : Ioc 0 t ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (Ioc_subset_Ioc_right ht.2) Subset.rfl
  obtain ⟨hE₀, hE₁⟩ := connectionEnergy_slice S ht.1 hE
    (hB.mono (Ioc_subset_Ioc_right ht.2)) (hC.mono hprefix) hEnorm
  have hE₁' (j : Fin 2) : spatialL2 (covD (oneFormAct S.bracket) (B t) j (C t)) ≤
      K₂ * p (-(1 / 2 : ℝ) - 11 / 10 * a) * J := (hE₁ j).trans_eq (by
        dsimp only [E]; rw [show -(1 / 2 : ℝ) - 11 / 10 * a = -(11 / 10) * a + -(1 / 2) by ring,
          ← pm]; ring)
  have hBoundF (x : Torus2) : ‖F x‖ ≤ KB * p (-1 - a / 10) :=
    (le_add_of_nonneg_right (norm_nonneg (curvature S (B t) x 0 1))).trans
      (hBg.curvature_sup t ht x)
  have hBoundB (x : Torus2) : ‖curvature S (B t) x 0 1‖ ≤ KB * p (-1 - a / 10) :=
    (le_add_of_nonneg_left (norm_nonneg (F x))).trans (hBg.curvature_sup t ht x)
  have hFs := spatialL2_le (mul_nonneg hKB.le (pn _)) hBoundF
  have hSupC (x : Torus2) : ‖C t x‖ ≤ K₂ * p (-(1 / 2 : ℝ)) := by
    have hgain := hp.jet_gain_nonneg
    have h := hCjet t ht [] (by simp) x
    simp only [List.length_nil, Nat.cast_zero, zero_div, sub_zero, covariantDerivativeWord] at h
    exact h.trans (mul_le_mul_of_nonneg_left (ph (by dsimp [r]; linarith only [hgain])) hK₂.le)
  let U₀ := KB * p (-2 * a - κ / 2)
  let U₁ := KB * p (-2 * a - (κ + 1) / 2)
  have hU₀ : 0 ≤ U₀ := mul_nonneg hKB.le (pn _)
  have hU₁ : 0 ≤ U₁ := mul_nonneg hKB.le (pn _)
  have hUb (x : Torus2) : ‖U t x‖ ≤ U₀ := by
    have h := hBg.rough_jets t ht [] (by simp) x
    simp only [List.length_nil, Nat.cast_zero, add_zero, covariantDerivativeWord] at h
    exact (le_add_of_nonneg_right (norm_nonneg (L t x))).trans h
  have hUd (j : Fin 2) (x : Torus2) :
      ‖covD (oneFormAct S.bracket) (Bs t) j (U t) x‖ ≤ U₁ := by
    have h := hBg.rough_jets t ht [j] (by simp) x
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.cast_one,
      covariantDerivativeWord] at h
    exact (le_add_of_nonneg_right (norm_nonneg (_ : OneFormVal 𝔤))).trans h
  let Q (x : Torus2) := S.bracket (L t x 0) (L t x 1)
  let R := (∫ x, ‖curl x‖ ^ 2) + 2 * (∫ x, inner ℝ (F x) (curl x)) +
    2 * (∫ x, inner ℝ (F x) (Q x))
  let E₁ := (∫ x, ‖curvature S (B t) x 0 1‖ ^ 2) - (∫ x, ‖F x‖ ^ 2) - R
  let G (j : Fin 2) := covD (oneFormAct S.bracket) (B t) j (C t)
  let E₂ := spatialL2 (C t) * ((1 + 2 * β *
      (curvNorm S Bs (fun s => curvature S (Bs s)) 0 t 0).toReal) *
      X / Real.sqrt t + 2 * β * U₀ * spatialL2 F)
  let E₃ := (2 * U₁ + β * U₀ ^ 2) * v * (spatialL2 (G 0) + spatialL2 (G 1))
  let E₄ := ∫ x, inner ℝ (curvature S (B t) x 0 1) (S.bracket (C t x 0) (C t x 1))
  let E₅ := ∫ x, ‖covariantCurl S (B t) (C t) x + S.bracket (C t x 0) (C t x 1)‖ ^ 2
  have hCurl := mid1_curl_pair S ht hBs hB' hU' hC hg (hGauge t ht) hU₀ hU₁ hUb hUd
  have hExpand := integral_norm_curvature_add_sq S (hB'.of_le (by simp)) (hC'.of_le (by simp))
  have hTot : (∫ x, ‖curvature S ((B + C) t) x 0 1‖ ^ 2) - (∫ x, ‖F x‖ ^ 2) ≤
      E₁ + 2 * E₂ + 2 * E₃ + 2 * E₄ + E₅ + R := by
    dsimp only [E₁, E₄, E₅]
    rw [show (B + C) t = fun x => B t x + C t x by rfl, hExpand]
    have h : (∫ x, inner ℝ (curvature S (B t) x 0 1)
        (covariantCurl S (B t) (C t) x)) ≤ E₂ + E₃ := hCurl
    unfold covariantCurl at h ⊢
    dsimp only [F] at h ⊢
    linarith only [h]
  have hFc : Continuous F := continuous_of_continuous_comp_torusProj
    (contDiff_curvature S (m := 1) (hBs'.of_le (by simp)) 0 1).continuous
  have hLcomp (i : Fin 2) : ContDiff ℝ 1 ((fun x => L t x i) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp (hL'.of_le (by simp))
  have hLc (i : Fin 2) : Continuous (fun x => L t x i) :=
    continuous_of_continuous_comp_torusProj (hLcomp i).continuous
  have hcurlc : Continuous curl :=
    (continuous_covD_bracket S (hBs'.of_le (by simp)) (hLcomp 1) 0).sub
      (continuous_covD_bracket S (hBs'.of_le (by simp)) (hLcomp 0) 1)
  have hQc : Continuous Q :=
    (S.bracket.toContinuousBilinearMap.continuous.comp (hLc 0)).clm_apply (hLc 1)
  have hRsplit : R = (∫ x, ‖curl x‖ ^ 2) + 2 * (∫ x, inner ℝ (F x) (curl x + Q x)) := by
    simp only [inner_add_right]
    rw [integral_add ((hFc.inner hcurlc).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hFc.inner hQc).integrable_of_hasCompactSupport (.of_compactSpace _))]
    dsimp only [R]
    ring
  -- The order-100 data budget controls the order-three loss in the witness.
  have hLoss₃ : gronwallPertLoss S C₀ T Bs 3 ≤ ENNReal.ofReal (p (-a)) :=
    (gronwallPertLoss_mono_k S C₀ T Bs (by decide)).trans (hLoss.trans
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (neg_nonpos.mpr ha))))
  have hTK (j : ℕ) : (T ^ (-2 * a)) ^ j ≤ p (-2 * a * j) := by
    rw [← Real.rpow_mul_natCast hT.1.le]
    exact Real.rpow_le_rpow_of_nonpos ht.1 ht.2
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  have hnormF : eLpNorm F 2 volume ≤ ENNReal.ofReal (v * (KB * p (-1 - a / 10))) := by
    rw [spatialL2_eq hFc]
    exact ENNReal.ofReal_le_ofReal hFs
  have hroughReal : |E₁| ≤ Krough * p (-a) *
      ((p (-4 * a) * p (-κ)) * (2 * X) + p (-6 * a) * p (-(1 + 3 * κ) / 2) +
        (p (-6 * a) * p ((1 - 3 * κ) / 2)) * (v * (KB * p (-1 - a / 10)))) := by
    have h := hRough t ht
    have heq : (∫ x, ‖curvature S (B t) x 0 1‖ ^ 2) - (∫ x, ‖F x‖ ^ 2) -
        (∫ x, ‖curl x‖ ^ 2) - 2 * (∫ x, inner ℝ (F x) (curl x + Q x)) = E₁ := by
      dsimp only [E₁]
      rw [hRsplit]
      ring
    change ENNReal.ofReal |(∫ x, ‖curvature S (B t) x 0 1‖ ^ 2) - (∫ x, ‖F x‖ ^ 2) -
        (∫ x, ‖curl x‖ ^ 2) - 2 * (∫ x, inner ℝ (F x) (curl x + Q x))| ≤ _ at h
    rw [heq] at h
    have hDnorm := smoothCurvature_derivativeNorm_le S ht.1 hBs
    have hKsq : (T ^ (-2 * a)) ^ 2 ≤ p (-4 * a) :=
      (hTK 2).trans_eq (by congr 1; push_cast; ring)
    have hKcube : (T ^ (-2 * a)) ^ 3 ≤ p (-6 * a) :=
      (hTK 3).trans_eq (by congr 1; push_cast; ring)
    have ha₁ := mul_nonneg (pn (-4 * a)) (pn (-κ))
    have ha₂ := mul_nonneg (pn (-6 * a)) (pn (-(1 + 3 * κ) / 2))
    have ha₃ := mul_nonneg (pn (-6 * a)) (pn ((1 - 3 * κ) / 2))
    have hX₂ : 0 ≤ 2 * X := by positivity
    have hF₀ := mul_nonneg hv (mul_nonneg hKB.le (pn (-1 - a / 10)))
    have h₁₂ := add_nonneg (mul_nonneg ha₁ hX₂) ha₂
    have h₃ := mul_nonneg ha₃ hF₀
    apply (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg hKrough.le (pn (-a))) (add_nonneg h₁₂ h₃))).mp
    rw [ENNReal.ofReal_mul (mul_nonneg hKrough.le (pn (-a))), ENNReal.ofReal_mul hKrough.le,
      ENNReal.ofReal_add h₁₂ h₃, ENNReal.ofReal_add (mul_nonneg ha₁ hX₂) ha₂,
      ENNReal.ofReal_mul ha₁, ENNReal.ofReal_mul ha₃]
    exact h.trans (mul_le_mul' (mul_le_mul' le_rfl hLoss₃) (add_le_add (add_le_add
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKsq (pn _))) hDnorm)
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKcube (pn _))))
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKcube (pn _))) hnormF)))
  have hOne : E₁ ≤ A * (p (-10 * a - κ) * X + p (-1 + κ)) := by
    have h1 : p (-a) * (p (-4 * a) * p (-κ)) ≤ p (-10 * a - κ) := by
      rw [pm, pm]
      exact ph (by linarith)
    have h2 : p (-a) * (p (-6 * a) * p (-(1 + 3 * κ) / 2)) ≤ p (-1 + κ) := by
      rw [pm, pm]
      exact ph (by linarith only [hYoung, hκa, ha])
    have h3 : p (-a) * (p (-6 * a) * p ((1 - 3 * κ) / 2)) * p (-1 - a / 10) ≤
        p (-1 + κ) := by
      rw [pm, pm, pm]
      exact ph (by linarith only [hYoung, hκa, ha])
    calc
      E₁ ≤ |E₁| := le_abs_self _
      _ ≤ _ := hroughReal
      _ ≤ 2 * Krough * (p (-10 * a - κ) * X) +
          Krough * p (-1 + κ) + Krough * v * KB * p (-1 + κ) := by
        have hh₁ := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Krough * X by positivity)
        have hh₂ := mul_le_mul_of_nonneg_left h2 hKrough.le
        have hh₃ := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Krough * v * KB by positivity)
        linarith only [hh₁, hh₂, hh₃]
      _ ≤ _ := by
        rw [show 2 * Krough * (p (-10 * a - κ) * X) + Krough * p (-1 + κ) +
          Krough * v * KB * p (-1 + κ) =
          2 * Krough * (p (-10 * a - κ) * X) + (Krough + Krough * v * KB) * p (-1 + κ) by ring,
          mul_add A]
        apply add_le_add <;> apply mul_le_mul_of_nonneg_right
        · dsimp only [A, c₁]; linarith only [hc₂, hc₃, hc₄, hc₅, hKrough,
            mul_nonneg (mul_nonneg hKrough.le hv) hKB.le]
        · exact mul_nonneg (pn _) hX
        · dsimp only [A, c₁]; linarith only [hc₂, hc₃, hc₄, hc₅, hKrough]
        · exact pn _
  have hFactor := mid1_curvatureFactor S hC₀ ha ht hLoss
  have hTwo : E₂ ≤ A * (p (-(1 / 2 : ℝ) - 21 / 10 * a) * X * J +
      p (-1 - 32 / 10 * a - κ / 2) * J) := by
    let f := (curvNorm S Bs (fun s => curvature S (Bs s)) 0 t 0).toReal
    have hf : 0 ≤ f := ENNReal.toReal_nonneg
    have hfac : 1 + 2 * β * f ≤ (1 + 2 * β) * p (-a) :=
      (show 1 + 2 * β * f ≤ (1 + 2 * β) * (1 + f) by
        nlinarith only [hf, hβ]).trans (mul_le_mul_of_nonneg_left hFactor (by positivity))
    have hsqrt : (Real.sqrt t)⁻¹ = p (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_neg htpos.le (1 / 2)).symm
    calc
      E₂ ≤ E * (((1 + 2 * β) * p (-a)) * X * p (-(1 / 2 : ℝ)) +
          2 * β * U₀ * (v * (KB * p (-1 - a / 10)))) := by
        dsimp only [E₂]
        rw [div_eq_mul_inv, hsqrt]
        apply mul_le_mul hE₀ _ _ hE
        swap
        · exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) hX) (pn _))
            (mul_nonneg (mul_nonneg (by positivity) hU₀) (Real.sqrt_nonneg _))
        exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hX)
          (pn _)) (mul_le_mul_of_nonneg_left hFs (by positivity))
      _ = K₂ * (1 + 2 * β) * (p (-(1 / 2 : ℝ) - 21 / 10 * a) * X * J) +
          (2 * β * KB * (v * KB) * K₂) * (p (-1 - 32 / 10 * a - κ / 2) * J) := by
        dsimp only [E, U₀]
        rw [show -(1 / 2 : ℝ) - 21 / 10 * a = -(11 / 10) * a + (-a + -(1 / 2)) by ring,
          show -1 - 32 / 10 * a - κ / 2 =
            -(11 / 10) * a + ((-2 * a - κ / 2) + (-1 - a / 10)) by ring,
          ← pm, ← pm, ← pm, ← pm]
        ring
      _ ≤ _ := by
        rw [mul_add A]
        apply add_le_add <;> apply mul_le_mul_of_nonneg_right
        · dsimp only [A, c₂]
          have hnonneg : 0 ≤ 2 * β * KB * (v * KB) * K₂ := by positivity
          linarith only [hc₁, hc₃, hc₄, hc₅, hnonneg]
        · exact mul_nonneg (mul_nonneg (pn _) hX) hJ
        · dsimp only [A, c₂]
          linarith only [hc₁, hc₃, hc₄, hc₅, show 0 ≤ K₂ * (1 + 2 * β) by positivity]
        · exact mul_nonneg (pn _) hJ
  have hThree : E₃ ≤ A * (p (-1 - 31 / 10 * a - κ / 2) +
      p (-(1 / 2 : ℝ) - 51 / 10 * a - κ)) * J := by
    calc
      E₃ ≤ (2 * U₁ + β * U₀ ^ 2) * v *
          (2 * (K₂ * p (-(1 / 2 : ℝ) - 11 / 10 * a) * J)) := by
        dsimp only [E₃, G]
        rw [two_mul (K₂ * p (-(1 / 2 : ℝ) - 11 / 10 * a) * J)]
        exact mul_le_mul_of_nonneg_left (add_le_add (hE₁' 0) (hE₁' 1)) (by positivity)
      _ ≤ c₃ * (p (-1 - 31 / 10 * a - κ / 2) + p (-(1 / 2 : ℝ) - 51 / 10 * a - κ)) * J := by
        dsimp only [U₀, U₁, c₃]
        rw [mul_pow, ps, show -1 - 31 / 10 * a - κ / 2 =
          (-2 * a - (κ + 1) / 2) + (-(1 / 2 : ℝ) - 11 / 10 * a) by ring,
          show -(1 / 2 : ℝ) - 51 / 10 * a - κ =
            2 * (-2 * a - κ / 2) + (-(1 / 2) - 11 / 10 * a) by ring, ← pm, ← pm]
        have hA₁ := pn (-2 * a - (κ + 1) / 2)
        have hA₂ := pn (2 * (-2 * a - κ / 2))
        have hA₃ := pn (-(1 / 2 : ℝ) - 11 / 10 * a)
        have hrest₁ : 0 ≤ 2 * K₂ * v * (2 * KB) * p (2 * (-2 * a - κ / 2)) *
            p (-(1 / 2 : ℝ) - 11 / 10 * a) * J := by positivity
        have hrest₂ : 0 ≤ 2 * K₂ * v * (β * KB ^ 2) * p (-2 * a - (κ + 1) / 2) *
            p (-(1 / 2 : ℝ) - 11 / 10 * a) * J := by positivity
        linarith only [hrest₁, hrest₂]
      _ ≤ _ := by
        have hc : c₃ ≤ A := by dsimp only [A]; linarith only [hc₁, hc₂, hc₄, hc₅]
        gcongr
  have hEsq : spatialL2 (C t) ^ 2 ≤ K₂ ^ 2 * p (-(22 / 10 : ℝ) * a) * J ^ 2 := by
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) hE₀ 2).trans_eq ?_
    dsimp only [E]
    rw [mul_pow, mul_pow, ps, show 2 * (-(11 / 10 : ℝ) * a) = -(22 / 10) * a by ring]
  have hFour : E₄ ≤ A * p (-1 - 23 / 10 * a) * J ^ 2 := by
    have hb := abs_integral_inner_curvature_bracket_le S (hB'.of_le (by simp))
      (continuous_of_continuous_comp_torusProj hC'.continuous) hBoundB
    have hc : c₄ ≤ A := by dsimp only [A]; linarith only [hc₁, hc₂, hc₃, hc₅]
    calc
      E₄ ≤ |E₄| := le_abs_self _
      _ ≤ β * (KB * p (-1 - a / 10)) * spatialL2 (C t) ^ 2 := by
        rwa [spatialL2_sq]
      _ ≤ β * (KB * p (-1 - a / 10)) * (K₂ ^ 2 * p (-(22 / 10 : ℝ) * a) * J ^ 2) :=
        mul_le_mul_of_nonneg_left hEsq (by positivity)
      _ = c₄ * p (-1 - 23 / 10 * a) * J ^ 2 := by
        dsimp only [c₄]
        rw [show -1 - 23 / 10 * a = (-1 - a / 10) + (-(22 / 10) * a) by ring, ← pm]
        ring
      _ ≤ _ := by gcongr
  have hFive : E₅ ≤ A * p (-1 - 8 * a) * J ^ 2 := by
    have hb := integral_norm_covariantCurl_add_bracket_sq_le S
      (hB'.of_le (by simp)) (hC'.of_le (by simp)) hSupC
    have hc : c₅ ≤ A := by dsimp only [A]; linarith only [hc₁, hc₂, hc₃, hc₄]
    have hgrad (x : Torus2) :
        (∑ i : Fin 2, ∑ j : Fin 2, ‖covD S.bracket (B t) j (fun z => C t z i) x‖ ^ 2) =
          ‖G 0 x‖ ^ 2 + ‖G 1 x‖ ^ 2 := by
      have hcomp (j i : Fin 2) : G j x i = covD S.bracket (B t) j (fun y => C t y i) x :=
        covariantDerivativeWord_oneFormAct_apply S.bracket hB' hC' [j] x i
      simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hcomp]
      ring
    have hGc (i : Fin 2) : Continuous (G i) :=
      continuous_of_continuous_comp_torusProj (contDiff_covD_comp_torusProj _
        (m := 1) (hB'.of_le (by simp)) (hC'.of_le (by simp)) i).continuous
    simp only [hgrad] at hb
    rw [integral_add (f := fun y => ‖G 0 y‖ ^ 2) (g := fun y => ‖G 1 y‖ ^ 2)
      (((hGc 0).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      (((hGc 1).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)),
      ← spatialL2_sq (G 0), ← spatialL2_sq (G 1), ← spatialL2_sq (C t)] at hb
    have hs (i : Fin 2) : spatialL2 (G i) ^ 2 ≤
        K₂ ^ 2 * p (-1 - (22 / 10 : ℝ) * a) * J ^ 2 := by
      refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hE₁' i) 2).trans_eq ?_
      rw [mul_pow, mul_pow, ps]
      rw [show 2 * (-(1 / 2 : ℝ) - 11 / 10 * a) = -1 - (22 / 10 : ℝ) * a by ring]
    calc
      E₅ ≤ _ := hb
      _ ≤ 4 * (K₂ ^ 2 * p (-1 - 22 / 10 * a) * J ^ 2 +
          K₂ ^ 2 * p (-1 - 22 / 10 * a) * J ^ 2) +
          2 * β ^ 2 * (K₂ * p (-(1 / 2 : ℝ))) ^ 2 *
            (K₂ ^ 2 * p (-(22 / 10 : ℝ) * a) * J ^ 2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hs 0) (hs 1)) (by norm_num))
          (mul_le_mul_of_nonneg_left hEsq (by positivity))
      _ ≤ c₅ * p (-1 - 22 / 10 * a) * J ^ 2 := by
        dsimp only [c₅]
        rw [mul_pow, ps, show 2 * (-(1 / 2 : ℝ)) = -1 by norm_num,
          show -1 - 22 / 10 * a = -1 + -(22 / 10) * a by ring, ← pm]
        have hnonneg : 0 ≤ 8 * K₂ ^ 2 * (p (-1) * p (-(22 / 10 : ℝ) * a)) * J ^ 2 := by
          exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (pn _) (pn _))) (sq_nonneg _)
        linarith only [hnonneg]
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hc (ph (by linarith)) (pn _) hA) (sq_nonneg _)
  have hh := hyoung t X J E₁ E₂ E₃ E₄ E₅ ht.1 ht₁ hX hJ hOne hTwo hThree hFour hFive
  have hJs : J ^ 2 ≤ 2 * (N₁.toReal ^ 2 + N₂.toReal ^ 2) := add_sq_le
  rw [hXs] at hh
  have hcurrent := mul_le_mul_of_nonneg_left hJs (mul_nonneg hK₀ (pn (-1 - 10 * a)))
  have htime := mul_le_mul_of_nonneg_right (show K₀ ≤ 2 * K₀ + 1 by linarith) (pn (-1 + κ))
  have hcurr := mul_le_mul_of_nonneg_right (show 2 * K₀ ≤ 2 * K₀ + 1 by linarith)
    (mul_nonneg (pn (-1 - 10 * a)) (add_nonneg (sq_nonneg N₁.toReal) (sq_nonneg N₂.toReal)))
  change _ ≤ D / 10 + (2 * K₀ + 1) * p (-1 + κ) +
    (2 * K₀ + 1) * p (-1 - 10 * a) * (N₁.toReal ^ 2 + N₂.toReal ^ 2) + R
  linarith only [hTot, hh, hcurrent, htime, hcurr]

end YangMillsGlobal.Proofs
