/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
public import YangMillsGlobal.Heat.CurvatureKernelBounds

import YangMillsGlobal.Stochastic.NearYMDecay
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.SlabFieldChaos
import YangMillsGlobal.Heat.CovariantGradientLocalization

/-! # The quadratic expectation of the separated curvature noise -/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Interval NNReal Topology

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

private theorem sum_inner_adjoint_rows_eq_kernel_trace (Q A : Y →L[ℝ] Y) :
    let e := stdOrthonormalBasis ℝ Y
    (∑ j, inner ℝ (Q.adjoint (e j)) (Q.adjoint (A.adjoint (e j)))) =
      ∑ j, inner ℝ (Q (e j)) (A (Q (e j))) := by
  classical
  intro e
  calc
    _ = ∑ j, ∑ i, inner ℝ (Q.adjoint (e j)) (e i) *
        inner ℝ (e i) (Q.adjoint (A.adjoint (e j))) :=
      Finset.sum_congr rfl fun j _ =>
        (e.sum_inner_mul_inner (Q.adjoint (e j)) (Q.adjoint (A.adjoint (e j)))).symm
    _ = ∑ i, ∑ j, inner ℝ (Q.adjoint (e j)) (e i) *
        inner ℝ (e i) (Q.adjoint (A.adjoint (e j))) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e.sum_inner_mul_inner (Q (e i)) (A (Q (e i)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Q.adjoint_inner_left, Q.adjoint_inner_right, A.adjoint_inner_right,
        real_inner_comm (e j) (Q (e i)), real_inner_comm (A (Q (e i))) (e j)]

/-- The quadratic readout of the vector integral has the deterministic
kernel trace as its expectation. The covariance on the output rows is
summed in the same orthonormal basis as the input kernel columns. -/
theorem IsCylindricalWiener.integral_inner_clm_kernelVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W) (K : ℝ → Torus2 → Y →L[ℝ] Y) (r t : ℝ)
    (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j r t) (A : Y →L[ℝ] Y) :
    (∫ ω, inner ℝ (hW.cylindricalVectorIntegral F ω)
      (A (hW.cylindricalVectorIntegral F ω)) ∂P) =
      ∫ z in Prod.fst ⁻¹' Ioc r t,
        ∑ j, inner ℝ (K z.1 z.2 (stdOrthonormalBasis ℝ Y j))
          (A (K z.1 z.2 (stdOrthonormalBasis ℝ Y j))) := by
  classical
  let e := stdOrthonormalBasis ℝ Y
  let X := hW.cylindricalVectorIntegral F
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc r t
  let μ : Measure (ℝ × Torus2) := volume
  let G (v : Y) : Lp Y 2 μ := cylindricalVectorTest F (innerSL ℝ v)
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hX := hW.memLp_cylindricalVectorIntegral F
  have hi (j : Fin (Module.finrank ℝ Y)) :
      Integrable (fun ω => inner ℝ (e j) (X ω) * inner ℝ (A.adjoint (e j)) (X ω)) P :=
    ((innerSL ℝ (e j)).comp_memLp' hX).integrable_mul
      ((innerSL ℝ (A.adjoint (e j))).comp_memLp' hX)
  have hG (v : Y) : G v =ᵐ[μ]
      D.indicator (fun z => (K z.1 z.2).adjoint v) :=
    ae_cylindricalVectorTest_eq_adjoint K r t F v hF
  have hPoint (ω : Ω) : inner ℝ (X ω) (A (X ω)) = ∑ j,
      inner ℝ (e j) (X ω) * inner ℝ (A.adjoint (e j)) (X ω) := by
    rw [← e.sum_inner_mul_inner (X ω) (A (X ω))]
    exact Finset.sum_congr rfl fun j _ => by
      rw [A.adjoint_inner_left, real_inner_comm (X ω) (e j)]
  change (∫ ω, inner ℝ (X ω) (A (X ω)) ∂P) = _
  simp_rw [hPoint]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  calc
    _ = ∑ j, ∫ z, inner ℝ (G (e j) z) (G (A.adjoint (e j)) z) ∂μ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h := hW.integral_mul_apply_cylindricalVectorIntegral F F
        (innerSL ℝ (e j)) (innerSL ℝ (A.adjoint (e j)))
      exact h.trans (L2.inner_def (𝕜 := ℝ) _ _)
    _ = ∫ z, ∑ j, inner ℝ (G (e j) z) (G (A.adjoint (e j)) z) ∂μ :=
      (integral_finsetSum _ (fun j _ => L2.integrable_inner (𝕜 := ℝ)
        (G (e j)) (G (A.adjoint (e j))))).symm
    _ = _ := by
      change _ = ∫ z in D, ∑ j, inner ℝ (K z.1 z.2 (e j)) (A (K z.1 z.2 (e j)))
      rw [← integral_indicator hD]
      apply integral_congr_ae
      filter_upwards [ae_all_iff.2 (fun j => hG (e j)),
        ae_all_iff.2 (fun j => hG (A.adjoint (e j)))] with z h₁ h₂
      by_cases hz : z ∈ D
      · rw [indicator_of_mem hz]
        simp only [h₁, h₂, indicator_of_mem hz]
        exact sum_inner_adjoint_rows_eq_kernel_trace (K z.1 z.2) A
      · simp [h₁, h₂, indicator_of_notMem hz]

/-- The actual pathwise lower-cutoff curvature response on the separated
initial noise window has the integrated terminal quadratic expectation in
TeX L12698–12708. The jointly measurable field uses the original Wiener
process and the actual covariant kernel. -/
theorem IsCylindricalWiener.exists_terminalCurvature_expectation_of_initialWindow
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P w)
    (S : YMHSetting n 𝔤 V) {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 U) B) (hU : U ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket U B q)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσU : (σ : ℝ) < U) :
    let K := fun x s y => q s y U x
    let X := fun x => curvature S (B U) x 0 1
    let A := fun x => Proofs.curvatureHeatAction S.bracket (curvature S (B U) x)
    let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
    ∃ L : Torus2 × Ω → OneFormVal 𝔤, StronglyMeasurable L ∧
      MemLp L 2 ((volume : Measure Torus2).prod P) ∧
      (∀ x, ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (w ω) (K x) r σ)
        (𝓝[>] (0 : ℝ)) (𝓝 (L (x, ω)))) ∧
      (∫ ω, (∫ x : Torus2, inner ℝ (X x) (S.bracket (L (x, ω) 0) (L (x, ω) 1))) ∂P) =
        -(1 / 2) * ∫ x : Torus2, ∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) (σ : ℝ),
          ∑ j, inner ℝ (K x z.1 z.2 (e j)) (A x (K x z.1 z.2 (e j))) := by
  intro K X A e
  have hσ₀ : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hU₀ : 0 < U := hσ₀.trans hσU
  have hSmooth (x : Torus2) : KernelSmoothOnTailsFrom (K x) 0 σ := by
    obtain ⟨ξ, hξ⟩ := torusProj_surjective x
    intro r hr
    refine ⟨Ioo 0 U, isOpen_Ioo, fun s hs => ⟨hr.1.trans_le hs.1, hs.2.trans_lt hσU⟩, ?_⟩
    let f (p : ℝ × (Fin 2 → ℝ)) :
        ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (p.1, p.2, U, ξ)
    have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
      contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_const))
    have hMaps : MapsTo f (Ioo 0 U ×ˢ (univ : Set (Fin 2 → ℝ)))
        {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ U} :=
      fun p hp => ⟨hp.1.1, hp.1.2, le_rfl⟩
    simpa only [K, f, hξ, Function.comp_def] using
      hq.1.comp hf.contDiffOn hMaps
  obtain ⟨H, hH, hHeat⟩ := Proofs.exists_torusHeatKernel_le_gaussian_of_le_one
  let a := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let J (s : ℝ) := ∫ r in s..U, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let C := Real.exp (a * J 0) * (H / (U - σ))
  have hGap : 0 < U - (σ : ℝ) := sub_pos.mpr hσU
  have hBound (x : Torus2) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (σ : ℝ)) (y : Torus2) :
      ‖K x s y‖ ≤ C := by
    have hsU := hs.2.trans_lt hσU
    have hd : 0 < U - s := sub_pos.mpr hsU
    have hJ : J s ≤ J 0 := intervalIntegral_iSup_curvature_norm_mono_left
      S hs.1.le hsU (hB.1.of_le (by simp))
    have hE : Real.exp (a * J s) ≤ Real.exp (a * J 0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hJ (by dsimp only [a]; positivity))
    have hFlat : torusHeatKernel (U - s) (x - y) ≤ H / (U - σ) := calc
      _ ≤ H * Real.exp (-‖x - y‖ ^ 2 / (8 * (U - s))) / (U - s) :=
        hHeat hd (by linarith [hs.1]) _
      _ ≤ H / (U - s) := by
        have he : Real.exp (-‖x - y‖ ^ 2 / (8 * (U - s))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        exact div_le_div_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hH.le) hd.le
      _ ≤ _ := div_le_div_of_nonneg_left hH.le hGap (by linarith [hs.2])
    have hdom := Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel
      S (isYMFlowOn_Ioc_of_Icc S hB) hq hs.1 hsU le_rfl y x
    exact hdom.trans (mul_le_mul hE hFlat (torusHeatKernel_pos hd _).le (Real.exp_pos _).le)
  have hCont (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (σ : ℝ)) (y : Torus2) :
      Continuous (fun x => K x s y) :=
    (continuous_fundamentalSol_terminal_slice hq le_rfl).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
        Continuous (fun x : Torus2 => (⟨s, hs.1, hs.2.trans_lt hσU⟩, (y, x)) :
          Torus2 → Ioo (0 : ℝ) U × (Torus2 × Torus2)))
  obtain ⟨L, hL, hPath⟩ :=
    hW.exists_stronglyMeasurable_slabField le_rfl hσ₀ hSmooth hBound hCont
  have hLp := hW.memLp_slabField le_rfl hσ₀ hSmooth hBound hL.aestronglyMeasurable hPath
  refine ⟨L, hL, hLp, hPath, ?_⟩
  have hAct (x : Torus2) (v : OneFormVal 𝔤) : rotBlock (S.bracket (X x)) v = A x v :=
    (curvAct_eq_rotBlock S S.bracket (B U) x v).symm
  let Q (p : Torus2 × Ω) := inner ℝ (L p) (A p.1 (L p))
  have hFc : Continuous (fun x : Torus2 => curvature S (B U) x) :=
    (continuous_curvature_on_torus_slab S hU₀ (hB.1.of_le (by simp))).comp
      (continuous_const.prodMk continuous_id :
        Continuous (fun x : Torus2 => (⟨U, hU₀.le, le_rfl⟩, x) : Torus2 → Icc 0 U × Torus2))
  let act := Proofs.curvatureHeatAction S.bracket
  have hAc : Continuous A := act.continuous.comp hFc
  have hXc : Continuous X := (continuous_apply 1).comp ((continuous_apply 0).comp hFc)
  obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn hXc.continuousOn
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let M := b * N
  have hb : 0 ≤ b := by
    dsimp only [b]
    positivity
  have hMd (x : Torus2) (v : OneFormVal 𝔤) : ‖A x v‖ ≤ M * ‖v‖ := by
    have hPot := Proofs.norm_curvatureHeatPotential_bracket_le S (B U) x
    have hOp := (Proofs.curvatureHeatPotential S S.bracket (B U) x).le_opNorm v
    have hTwo : ‖(2 : ℝ) • A x v‖ ≤ (2 * b * ‖X x‖) * ‖v‖ :=
      hOp.trans (mul_le_mul_of_nonneg_right hPot (norm_nonneg _))
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hTwo
    have hA : ‖A x v‖ ≤ (b * ‖X x‖) * ‖v‖ := by linarith only [hTwo]
    exact hA.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hN x (mem_univ x)) hb) (norm_nonneg _))
  have hEval : Continuous (fun p : (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) × OneFormVal 𝔤 =>
      p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hQm : StronglyMeasurable Q :=
    hL.inner (hEval.comp_stronglyMeasurable
      ((hAc.stronglyMeasurable.comp_measurable measurable_fst).prodMk hL))
  have hQi : Integrable Q ((volume : Measure Torus2).prod P) := by
    refine (hLp.norm.integrable_sq.const_mul M).mono' hQm.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    calc
      ‖Q p‖ ≤ ‖L p‖ * ‖A p.1 (L p)‖ := norm_inner_le_norm _ _
      _ ≤ ‖L p‖ * (M * ‖L p‖) := mul_le_mul_of_nonneg_left (hMd p.1 (L p)) (norm_nonneg _)
      _ = _ := by ring
  have hCov (x : Torus2) : (∫ ω, Q (x, ω) ∂P) =
      ∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) (σ : ℝ),
        ∑ j, inner ℝ (K x z.1 z.2 (e j)) (A x (K x z.1 z.2 (e j))) := by
    let hF (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :=
      memLp_cylindricalKernelRowOn_of_norm_le (hSmooth x) (hBound x) j
    let F (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :=
      cylindricalKernelInputFrom le_rfl hσ₀ (hSmooth x) (hF j)
    have hEq : (fun ω => L (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral F :=
      hW.ae_eq_vectorIntegralFrom_of_pathwise_tendsto le_rfl hσ₀ (hSmooth x) hF (hPath x)
    refine (integral_congr_ae (hEq.fun_comp (fun z => inner ℝ z (A x z)))).trans ?_
    exact hW.integral_inner_clm_kernelVectorIntegral (K x) 0 σ F
      (fun j => (hF j).coeFn_toLp) (A x)
  simp_rw [inner_bracket_eq_neg_half_inner_rotBlock, hAct, integral_const_mul]
  apply congrArg (-(1 / 2) * ·)
  change (∫ ω, ∫ x, Q (x, ω) ∂volume ∂P) = _
  rw [← integral_integral_swap hQi]
  exact integral_congr_ae (ae_of_all _ hCov)

end YangMillsGlobal
