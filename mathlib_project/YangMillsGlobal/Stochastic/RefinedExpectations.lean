module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.SYMHEps.CovCodiff
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.MehlerModel
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
public import YangMillsGlobal.YMFlow.RoughComparison

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatKernelCurv
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.Monotonicity
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Refined expectation estimates

Internal helpers for #107, covering the energy remark, rotation and the forcing bound in
`Yang-Mills_Global.tex` L12462–12478 and L12492–12508.
-/

public section

open MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## Energy remark (L12462–12468) → Stochastic/RefinedExpectations.lean -/

private theorem continuousOn_heat_dissipation {a b t : ℝ} (hbt : b ≤ t)
    {d : ℝ → Torus2 → ℝ} (hd : Continuous (fun q : Icc a b × Torus2 => d q.1 q.2)) :
    ContinuousOn (fun z : Torus2 × (ℝ × Torus2) =>
      torusHeatKernel (t - z.2.1) (z.1 - z.2.2) * d z.2.1 z.2.2)
      (univ ×ˢ (Ioo a b ×ˢ univ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hp : Continuous (fun q : Ioi (0 : ℝ) × Torus2 => torusHeatKernel q.1 q.2) :=
    continuous_torusLift_slab contDiffOn_torusHeatKernel_lift.continuousOn
  have hval := continuous_subtype_val
    (p := (· ∈ univ ×ˢ (Ioo a b ×ˢ univ) : Torus2 × (ℝ × Torus2) → Prop))
  have htime := continuous_fst.comp (continuous_snd.comp hval)
  have hy := continuous_snd.comp (continuous_snd.comp hval)
  exact (hp.comp (((continuous_const.sub htime).subtype_mk
    (fun z => sub_pos.mpr (z.property.2.1.2.trans_le hbt))).prodMk
      ((continuous_fst.comp hval).sub hy))).mul
    (hd.comp ((htime.subtype_mk
      (fun z => Ioo_subset_Icc_self z.property.2.1)).prodMk hy))

private theorem integrable_heat_dissipation_prod {a b t : ℝ} (hbt : b ≤ t)
    {d : ℝ → Torus2 → ℝ} (hd : Continuous (fun q : Icc a b × Torus2 => d q.1 q.2))
    (hd₀ : ∀ s y, 0 ≤ d s y) :
    let μ := (volume : Measure Torus2)
    let ν := (volume : Measure ℝ).restrict (Ioo a b)
    let D (z : ℝ × Torus2) := d z.1 z.2
    let F (z : Torus2 × (ℝ × Torus2)) :=
      torusHeatKernel (t - z.2.1) (z.1 - z.2.2) * D z.2
    Integrable F (μ.prod (ν.prod μ)) ∧ Integrable D (ν.prod μ) ∧
      (fun z => ∫ x, F (x, z) ∂μ) =ᵐ[ν.prod μ] D := by
  intro μ ν D F
  have hd' : ContinuousOn D (Icc a b ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hd.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun z => z.property.1)).prodMk (continuous_snd.comp continuous_subtype_val))
  have hD : Integrable D (ν.prod μ) := by
    have heq : ν.prod μ = ((volume : Measure ℝ).prod μ).restrict (Ioo a b ×ˢ univ) :=
      Measure.restrict_prod_eq_prod_univ (Ioo a b)
    rw [heq]
    exact (hd'.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hmeas : AEStronglyMeasurable F (μ.prod (ν.prod μ)) := by
    rw [show ν.prod μ = ((volume : Measure ℝ).prod μ).restrict (Ioo a b ×ˢ univ) from
      Measure.restrict_prod_eq_prod_univ (Ioo a b)]
    have heq := Measure.prod_restrict (μ := μ) (ν := (volume : Measure ℝ).prod μ)
      (univ : Set Torus2) (Ioo a b ×ˢ (univ : Set Torus2))
    rw [Measure.restrict_univ] at heq
    rw [heq]
    exact (continuousOn_heat_dissipation hbt hd).aestronglyMeasurable
      (MeasurableSet.univ.prod (measurableSet_Ioo.prod MeasurableSet.univ))
  have hν : ∀ᵐ s ∂ν, s ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  have hs : ∀ᵐ z ∂ν.prod μ, z.1 ∈ Ioo a b :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2
      (hν.mono fun _ hz => Filter.Eventually.of_forall fun _ => hz)
  have hslice {z : ℝ × Torus2} (hz : z.1 ∈ Ioo a b) :
      Integrable (fun x => F (x, z)) μ := by
    have hK : Continuous (fun x : Torus2 => torusHeatKernel (t - z.1) (x - z.2)) :=
      (continuous_torusHeatKernel (sub_pos.mpr (hz.2.trans_le hbt))).comp
        (continuous_id.sub (continuous_const (y := z.2)))
    have hc : Continuous (fun x => F (x, z)) :=
      hK.mul (continuous_const (y := D z))
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmass {z : ℝ × Torus2} (hz : z.1 ∈ Ioo a b) : ∫ x, F (x, z) ∂μ = D z := by
    simp only [F, integral_mul_const]
    rw [integral_sub_right_eq_self (torusHeatKernel (t - z.1)) z.2,
      integral_torusHeatKernel (sub_pos.mpr (hz.2.trans_le hbt)), one_mul]
  have hnorm : (fun z => ∫ x, ‖F (x, z)‖ ∂μ) =ᵐ[ν.prod μ] D := by
    filter_upwards [hs] with z hz
    rw [integral_congr_ae (Filter.Eventually.of_forall (fun x =>
      Real.norm_of_nonneg (mul_nonneg
        (torusHeatKernel_pos (sub_pos.mpr (hz.2.trans_le hbt)) (x - z.2)).le
        (hd₀ z.1 z.2)))), hmass hz]
  have hF : Integrable F (μ.prod (ν.prod μ)) :=
    (integrable_prod_iff' hmeas).2 ⟨hs.mono fun _ => hslice, hD.congr hnorm.symm⟩
  exact ⟨hF, hD, hs.mono fun _ => hmass⟩

private theorem integrable_and_integral_heat_dissipation {a b t : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t)
    {d : ℝ → Torus2 → ℝ} (hd : Continuous (fun q : Icc a b × Torus2 => d q.1 q.2))
    (hd₀ : ∀ s y, 0 ≤ d s y) :
    Integrable (fun x => ∫ s in a..b, ∫ y, torusHeatKernel (t - s) (x - y) * d s y) ∧
      (∫ x, ∫ s in a..b, ∫ y, torusHeatKernel (t - s) (x - y) * d s y) =
        ∫ s in a..b, ∫ y, d s y := by
  let μ := (volume : Measure Torus2)
  let ν := (volume : Measure ℝ).restrict (Ioo a b)
  let D (z : ℝ × Torus2) := d z.1 z.2
  let F (z : Torus2 × (ℝ × Torus2)) :=
    torusHeatKernel (t - z.2.1) (z.1 - z.2.2) * D z.2
  have hprod : Integrable F (μ.prod (ν.prod μ)) ∧ Integrable D (ν.prod μ) ∧
      (fun z => ∫ x, F (x, z) ∂μ) =ᵐ[ν.prod μ] D :=
    integrable_heat_dissipation_prod hbt hd hd₀
  obtain ⟨hF, hD, hmass⟩ := hprod
  have hinterval (g : ℝ → ℝ) : (∫ s in a..b, g s) = ∫ s, g s ∂ν :=
    (intervalIntegral.integral_of_le hab).trans integral_Ioc_eq_integral_Ioo
  simp only [hinterval]
  have hrow : (fun x => ∫ z, F (x, z) ∂(ν.prod μ)) =ᵐ[μ]
      (fun x => ∫ s, ∫ y, F (x, (s, y)) ∂μ ∂ν) := by
    filter_upwards [hF.prod_right_ae] with x hx
    exact integral_prod _ hx
  refine ⟨hF.integral_prod_left.congr hrow, ?_⟩
  calc
    (∫ x, ∫ s, ∫ y, F (x, (s, y)) ∂μ ∂ν ∂μ) =
        ∫ x, ∫ z, F (x, z) ∂(ν.prod μ) ∂μ := integral_congr_ae hrow.symm
    _ = ∫ z, ∫ x, F (x, z) ∂μ ∂(ν.prod μ) :=
      integral_integral_swap (f := fun x z => F (x, z)) hF
    _ = ∫ z, D z ∂(ν.prod μ) := integral_congr_ae hmass
    _ = ∫ s, ∫ y, d s y ∂μ ∂ν := integral_prod _ hD

/-- Internal (L12462–12468, remark after `le:curl_square_expectation_smoothB`, one smooth window
`[a, b]`; Q4). For a smooth Yang–Mills flow on `[a, b]` and `t ≥ b`, with `p` the flat torus
heat kernel and `|∇_B F_B|² = |∇_{B,1} F_{01}|² + |∇_{B,2} F_{01}|²` (`= |∇_B^* F_B|²`),
`∫_x 2 ∫_a^b ∫_y p(t − s, x − y) |∇_B F_B(s, y)|² dy ds dx = ‖F_B(a)‖² − ‖F_B(b)‖²`
(Tonelli, mass one of `p(t − s, ·)` for `s < t`, and the energy identity). -/
theorem integral_two_mul_torusHeatKernel_covD_curvature_sq_eq (S : YMHSetting n 𝔤 V)
    {a b t : ℝ} (hab : a ≤ b) (hbt : b ≤ t) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc a b) B) :
    (∫ x, 2 * ∫ s in a..b, ∫ y, torusHeatKernel (t - s) (x - y) *
        (‖covD S.bracket (B s) 0 (fun z => curvature S (B s) z 0 1) y‖ ^ 2 +
          ‖covD S.bracket (B s) 1 (fun z => curvature S (B s) z 0 1) y‖ ^ 2)) =
      (∫ x, ‖curvature S (B a) x 0 1‖ ^ 2) - ∫ x, ‖curvature S (B b) x 0 1‖ ^ 2 := by
  rcases hab.lt_or_eq with hab | rfl
  · simp_rw [← norm_covDivCurvature_sq S]
    rw [integral_const_mul,
      (integrable_and_integral_heat_dissipation hab.le hbt
        (hB.continuous_energy_densities S hab).2 (fun _ _ => sq_nonneg _)).2]
    linarith only [hB.curvature_energy_identity S hab.le]
  · simp

/-- Internal (L12465–12467, the printed jump form). For a flow `B₋` on `[a, σ]` and a flow `B₊`
on `[σ, b]` (Q2: `B₋(σ) = B(σ−)`, `B₊(σ) = B(σ+)`) and `t ≥ b`,
`∫_x 2 (∫_a^σ + ∫_σ^b) ∫_y p(t − s, x − y) |∇_B F_B|² = ‖F(a)‖² − ‖F(σ−)‖² + ‖F(σ+)‖² − ‖F(b)‖²`. -/
theorem integral_two_mul_torusHeatKernel_covD_curvature_sq_eq_jump (S : YMHSetting n 𝔤 V)
    {a σ b t : ℝ} (haσ : a ≤ σ) (hσb : σ ≤ b) (hbt : b ≤ t)
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
    (hBm : IsYMFlowOn S (Icc a σ) Bm) (hBp : IsYMFlowOn S (Icc σ b) Bp) :
    (∫ x, 2 * ((∫ s in a..σ, ∫ y, torusHeatKernel (t - s) (x - y) *
          (‖covD S.bracket (Bm s) 0 (fun z => curvature S (Bm s) z 0 1) y‖ ^ 2 +
            ‖covD S.bracket (Bm s) 1 (fun z => curvature S (Bm s) z 0 1) y‖ ^ 2)) +
        ∫ s in σ..b, ∫ y, torusHeatKernel (t - s) (x - y) *
          (‖covD S.bracket (Bp s) 0 (fun z => curvature S (Bp s) z 0 1) y‖ ^ 2 +
            ‖covD S.bracket (Bp s) 1 (fun z => curvature S (Bp s) z 0 1) y‖ ^ 2))) =
      (∫ x, ‖curvature S (Bm a) x 0 1‖ ^ 2) - (∫ x, ‖curvature S (Bm σ) x 0 1‖ ^ 2) +
        (∫ x, ‖curvature S (Bp σ) x 0 1‖ ^ 2) - ∫ x, ‖curvature S (Bp b) x 0 1‖ ^ 2 := by
  have hInt {c d : ℝ} (hcd : c ≤ d) (hdt : d ≤ t)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc c d) B) :
      Integrable (fun x => 2 * ∫ s in c..d, ∫ y, torusHeatKernel (t - s) (x - y) *
        (‖covD S.bracket (B s) 0 (fun z => curvature S (B s) z 0 1) y‖ ^ 2 +
          ‖covD S.bracket (B s) 1 (fun z => curvature S (B s) z 0 1) y‖ ^ 2)) := by
    rcases hcd.lt_or_eq with hcd | rfl
    · simp_rw [← norm_covDivCurvature_sq S]
      exact (integrable_and_integral_heat_dissipation hcd.le hdt
        (hB.continuous_energy_densities S hcd).2 (fun _ _ => sq_nonneg _)).1.const_mul 2
    · simp
  conv_lhs => arg 2; intro x; rw [mul_add]
  rw [integral_add (hInt haσ (hσb.trans hbt) hBm) (hInt hσb hbt hBp),
    integral_two_mul_torusHeatKernel_covD_curvature_sq_eq S haσ (hσb.trans hbt) hBm,
    integral_two_mul_torusHeatKernel_covD_curvature_sq_eq S hσb hbt hBp]
  ring

/-! ## Rotation commutation and curl/div trace identity (L12471–12478)
→ Stochastic/RefinedExpectations.lean

`R := rotBlock LinearMap.id`, `R w = (w₂, −w₁)`, is the rotation by `−π/2` on the one-form
index (`Heat/MehlerModel.lean`). -/

omit [FiniteDimensional ℝ 𝔤] in
private theorem refined_covD_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (j : Fin 2)
    (f : Torus2 → E) (x : Torus2) :
    covD act A j (fun y => -f y) x = -covD act A j f x := by
  simp only [covD, torusPartial, deriv.fun_neg, map_neg, neg_add_rev, add_comm]

/-- Internal (L12472, "rotational invariance of the kernel", operator level). The rotation `R`
commutes with `Δ^F_A = Δ_A + 2F_A` on `E`-valued one-forms, for every action `act`: `Δ_A` acts
componentwise and is odd in its argument, and `F_A = Rot(act F_{01})` commutes with `R`
(both `R Rot(T)` and `Rot(T) R` equal `−T` diagonally). No regularity is needed. -/
theorem covLapCurv_rotBlock_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    (ψ : Torus2 → OneFormVal E) (x : Torus2) :
    covLapCurv S act A (fun y => rotBlock LinearMap.id (ψ y)) x =
      rotBlock LinearMap.id (covLapCurv S act A ψ x) := by
  have hL (f : Torus2 → E) : covLap act A (fun y => -f y) x = -covLap act A f x := by
    rw [covLap, covLap, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show covD act A j (fun y => -f y) = fun z => -covD act A j f z from
      funext (refined_covD_neg act A j f), refined_covD_neg]
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp [covLapCurv, covLapOneForm, curvAct_eq_rotBlock]
  · simp [covLapCurv, covLapOneForm, curvAct_eq_rotBlock, hL]
    abel

private noncomputable def refinedRotation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : OneFormVal E ≃ₗᵢ[ℝ] OneFormVal E where
  toFun := rotBlock LinearMap.id
  invFun := fun v => -rotBlock LinearMap.id v
  map_add' v w := PiLp.ext (Fin.forall_fin_two.2 ⟨by simp, by simp [add_comm]⟩)
  map_smul' c v := PiLp.ext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
  left_inv v := PiLp.ext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
  right_inv v := PiLp.ext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
  norm_map' v := by
    change ‖rotBlock LinearMap.id v‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, rotBlock_apply_zero, rotBlock_apply_one,
      LinearMap.id_apply, norm_neg, add_comm]

/-- Internal (L12472, kernel level). The covariant kernel `𝔮_B` commutes with `R`:
`R 𝔮_B R⁻¹` is again a fundamental solution of `∂_t − Δ^F_B` (by `covLapCurv_rotBlock_id`),
so it equals `𝔮_B` by the uniqueness half of `existsUnique_isCovHeatKernelCurv`. -/
theorem isCovHeatKernelCurv_rotBlock_comm (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hT : 0 < T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : t ≤ T) (y x : Torus2) (v : OneFormVal 𝔤) :
    q s y t x (rotBlock LinearMap.id v) = rotBlock LinearMap.id (q s y t x v) := by
  let R : OneFormVal 𝔤 ≃ₗᵢ[ℝ] OneFormVal 𝔤 := refinedRotation
  let R₁ := R.toLinearIsometry.toContinuousLinearMap
  let R₂ := R.symm.toLinearIsometry.toContinuousLinearMap
  let Q (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) :=
    R₁.comp ((q s y t x).comp R₂)
  have hQ : IsCovHeatKernelCurv S S.bracket T B Q := by
    refine ⟨contDiffOn_const.clm_comp (hq.1.clm_comp contDiffOn_const), ?_⟩
    intro r hr f hf
    obtain ⟨u, hu, hu₀, huRep⟩ :=
      hq.2 r hr (fun z => R₂ (f z)) (R₂.contDiff.comp hf)
    refine ⟨fun l z => R₁ (u l z), ⟨R₁.contDiff.comp_contDiffOn hu.1, ?_⟩, ?_, ?_⟩
    · intro l hl z
      have h := R₁.hasFDerivAt.comp_hasDerivAt l (hu.2 l hl z)
      change HasDerivAt (fun r => R₁ (u r z))
        (covLapCurv S S.bracket (B l) (fun w => rotBlock LinearMap.id (u l w)) z) l
      rw [covLapCurv_rotBlock_id S S.bracket (B l) (u l) z]
      exact h
    · funext z
      change R₁ (u r z) = f z
      rw [congrFun hu₀ z]
      exact R.apply_symm_apply (f z)
    · intro l hl z
      change R₁ (u l z) = ∫ w, Q r w l z (f w)
      rw [huRep l hl z]
      exact (R.toLinearIsometry.integral_comp_comm _).symm
  have heq := (existsUnique_isCovHeatKernelCurv S hT hB).2 Q q hQ hq s y t x hs hst ht
  have happ := congrArg (fun K : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 => K (R v)) heq
  change R (q s y t x (R.symm (R v))) = q s y t x (R v) at happ
  change q s y t x (R v) = R (q s y t x v)
  simpa only [R.symm_apply_apply] using happ.symm

/-- Internal (L12473–12478). The covariant codifferential of the rotated one-form is minus the
covariant curl: `∇_A^*(R u) = −(∇_{A,1} u₂ − ∇_{A,2} u₁)`. Pointwise algebra, no regularity
(`torusPartial` of `−f` is `−torusPartial f` unconditionally). -/
theorem covCodiff_rotBlock_id (S : YMHSetting n 𝔤 V) (A u : Torus2 → OneFormVal 𝔤)
    (x : Torus2) :
    covCodiff S.bracket A (fun y => rotBlock LinearMap.id (u y)) x = -covariantCurl S A u x := by
  simp only [covCodiff, covariantCurl, Fin.sum_univ_two, rotBlock_apply_zero,
    rotBlock_apply_one, LinearMap.id_apply, refined_covD_neg, sub_eq_add_neg]

/-- Internal (L12473–12478, column form). For any connection `A` (in the source `A = B(t)`), the
covariant curl of a kernel column is minus the codifferential of the rotated column:
`curl_A(𝔮_B(s, y; t, ·) v)(x) = −∇_A^*(𝔮_B(s, y; t, ·) (R v))(x)`
(`covCodiff_rotBlock_id` and `isCovHeatKernelCurv_rotBlock_comm` at every `z`). -/
theorem covariantCurl_isCovHeatKernelCurv_eq_neg_covCodiff_rotBlock (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hT : 0 < T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : t ≤ T) (y : Torus2) (A : Torus2 → OneFormVal 𝔤) (v : OneFormVal 𝔤) (x : Torus2) :
    covariantCurl S A (fun z => q s y t z v) x =
      -covCodiff S.bracket A (fun z => q s y t z (rotBlock LinearMap.id v)) x := by
  simp_rw [isCovHeatKernelCurv_rotBlock_comm S hT hB hq hs hst ht y _ v,
    covCodiff_rotBlock_id, neg_neg]

/-- Internal (L12476–12478, basis change). `R` is a linear isometry of `𝔤²` onto itself, so
`(R e_i)` is again an orthonormal basis and the Hilbert–Schmidt sum of a linear map is unchanged:
`Σ_i |L(R e_i)|² = Σ_i |L e_i|²`. -/
theorem sum_norm_sq_apply_rotBlock_id_eq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (L : OneFormVal 𝔤 →ₗ[ℝ] W)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤)) :
    ∑ i, ‖L (rotBlock LinearMap.id (e i))‖ ^ 2 = ∑ i, ‖L (e i)‖ ^ 2 := by
  let f := stdOrthonormalBasis ℝ W
  have hsum (b : OrthonormalBasis ι ℝ (OneFormVal 𝔤)) :
      ∑ i, ‖L (b i)‖ ^ 2 = ∑ j, ‖L.adjoint (f j)‖ ^ 2 := by
    simp_rw [← f.sum_sq_inner_right (L (b _)), ← LinearMap.adjoint_inner_left]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => b.sum_sq_inner_left (L.adjoint (f j))
  exact (hsum (e.map refinedRotation)).trans (hsum e).symm

/-- Internal (L12473–12478, the trace form used for `E|curl|² = E|div|²`). For any connection `A`
and the kernel columns `𝔮_B(s, y; t, ·) e_i` along any orthonormal basis of `𝔤²`,
`Σ_i |curl_A (𝔮_B e_i)(x)|² = Σ_i |div_A (𝔮_B e_i)(x)|²` (`div = −∇^*`). Corollary of the two
lemmas above, with `L v = ∇_A^*(𝔮_B(s, y; t, ·) v)(x)`, which is linear since `𝔮_B` is smooth in
the target point. -/
theorem sum_norm_sq_covariantCurl_isCovHeatKernelCurv_eq (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hT : 0 < T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : t ≤ T) (y : Torus2) (A : Torus2 → OneFormVal 𝔤) (x : Torus2) {ι : Type*}
    [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤)) :
    ∑ i, ‖covariantCurl S A (fun z => q s y t z (e i)) x‖ ^ 2 =
      ∑ i, ‖covCodiff S.bracket A (fun z => q s y t z (e i)) x‖ ^ 2 := by
  let Q (z : Torus2) := q s y t z
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (Q ∘ torusProj) := by
    obtain ⟨η, hη⟩ := torusProj_surjective y
    let lift (z : Fin 2 → ℝ) := (s, η, t, z)
    have hlift : ContDiff ℝ (⊤ : ℕ∞) lift :=
      contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    simpa only [lift, Q, Function.comp_def, hη] using
      hq.1.comp_contDiff hlift (fun _ => ⟨hs, hst, ht⟩)
  let P (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  let L : OneFormVal 𝔤 →ₗ[ℝ] 𝔤 :=
    -∑ j : Fin 2, ((P j).toLinearMap.comp (torusPartial j Q x).toLinearMap +
      (S.bracket (A x j)).comp ((P j).toLinearMap.comp (Q x).toLinearMap))
  have hL (v : OneFormVal 𝔤) :
      L v = covCodiff S.bracket A (fun z => Q z v) x := by
    have hj (j : Fin 2) :
        torusPartial j (fun z => Q z v j) x = P j (torusPartial j Q x v) := by
      obtain ⟨ξ, rfl⟩ := torusProj_surjective x
      have hd := hQ.differentiable (by simp) ξ
      let ev := (P j).comp (ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) v)
      have hcomp := ev.hasFDerivAt.comp ξ hd.hasFDerivAt
      exact (torusPartial_torusProj hcomp.differentiableAt j).trans (by
        change fderiv ℝ (ev ∘ Q ∘ torusProj) ξ (Pi.single j 1) = _
        rw [hcomp.fderiv, torusPartial_torusProj hd]
        rfl)
    simp only [L, covCodiff, covD, LinearMap.neg_apply, LinearMap.sum_apply,
      LinearMap.add_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hj]
    rfl
  simp_rw [covariantCurl_isCovHeatKernelCurv_eq_neg_covCodiff_rotBlock
    S hT hB hq hs hst ht y A _ x, norm_neg]
  change ∑ i, ‖covCodiff S.bracket A (fun z => Q z (rotBlock LinearMap.id (e i))) x‖ ^ 2 =
    ∑ i, ‖covCodiff S.bracket A (fun z => Q z (e i)) x‖ ^ 2
  simp_rw [← hL]
  exact sum_norm_sq_apply_rotBlock_id_eq L e

/-! ## Forcing bound (L12492–12508) → Stochastic/RefinedExpectations.lean -/

/-- Internal (L12501–12504, abstract `L^∞` step). A continuous operator kernel dominated by the
flat kernel, `|k(z)| ≤ p(r, x − z)`, satisfies `|∫ k(z) w(z) dz|² ≤ p(2r, 0) ‖w‖²_{L²}` for
`w ∈ L²(𝕋²)` (Cauchy–Schwarz and `∫ p(r, x − z)² dz = p(2r, 0)`). -/
theorem norm_sq_integral_le_of_norm_le_torusHeatKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) (x : Torus2)
    {k : Torus2 → E →L[ℝ] E} (hk : Continuous k)
    (hkle : ∀ z, ‖k z‖ ≤ torusHeatKernel r (x - z)) {w : Torus2 → E} (hw : MemLp w 2) :
    ‖∫ z, k z (w z)‖ ^ 2 ≤ torusHeatKernel (2 * r) 0 * ∫ z, ‖w z‖ ^ 2 := by
  let f (z : Torus2) := torusHeatKernel r (x - z)
  have hf : Continuous f :=
    (continuous_torusHeatKernel hr).comp (continuous_const.sub continuous_id)
  have hf₀ (z : Torus2) : 0 ≤ f z := (torusHeatKernel_pos hr _).le
  have hf₂ : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
      ((hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hg : Integrable (fun z => f z * ‖w z‖) volume :=
    memLp_one_iff_integrable.1 (hf₂.mul hw.norm)
  have hle (z : Torus2) : ‖k z (w z)‖ ≤ f z * ‖w z‖ :=
    ((k z).le_opNorm (w z)).trans (mul_le_mul_of_nonneg_right (hkle z) (norm_nonneg _))
  have hm : AEStronglyMeasurable (fun z => k z (w z)) volume :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hk.aestronglyMeasurable.prodMk hw.aestronglyMeasurable)
  have hi : Integrable (fun z => k z (w z)) volume :=
    hg.mono' hm (Filter.Eventually.of_forall hle)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf₀) (Filter.Eventually.of_forall fun z => norm_nonneg (w z))
    (by simpa using hf₂) (by simpa using hw.norm)
  have hbound : ‖∫ z, k z (w z)‖ ≤
      Real.sqrt (∫ z, f z ^ 2) * Real.sqrt (∫ z, ‖w z‖ ^ 2) :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono hi.norm hg hle).trans (by
        simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hCS))
  calc
    _ ≤ (Real.sqrt (∫ z, f z ^ 2) * Real.sqrt (∫ z, ‖w z‖ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      rw [show (∫ z, f z ^ 2) = torusHeatKernel (2 * r) 0 from
        Proofs.integral_torusHeatKernel_sub_sq hr x]

/-- Internal (L12504, diagonal bound up to lag 2). `p(2r, 0) ≤ C/r` for `0 < r ≤ 2`: for `r ≤ 1`
this is `exists_torusHeatKernel_two_mul_zero_le_div`; for `1 < r ≤ 2` use that `r ↦ p(2r, 0)`
decreases (Fourier series `torusHeatKernel_eq_tsum_cos` at `x = 0`). -/
theorem exists_torusHeatKernel_two_mul_zero_le_div_of_le_two :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 2 → torusHeatKernel (2 * r) 0 ≤ C / r := by
  obtain ⟨C, hC, hsmall⟩ := Proofs.exists_torusHeatKernel_two_mul_zero_le_div
  refine ⟨2 * C, by positivity, fun r hr hr₂ => ?_⟩
  by_cases hr₁ : r ≤ 1
  · exact (hsmall r hr hr₁).trans (div_le_div_of_nonneg_right (by linarith) hr.le)
  · have htwo : (0 : ℝ) < 2 := by norm_num
    have hdiag : torusHeatKernel (2 * r) 0 ≤ torusHeatKernel 2 0 := by
      rw [torusHeatKernel_eq_tsum_cos (mul_pos htwo hr) 0, torusHeatKernel_eq_tsum_cos htwo 0]
      have hcos (k : Fin 2 → ℤ) : (freqAngle k (0 : Torus2)).cos = 1 := by
        simp only [freqAngle, Pi.zero_apply, smul_zero, add_zero]
        exact Real.Angle.cos_zero
      simp only [hcos, mul_one]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (summable_torusHeatFourierWeight (mul_pos htwo hr)).tsum_le_tsum
        (fun k => Real.exp_le_exp.mpr (by
          have hh : (2 : ℝ) ≤ 2 * r := by linarith [lt_of_not_ge hr₁]
          exact mul_le_mul_of_nonneg_right (neg_le_neg hh)
            (add_nonneg (sq_nonneg _) (sq_nonneg _)))) (summable_torusHeatFourierWeight htwo)
    have hone : torusHeatKernel 2 0 ≤ C := by
      simpa only [mul_one, div_one] using hsmall 1 zero_lt_one le_rfl
    exact hdiag.trans (hone.trans ((le_div_iff₀ hr).2 (by nlinarith)))

/-- Internal (L12501–12504, the `L^∞` step for the covariant kernel). Corollary of
`norm_sq_integral_le_of_norm_le_torusHeatKernel` with diamagnetic domination
`|𝔭_B(σ, z; t, x)| ≤ p(t − σ, x − z)`:
`|∫ 𝔭_B(σ, z; t, x) w(z) dz|² ≤ p(2(t − σ), 0) ‖w‖²_{L²}`. -/
theorem norm_sq_integral_isCovHeatKernel_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) {σ t : ℝ} (hσ : 0 < σ) (hσt : σ < t) (ht : t ≤ T)
    (hB : ∀ r ∈ Ioo σ t, ContDiff ℝ 1 (B r ∘ torusProj)) {w : Torus2 → E} (hw : MemLp w 2)
    (x : Torus2) :
    ‖∫ z, p σ z t x (w z)‖ ^ 2 ≤ torusHeatKernel (2 * (t - σ)) 0 * ∫ z, ‖w z‖ ^ 2 := by
  refine norm_sq_integral_le_of_norm_le_torusHeatKernel (sub_pos.mpr hσt) x ?_
    (fun z => Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hskew hp hσ hσt ht
      hB z x) hw
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  apply continuous_of_continuous_comp_torusProj
  exact hp.1.continuousOn.comp_continuous
    (continuous_const.prodMk (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
    (fun _ => ⟨hσ, hσt, ht⟩)

/-- Internal (L12497–12500, `eq:integrated-covariant-monotonicity-square-ibp` with forcing
`curl_B h`). For a background `B` smooth on the slab `[a, σ] × 𝕋²`, if `u` is a classical
solution of `∂_t u = Δ_B u + curl_B h` on `[a, σ]` with `u(a) = 0` (𝔤-valued, `act = ad`), then
`‖u(σ)‖²_{L²} ≤ ‖h‖²_{L²([a, σ] × 𝕋²)}` (`curl_B h = Σ_j ∇_{B,j} H_j` with `H = (h₂, −h₁)`,
`Σ_j |H_j|² = |h|²`). -/
theorem integral_norm_sq_covHeat_curl_forcing_le (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    (haσ : a ≤ σ) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a σ ×ˢ univ))
    {h : ℝ → Torus2 → OneFormVal 𝔤}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => h q.1 (torusProj q.2))
      (Icc a σ ×ˢ univ))
    {u : ℝ → Torus2 → 𝔤}
    (hu : IsClassicalSolOn
      (fun r φ x => covLap S.bracket (B r) φ x + covariantCurl S (B r) (h r) x) (Icc a σ) u)
    (hu₀ : ∀ x, u a x = 0) :
    (∫ x, ‖u σ x‖ ^ 2) ≤ ∫ r in a..σ, ∫ x, ‖h r x‖ ^ 2 := by
  rcases haσ.lt_or_eq with haσ | rfl
  swap
  · simp [hu₀]
  let R : OneFormVal 𝔤 ≃ₗᵢ[ℝ] OneFormVal 𝔤 := refinedRotation
  let H (j : Fin 2) (r : ℝ) (x : Torus2) := R (h r x) j
  let ut (r : ℝ) (x : Torus2) :=
    covLap S.bracket (B r) (u r) x + ∑ j : Fin 2, covD S.bracket (B r) j (H j r) x
  have hcurl (r : ℝ) (x : Torus2) :
      (∑ j : Fin 2, covD S.bracket (B r) j (H j r) x) =
        covariantCurl S (B r) (h r) x := by
    change (∑ j : Fin 2, covD S.bracket (B r) j (fun z =>
      rotBlock LinearMap.id (h r z) j) x) = _
    simp only [Fin.sum_univ_two, rotBlock_apply_zero, rotBlock_apply_one, LinearMap.id_apply,
      refined_covD_neg, covariantCurl, sub_eq_add_neg]
  have hH (j : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => H j q.1 (torusProj q.2))
        (Icc a σ ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn
      (R.toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn hh)
  have hu' := hu.1
  have hDc (j : Fin 2) := Proofs.contDiffOn_covD_torusLift S.bracket haσ (m := (⊤ : ℕ∞))
    hB (u := u) (by simpa using hu') j
  have hDH (j : Fin 2) := Proofs.contDiffOn_covD_torusLift S.bracket haσ (m := (⊤ : ℕ∞))
    hB (u := H j) (by simpa using hH j) j
  have hLap (j : Fin 2) := Proofs.contDiffOn_covD_torusLift S.bracket haσ (m := (⊤ : ℕ∞)) hB
    (u := fun r => covD S.bracket (B r) j (u r)) (by simpa using hDc j) j
  have hDc' (j : Fin 2) : Continuous (fun q : Icc a σ × Torus2 =>
      covD S.bracket (B q.1) j (u q.1) q.2) :=
    continuous_torusLift_slab (f := fun r => covD S.bracket (B r) j (u r)) (hDc j).continuousOn
  have hDH' (j : Fin 2) : Continuous (fun q : Icc a σ × Torus2 =>
      covD S.bracket (B q.1) j (H j q.1) q.2) :=
    continuous_torusLift_slab (f := fun r => covD S.bracket (B r) j (H j r)) (hDH j).continuousOn
  have hLap' (j : Fin 2) : Continuous (fun q : Icc a σ × Torus2 =>
      covD S.bracket (B q.1) j (covD S.bracket (B q.1) j (u q.1)) q.2) :=
    continuous_torusLift_slab
      (f := fun r => covD S.bracket (B r) j (covD S.bracket (B r) j (u r))) (hLap j).continuousOn
  have hutc : Continuous (fun q : Icc a σ × Torus2 => ut q.1 q.2) := by
    dsimp only [ut, covLap]
    exact (continuous_finsetSum _ fun j _ => hLap' j).add
      (continuous_finsetSum _ fun j _ => hDH' j)
  have hud (r : ℝ) (hr : r ∈ Ioo a σ) (x : Torus2) :
      HasDerivAt (fun s => u s x) (ut r x) r := by
    simpa only [ut, hcurl] using hu.2 r (by rwa [interior_Icc]) x
  have henergy := integral_norm_sq_covHeat_divergence_le S.bracket S.inner_bracket_left haσ.le
    (H := H) (continuous_torusLift_slab hu'.continuousOn) hutc
    (fun j => continuous_torusLift_slab (hH j).continuousOn)
    hDH' hDc' hud
    (fun _ hr => (contDiff_torusLift_slice hB (Ioo_subset_Icc_self hr)).of_le (by simp))
    (fun _ hr => (contDiff_torusLift_slice hu' (Ioo_subset_Icc_self hr)).of_le (by simp))
    (fun _ hr j => (contDiff_torusLift_slice (hH j) (Ioo_subset_Icc_self hr)).of_le (by simp))
    (fun _ _ _ => rfl)
  have hnorm (r : ℝ) (x : Torus2) : (∑ j : Fin 2, ‖H j r x‖ ^ 2) = ‖h r x‖ ^ 2 := by
    rw [show (∑ j : Fin 2, ‖H j r x‖ ^ 2) = ‖R (h r x)‖ ^ 2 from
      (PiLp.norm_sq_eq_of_L2 _ (R (h r x))).symm, R.norm_map]
  simp only [hu₀, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero, zero_add,
    hnorm] at henergy
  refine le_trans (le_add_of_nonneg_right ?_) henergy
  exact intervalIntegral.integral_nonneg haσ.le fun _ _ =>
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Internal (L12492–12508, the forcing bound as consumed by the proof of
`le:curl_square_expectation_smoothB`). There is a universal `C` such that: if `u` solves
`∂_t u = Δ_B u + curl_B h` on `[a, σ]` with `u(a) = 0` for a background `B` smooth on the slab,
and `𝔭` is the covariant heat kernel of a background `B'` that is `C¹` in space on `(σ, t)`
(`B' = B` without a jump, `B' = B₊` with one), then for `0 < σ < t ≤ T`, `t − σ ≤ 2`,
`|∫ 𝔭(σ, z; t, x) u(σ, z) dz|² ≤ C (t − σ)⁻¹ ‖h‖²_{L²([a, σ] × 𝕋²)}`. -/
theorem exists_norm_sq_integral_isCovHeatKernel_curl_forcing_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ t T : ℝ}
      {B B' : ℝ → Torus2 → OneFormVal 𝔤} {h : ℝ → Torus2 → OneFormVal 𝔤}
      {u : ℝ → Torus2 → 𝔤} {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤},
      a ≤ σ → 0 < σ → σ < t → t ≤ T → t - σ ≤ 2 →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
        (Icc a σ ×ˢ univ) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => h q.1 (torusProj q.2))
        (Icc a σ ×ˢ univ) →
      IsClassicalSolOn
        (fun r φ x => covLap S.bracket (B r) φ x + covariantCurl S (B r) (h r) x)
        (Icc a σ) u →
      (∀ x, u a x = 0) →
      IsCovHeatKernel S.bracket T B' p →
      (∀ r ∈ Ioo σ t, ContDiff ℝ 1 (B' r ∘ torusProj)) →
      ∀ x : Torus2,
        ‖∫ z, p σ z t x (u σ z)‖ ^ 2 ≤ C / (t - σ) * ∫ r in a..σ, ∫ y, ‖h r y‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  refine ⟨C, hC, ?_⟩
  intro S a σ t T B B' h u p haσ hσ hσt ht hlag hB hh hu hu₀ hp hB' x
  have hr := sub_pos.mpr hσt
  have hcont := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hu.1 (show σ ∈ Icc a σ from ⟨haσ, le_rfl⟩)).continuous
  have hmem : MemLp (u σ) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2
      ((hcont.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  calc
    _ ≤ torusHeatKernel (2 * (t - σ)) 0 * ∫ z, ‖u σ z‖ ^ 2 :=
      norm_sq_integral_isCovHeatKernel_le S.bracket S.inner_bracket_left hp hσ hσt ht hB' hmem x
    _ ≤ C / (t - σ) * ∫ z, ‖u σ z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hbound _ hr hlag) (integral_nonneg fun _ => sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_norm_sq_covHeat_curl_forcing_le S haσ hB hh hu hu₀) (div_nonneg hC.le hr.le)

end YangMillsGlobal
